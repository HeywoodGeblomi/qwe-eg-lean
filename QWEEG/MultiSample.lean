module

public import QWEEG.DualCoset

/-!
# QWEEG.MultiSample — `K` independent dual-coset samples and the typed reduction contract

* `DualCosetModel.pmf` / `meas`: the single-sample law as a `PMF` / probability measure on index
  pairs, agreeing with `DualCosetModel.prob` (`meas_apply`).
* `DualCosetModel.jointProb K S`: probability under the **product measure**
  `Measure.pi (fun _ : Fin K => meas)` of `K` i.i.d. samples.
* `pi_all_ge` / `joint_all_ge`: if one sample is good with probability `≥ 1 − p`, all `K` are good
  with probability `≥ (1 − p)^K`; `joint_all_ge_union`: `≥ 1 − K·p` (union-bound form).
* `ReductionOracle`: the **typed contract** of the classical lattice-reduction step of the Regev/EG
  path. Given `K` samples, each within `r` of `L*` modulo `ℤⁿ`, it returns a structured vector
  `w_{k₀} ∈ L` from which `k₀` is read off. It replaces T1's `RecoveryInstance.guarantee` on this
  path (T1 is kept unchanged).
* `regev_multi_recover` / `regev_multi_recover_union`: end to end,
  `Pr[recover returns a discrete log of x] ≥ (1 − p)^K` (resp. `≥ 1 − K·p`), with
  `p = 2^{-n}·(1+ε)/(1−ε)`, assuming only the reduction contract, smoothing of the grid, and the
  radius `√n·s` built into the contract.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open MeasureTheory

variable {n : ℕ}

/-! ## Product of `K` independent samples, abstractly -/

/-- **Product bound:** if `μ A ≥ q`, then `K` i.i.d. draws all land in `A` with probability
`≥ q^K`. -/
theorem pi_all_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} {q : ℝ} (hq : 0 ≤ q) (h : ENNReal.ofReal q ≤ μ A) (K : ℕ) :
    q ^ K ≤ ((Measure.pi fun _ : Fin K => μ) {ω | ∀ k, ω k ∈ A}).toReal := by
  have hset : {ω : Fin K → Ω | ∀ k, ω k ∈ A} = Set.univ.pi fun _ => A := by
    ext ω; simp
  rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  have hA : q ≤ (μ A).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ A)).1 h
  exact pow_le_pow_left₀ hq hA K

/-! ## The single-sample law as a measure -/

namespace DualCosetModel

variable (M : DualCosetModel n)

theorem tsum_wt : ∑' p, M.wt p = 1 := by
  have h := M.prob_univ
  rwa [prob, Set.indicator_univ] at h

/-- The single-sample law as a `PMF` on index pairs. -/
noncomputable def pmf : PMF ((Fin n → ℤ) × (Fin n → ℤ)) :=
  ⟨fun p => ENNReal.ofReal (M.wt p), by
    rw [Summable.hasSum_iff CompleteLattice.summable, ← ENNReal.ofReal_tsum_of_nonneg M.wt_nonneg M.summable_wt,
      M.tsum_wt, ENNReal.ofReal_one]⟩

/-- The single-sample law as a probability measure. -/
noncomputable def meas : Measure ((Fin n → ℤ) × (Fin n → ℤ)) := M.pmf.toMeasure

instance : IsProbabilityMeasure M.meas := by unfold meas; infer_instance

theorem meas_apply (S : Set ((Fin n → ℤ) × (Fin n → ℤ))) :
    M.meas S = ENNReal.ofReal (M.prob S) := by
  rw [meas, PMF.toMeasure_apply _ (S.to_countable.measurableSet), prob,
    ENNReal.ofReal_tsum_of_nonneg (fun p => Set.indicator_nonneg (fun p _ => M.wt_nonneg p) p)
      (M.summable_wt.indicator S)]
  congr 1; funext p
  by_cases h : p ∈ S
  · simp [Set.indicator, h]; rfl
  · simp [Set.indicator, h]

/-- Probability of an event about `K` i.i.d. samples, under the product measure. -/
noncomputable def jointProb (K : ℕ) (S : Set (Fin K → (Fin n → ℤ) × (Fin n → ℤ))) : ℝ :=
  ((Measure.pi fun _ : Fin K => M.meas) S).toReal

/-- **Joint good-sample bound (product form).** If one sample satisfies `Good` with probability
`≥ 1 − p` (`p ≤ 1`), all `K` i.i.d. samples do with probability `≥ (1 − p)^K`. -/
theorem joint_all_ge {Good : Euc n → Prop} {p : ℝ} (hp : p ≤ 1)
    (h : 1 - p ≤ M.prob {q | Good (M.sample q)}) (K : ℕ) :
    (1 - p) ^ K ≤ M.jointProb K {ω | ∀ k, Good (M.sample (ω k))} :=
  pi_all_ge M.meas (A := {q | Good (M.sample q)}) (by linarith)
    (by rw [meas_apply]; exact ENNReal.ofReal_le_ofReal h) K

theorem jointProb_nonneg (K : ℕ) (S : Set (Fin K → (Fin n → ℤ) × (Fin n → ℤ))) :
    0 ≤ M.jointProb K S := ENNReal.toReal_nonneg

/-- **Joint good-sample bound (union-bound form):** `≥ 1 − K·p`. -/
theorem joint_all_ge_union {Good : Euc n → Prop} {p : ℝ}
    (h : 1 - p ≤ M.prob {q | Good (M.sample q)}) (K : ℕ) :
    1 - K * p ≤ M.jointProb K {ω | ∀ k, Good (M.sample (ω k))} := by
  rcases le_or_gt p 1 with hp | hp
  · have hp0 : 0 ≤ p := by
      have : M.prob {q | Good (M.sample q)} ≤ 1 := by
        rw [← M.prob_univ, prob, prob]
        exact (M.summable_wt.indicator _).tsum_le_tsum
          (fun q => Set.indicator_le_indicator_of_subset (Set.subset_univ _)
            (fun q => M.wt_nonneg q) q) (M.summable_wt.indicator _)
      linarith
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) K
    have := M.joint_all_ge hp h K
    rw [← sub_eq_add_neg] at hb
    linarith [show (1 : ℝ) + K * -p = 1 - K * p by ring]
  · rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      have := M.joint_all_ge (p := 0) (Good := fun _ => True) (by norm_num)
        (by rw [show {q | (fun _ => True) (M.sample q)} = Set.univ from Set.eq_univ_of_forall
          fun _ => trivial, M.prob_univ]; norm_num) 0
      have hs : {ω : Fin 0 → (Fin n → ℤ) × (Fin n → ℤ) | ∀ k, Good (M.sample (ω k))} =
          {ω | ∀ k, (fun _ => True) (M.sample (ω k))} := by
        ext ω; simp only [Set.mem_ofPred_eq]; exact ⟨fun _ k => k.elim0, fun _ k => k.elim0⟩
      rw [hs]; simpa using this
    · have : 1 - (K : ℝ) * p ≤ 0 := by
        have : (1 : ℝ) ≤ K := by exact_mod_cast hK
        nlinarith
      exact this.trans (M.jointProb_nonneg K _)

end DualCosetModel

/-! ## The typed reduction contract -/

variable {G : Type*} [CommGroup G]

/-- **Typed contract of the classical lattice-reduction step (Regev/EG path).** `reduce` is the
classical post-processing (lattice reduction + rounding) applied to `K` real samples. Contract:
if `x` has a discrete log base `g` and every sample is within `r` of `D` modulo `ℤ^{m+2}` (`D` is
the dual lattice `L*`), it returns a structured relation vector `w_{k₀} ∈ L`. This is a hypothesis
structure, never an `axiom`; it is the only place lattice reduction enters. -/
structure ReductionOracle (m K : ℕ) (a : Fin m → G) (x g : G) (D : Set (Euc (m + 2)))
    (r : ℝ) where
  /-- The classical post-processing on `K` samples. -/
  reduce : (Fin K → Euc (m + 2)) → Option (Fin (m + 2) → ℤ)
  /-- **Input/output contract.** -/
  spec : (∃ k : ℤ, x = g ^ k) → ∀ u : Fin K → Euc (m + 2), (∀ j, CloseMod D r (u j)) →
    ∃ k₀ : ℤ, reduce u = some (wVec m k₀) ∧ wVec m k₀ ∈ relationLattice a x g

namespace ReductionOracle

variable {m K : ℕ} {a : Fin m → G} {x g : G} {D : Set (Euc (m + 2))} {r : ℝ}
  (O : ReductionOracle m K a x g D r)

/-- Recovery: run the reduction, then read `k₀` off the structured vector. -/
def recover (u : Fin K → Euc (m + 2)) : Option ℤ := (O.reduce u).bind (recoverVec m)

/-- **Soundness (via T5):** on `K` good samples, `recover` returns a valid discrete log. -/
theorem recover_sound (hsol : ∃ k : ℤ, x = g ^ k) (u : Fin K → Euc (m + 2))
    (hu : ∀ j, CloseMod D r (u j)) : ∃ k₀ : ℤ, O.recover u = some k₀ ∧ x = g ^ k₀ := by
  obtain ⟨k₀, hred, hmem⟩ := O.spec hsol u hu
  refine ⟨k₀, ?_, (T5_encoding_soundness a x g k₀).mp hmem⟩
  rw [recover, hred, Option.bind_some, recoverVec_wVec]

end ReductionOracle

/-! ## End to end: `K` dual-coset samples → discrete log -/

variable {m K : ℕ}

/-- The event "recovery returns a discrete log of `x`" on `K` samples. -/
def dlogEvent (M : DualCosetModel (m + 2)) (a : Fin m → G) (x g : G)
    (O : ReductionOracle m K a x g (dualSet M.B) M.radius) :
    Set (Fin K → (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ)) :=
  {ω | ∃ k₀ : ℤ, O.recover (fun j => M.sample (ω j)) = some k₀ ∧ x = g ^ k₀}

theorem good_sub_dlog (M : DualCosetModel (m + 2)) (a : Fin m → G) (x g : G)
    (O : ReductionOracle m K a x g (dualSet M.B) M.radius) (hsol : ∃ k : ℤ, x = g ^ k) :
    {ω : Fin K → _ | ∀ j, CloseMod (dualSet M.B) M.radius (M.sample (ω j))} ⊆
      dlogEvent M a x g O :=
  fun _ hω => O.recover_sound hsol _ hω

theorem jointProb_mono (M : DualCosetModel n) {K : ℕ} {S T : Set (Fin K → _)} (h : S ⊆ T) :
    M.jointProb K S ≤ M.jointProb K T :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

/-- **End to end, product form.** `K` i.i.d. dual-coset samples, grid `ε`-smoothing at `s`,
`p = 2^{-(m+2)}·(1+ε)/(1−ε) ≤ 1`, and the reduction contract at radius `√(m+2)·s`:
`Pr[recover returns some k₀ with x = g^k₀] ≥ (1 − p)^K`. -/
theorem regev_multi_recover (M : DualCosetModel (m + 2)) (a : Fin m → G) (x g : G)
    (O : ReductionOracle m K a x g (dualSet M.B) M.radius) (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth M.P ε M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε) / (1 - ε)) ≤ 1) :
    (1 - (1 / 2) ^ (m + 2) * ((1 + ε) / (1 - ε))) ^ K ≤ M.jointProb K (dlogEvent M a x g O) :=
  (M.joint_all_ge hp (sub_le_comm.mp (by
    have := M.closeMod_prob_ge hε hsm; linarith)) K).trans
    (jointProb_mono M (good_sub_dlog M a x g O hsol))

/-- **End to end, union-bound form:** `≥ 1 − K·2^{-(m+2)}·(1+ε)/(1−ε)` (no `p ≤ 1` needed). -/
theorem regev_multi_recover_union (M : DualCosetModel (m + 2)) (a : Fin m → G) (x g : G)
    (O : ReductionOracle m K a x g (dualSet M.B) M.radius) (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth M.P ε M.s) :
    1 - K * ((1 / 2) ^ (m + 2) * ((1 + ε) / (1 - ε))) ≤ M.jointProb K (dlogEvent M a x g O) :=
  (M.joint_all_ge_union (sub_le_comm.mp (by
    have := M.closeMod_prob_ge hε hsm; linarith)) K).trans
    (jointProb_mono M (good_sub_dlog M a x g O hsol))

/-- **Mod-`r` form:** for a target `k` with `x = g^k`, the recovered `k₀` has `g^k₀ = g^k`. -/
theorem regev_multi_recover_k (M : DualCosetModel (m + 2)) (a : Fin m → G) (x g : G)
    (O : ReductionOracle m K a x g (dualSet M.B) M.radius) {k : ℤ} (hk : x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth M.P ε M.s) :
    1 - K * ((1 / 2) ^ (m + 2) * ((1 + ε) / (1 - ε))) ≤
      M.jointProb K {ω | ∃ k₀ : ℤ, O.recover (fun j => M.sample (ω j)) = some k₀ ∧
        g ^ k₀ = g ^ k} :=
  (regev_multi_recover_union M a x g O ⟨k, hk⟩ hε hsm).trans
    (jointProb_mono M fun _ ⟨k₀, h1, h2⟩ => ⟨k₀, h1, by rw [← h2, hk]⟩)

end QWEEG
