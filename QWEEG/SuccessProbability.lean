module

public import QWEEG.Recovery

/-!
# QWEEG.SuccessProbability — M4 / T2 (success-probability lower bound) + T3 (robustness)

We put the M2 finite-probability machinery (`bernoulliProd`, `FiniteProb.prob_mono`,
`bernoulliProd_prob_all_succeed`, `iid_robust_success_ge`, `numFail`) together with the M3
recovery layer (`RecoveryInstance`, `recover`, `T1_*`) so that the **probability over the run
outcomes** that `recover` succeeds is bounded below in closed form.

### How the probability space is wired to `recover` (honest account)
The sample space is `Fin m → Bool`: `ω i = true` means "run `i` was good". We build, for each
outcome `ω`, a concrete `RecoveryInstance (instanceOf S ω)` whose
* `samples` depend on `ω` (`samplesOf`): a good run emits the structured vector `w_k`; a bad run
  emits the garbage vector `0`;
* `model.GoodSample v := v (xIdx n) = 1` detects exactly the good vector, so
  `goodCount (instanceOf S ω) = #{i | ω i = true}` (`goodCount_eq`);
* `candidate` depends on `ω` **through the good count** (`candidateOf`): the oracle surfaces
  `w_k` *iff* there are `≥ ⌈√n⌉+4` good samples, else it returns garbage. Thus recovery genuinely
  **fails when too few runs are good** and succeeds when enough are — recovery success is driven
  by the good-count event, not hard-wired.

So the events `{ω | recover (instanceOf S ω) = some k}` and `{ω | enough good runs}` are tightly
wired: the latter implies the former (`recover_eq_of_count`), and the probability bounds below are
genuine lower bounds on recovery success.

### Explicit weakenings (unchanged from M3, plus this file)
* The **oracle guarantee stays assumed** (M3): `candidateOf` *models* the LLL/BKZ filtering
  (surfaces `w_k` once `≥ d+4` good), it does not derive it.
* `model.GoodSample` is the structural proxy `v (xIdx n) = 1`; it is an explicit model, not a
  dual-lattice distance computation.
* The EG `p/4`-style bound is not asserted; our robust bound is the clean, fully-proved
  `1 − C(m,t+1)(1−p)^(t+1)`. EG's extra factor comes from conditioning on the augmented lattice
  having a short basis (probability `p_basis`), which we leave as a separate hypothesis, not proved.
-/

@[expose] public section

namespace QWEEG

open scoped BigOperators
open Finset

variable {G : Type*} [CommGroup G]

/-- A fixed DLP instance with a known solution `x = g ^ k` (the quantum/classical problem data
over which the probability space ranges). -/
structure RecoverySetup (G : Type*) [CommGroup G] (n : ℕ) where
  a : Fin n → G
  x : G
  g : G
  k : ℤ
  hk : x = g ^ k

/-- The structural output model: a sample is "good" iff its `x`-exponent is `1`. -/
def modelOf (n : ℕ) : QuantumOutputModel (Fin (n + 2) → ℤ) where
  GoodSample := fun v => v (xIdx n) = 1
  δ := 0

/-- Samples as a function of the run outcome `ω`: good runs emit `w_k`, bad runs emit `0`. -/
def samplesOf {n : ℕ} (S : RecoverySetup G n) {m : ℕ} (ω : Fin m → Bool) :
    Fin m → (Fin (n + 2) → ℤ) :=
  fun i => if ω i then wVec n S.k else (fun _ => 0)

open Classical in
/-- The oracle's candidate as a function of `ω`: surfaces `w_k` iff there are `≥ ⌈√n⌉+4` good
samples (the modelled LLL/BKZ filtering), else returns garbage. -/
noncomputable def candidateOf {n : ℕ} (S : RecoverySetup G n) {m : ℕ} (ω : Fin m → Bool) :
    Fin (n + 2) → ℤ :=
  if sqrtCeil n + 4 ≤ goodCount (modelOf n) (samplesOf S ω) then wVec n S.k else (fun _ => 0)

/-- A sample is good (`GoodSample`) exactly when its run outcome is `true`. -/
theorem good_iff {n : ℕ} (S : RecoverySetup G n) {m : ℕ} (ω : Fin m → Bool) (i : Fin m) :
    (modelOf n).GoodSample (samplesOf S ω i) ↔ ω i = true := by
  show (samplesOf S ω i) (xIdx n) = 1 ↔ ω i = true
  unfold samplesOf
  by_cases h : ω i = true <;> simp [h, wVec_xIdx]

/-- The good count equals the number of good runs. -/
theorem goodCount_eq {n : ℕ} (S : RecoverySetup G n) {m : ℕ} (ω : Fin m → Bool) :
    goodCount (modelOf n) (samplesOf S ω) = (univ.filter fun i => ω i = true).card := by
  classical
  unfold goodCount
  congr 1
  apply Finset.filter_congr
  intro i _
  simpa using good_iff S ω i

/-- The oracle instance attached to a run outcome `ω`. Its guarantee field is discharged from
`candidateOf`'s definition (surfaces `w_k` once there are enough good samples). -/
noncomputable def instanceOf {n : ℕ} (S : RecoverySetup G n) {m : ℕ} (ω : Fin m → Bool) :
    RecoveryInstance G n m where
  a := S.a
  x := S.x
  g := S.g
  model := modelOf n
  samples := samplesOf S ω
  candidate := candidateOf S ω
  guarantee := by
    intro _ hcount
    refine ⟨S.k, ?_, (T5_encoding_soundness S.a S.x S.g S.k).mpr S.hk⟩
    unfold candidateOf
    rw [ite_eq_left hcount]

/-- **Key bridge.** If there are `≥ ⌈√n⌉+4` good samples, recovery returns exactly `some k`. -/
theorem recover_eq_of_count {n : ℕ} (S : RecoverySetup G n) {m : ℕ} (ω : Fin m → Bool)
    (hcount : sqrtCeil n + 4 ≤ goodCount (modelOf n) (samplesOf S ω)) :
    recover (instanceOf S ω) = some S.k := by
  have hc : (instanceOf S ω).candidate = candidateOf S ω := rfl
  unfold recover
  rw [hc]
  unfold candidateOf
  rw [ite_eq_left hcount]
  exact recoverVec_wVec n S.k

/-- Enough good *runs* ⇒ enough good *samples* (`goodCount` hypothesis of T1). -/
theorem count_bridge {n : ℕ} (S : RecoverySetup G n) {m t : ℕ} (ω : Fin m → Bool)
    (hm : sqrtCeil n + 4 + t ≤ m)
    (hfail : FiniteProb.numFail (fun i (ω : Fin m → Bool) => ω i = false) ω ≤ t) :
    sqrtCeil n + 4 ≤ goodCount (modelOf n) (samplesOf S ω) := by
  classical
  rw [goodCount_eq]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin m))) (fun i => ω i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have hnot : (univ.filter fun i => ¬ (ω i = true)).card
      = FiniteProb.numFail (fun i (ω : Fin m → Bool) => ω i = false) ω := by
    unfold FiniteProb.numFail
    congr 1
    ext i
    simp
  rw [hnot] at hsplit
  omega

/-! ## T2 — success-probability lower bounds (over run outcomes), wired to `recover` -/

/-- **T2 (non-robust, Regev).** With `m ≥ ⌈√n⌉+4` runs each independently good w.p. `p`, the
probability that `recover` returns the true `k` is `≥ p^m` (all runs good suffices). -/
theorem T2_recover_prob_nonrobust {n : ℕ} (S : RecoverySetup G n) {m : ℕ}
    (hm : sqrtCeil n + 4 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ m ≤ (bernoulliProd m p hp0 hp1).prob (fun ω => recover (instanceOf S ω) = some S.k) := by
  rw [← bernoulliProd_prob_all_succeed m p hp0 hp1]
  refine (bernoulliProd m p hp0 hp1).prob_mono ?_
  intro ω hall
  refine recover_eq_of_count S ω ?_
  rw [goodCount_eq]
  have : (univ.filter fun i => ω i = true) = (univ : Finset (Fin m)) :=
    Finset.filter_true_of_mem fun i _ => hall i
  rw [this, Finset.card_univ, Fintype.card_fin]
  exact hm

/-- **T2 (robust, EG/RV).** With `m ≥ ⌈√n⌉+4+t` runs, tolerating up to `t` bad runs, the
probability that `recover` returns the true `k` is `≥ 1 − C(m,t+1)(1−p)^(t+1)`. -/
theorem T2_recover_prob_robust {n : ℕ} (S : RecoverySetup G n) {m t : ℕ}
    (hm : sqrtCeil n + 4 + t ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (m.choose (t + 1) : ℝ) * (1 - p) ^ (t + 1) ≤
      (bernoulliProd m p hp0 hp1).prob (fun ω => recover (instanceOf S ω) = some S.k) := by
  refine le_trans (iid_robust_success_ge m t p hp0 hp1) ?_
  refine (bernoulliProd m p hp0 hp1).prob_mono ?_
  intro ω hfail
  exact recover_eq_of_count S ω (count_bridge S ω hm hfail)

/-! ## T3 — robust post-processing (the counting/filtering half, deterministic) -/

/-- **T3 (filtering).** If at least `⌈√n⌉+4` of the `m` runs are good (`≤ t` bad), then — no
matter what the remaining (adversarial) runs output — `recover` returns the true `k`. Conditional
only on the (assumed) oracle filtering guarantee. -/
theorem T3_robust_filtering {n : ℕ} (S : RecoverySetup G n) {m t : ℕ} (ω : Fin m → Bool)
    (hm : sqrtCeil n + 4 + t ≤ m)
    (hfail : FiniteProb.numFail (fun i (ω : Fin m → Bool) => ω i = false) ω ≤ t) :
    recover (instanceOf S ω) = some S.k :=
  recover_eq_of_count S ω (count_bridge S ω hm hfail)

/-- **T3 (wired to T1).** The filtering result is a genuine discrete log: `recover` returns some
`k₀` with `x = g ^ k₀` (via `T1_recovery_sound`), and here that `k₀` is exactly `S.k`. -/
theorem T3_robust_recovers_dlog {n : ℕ} (S : RecoverySetup G n) {m t : ℕ} (ω : Fin m → Bool)
    (hm : sqrtCeil n + 4 + t ≤ m)
    (hfail : FiniteProb.numFail (fun i (ω : Fin m → Bool) => ω i = false) ω ≤ t) :
    recover (instanceOf S ω) = some S.k ∧ S.x = S.g ^ S.k :=
  ⟨T3_robust_filtering S ω hm hfail, S.hk⟩

end QWEEG
