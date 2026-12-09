module

public import QWEEG.QFTWrap
public import QWEEG.ProbOracle

/-!
# QWEEG.QFTRecover — closing the QFT transfer with explicit loss `K·δ`

Piece 4: the register image of `K` i.i.d. `DualCosetModel` samples (`jointProb_reg_eq`), the
centered lift `liftReg` of register outcomes, and the final QFT-law recovery theorems
`regev_qft_recover` / `regev_qft_recover_union` with loss `K · deltaQFT`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG.QFT

open MeasureTheory

/-- `K` i.i.d. draws, pushed forward by `f` into a finite event: the measure factorizes as
`∑_{t∈S} ∏ₖ μ{f = tₖ}`. -/
theorem meas_pi_pushEvent {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Countable Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {K : ℕ} (f : Ω → β)
    (S : Finset (Fin K → β)) :
    ((Measure.pi fun _ : Fin K => μ) {ω | (fun k => f (ω k)) ∈ S}).toReal
      = ∑ t ∈ S, ∏ k, (μ {x | f x = t k}).toReal := by
  have hev : {ω : Fin K → Ω | (fun k => f (ω k)) ∈ S}
      = ⋃ t ∈ S, Set.univ.pi (fun k => {x | f x = t k}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_const,
      exists_prop]
    constructor
    · intro hS; exact ⟨fun k => f (ω k), hS, fun k => rfl⟩
    · rintro ⟨t, htS, h⟩
      have hfk : (fun k => f (ω k)) = t := funext fun k => h k
      rw [hfk]; exact htS
  rw [hev, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun t _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Measure.pi_pi, ENNReal.toReal_prod]
  · intro t _ t' _ htt'
    obtain ⟨k, hk⟩ := Function.ne_iff.1 htt'
    refine Set.disjoint_left.2 fun ω hω hω' => ?_
    have h1 : f (ω k) = t k := Set.mem_univ_pi.1 hω k
    have h2 : f (ω k) = t' k := Set.mem_univ_pi.1 hω' k
    exact hk (h1 ▸ h2)
  · exact fun t _ => MeasurableSet.univ_pi fun k => (Set.to_countable _).measurableSet

theorem tvDist_comm {α : Type*} [Fintype α] (p q : α → ℝ) : tvDist p q = tvDist q p := by
  rw [tvDist, tvDist]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => abs_sub_comm _ _)

variable {D : ℕ} [NeZero D]

/-- **Register image of `K` i.i.d. model samples.** For `P = (1/D)·I`, `c = 0`,
`s = dualWidthRho t`: `Pr_model[(regMap ωₖ)ₖ ∈ E] = ∑_{u∈E} ∏ₖ pRef t (uₖ)`. -/
theorem jointProb_reg_eq {n : ℕ} {t : ℝ} (ht : 0 < t) {M : DualCosetModel n}
    (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0) (hs : M.s = dualWidthRho t) {K : ℕ}
    (E : Finset (Fin K → Fin n → ZMod D)) :
    M.jointProb K {ω | (fun k => regMap (D := D) (ω k)) ∈ E} = ∑ u ∈ E, ∏ k, pRef t (u k) := by
  classical
  rw [DualCosetModel.jointProb, meas_pi_pushEvent]
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun k _ => ?_
  rw [DualCosetModel.meas_apply, ENNReal.toReal_ofReal (M.prob_nonneg _), DualCosetModel.prob,
    ← regImage_eq ht hP hc hs]
  refine tsum_congr fun p => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- Centered real lift of a register outcome, `ũ/D` (`ũᵢ = (uᵢ).valMinAbs`). -/
noncomputable def liftReg {n : ℕ} (u : Fin n → ZMod D) : Euc n :=
  WithLp.toLp 2 (fun i => ((u i).valMinAbs : ℝ) / D)

/-- With `L* = ℤⁿ` (`dualVec B = intVec`), `P = (1/D)·I`, `c = 0`, each model sample is the
centered lift of its register readout plus an integer vector. -/
theorem sample_eq_lift_add {n : ℕ} {M : DualCosetModel n} (hdual : ∀ w, dualVec M.B w = intVec w)
    (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0) (p : (Fin n → ℤ) × (Fin n → ℤ)) :
    ∃ a : Fin n → ℤ, M.sample p = liftReg (regMap (D := D) p) + intVec a := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hcz : ∀ i, ∃ c : ℤ, p.2 i = ((p.2 i : ZMod D)).valMinAbs + (D : ℤ) * c := by
    intro i
    have h1 : ((((p.2 i : ZMod D)).valMinAbs : ℤ) : ZMod D) = (p.2 i : ZMod D) :=
      ZMod.coe_valMinAbs _
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
    exact ⟨c, by linarith⟩
  choose c hc' using hcz
  refine ⟨p.1 + c, ?_⟩
  have hφ : M.grid.φ p.2 = M.P (intVec p.2) := rfl
  rw [DualCosetModel.sample, hdual, hφ, hP, hc, add_zero]
  ext i
  have hz : (p.2 i : ℝ) = (((p.2 i : ZMod D)).valMinAbs : ℝ) + (D : ℝ) * (c i : ℝ) := by
    exact_mod_cast hc' i
  simp only [intVec, liftReg, regMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Pi.add_apply, Int.cast_add]
  rw [hz]
  field_simp
  ring

/-- `dualVec (refl) = intVec`: the hypothesis `hdual` holds for `B = id`. -/
theorem dualVec_refl {n : ℕ} (w : Fin n → ℤ) :
    dualVec (ContinuousLinearEquiv.refl ℝ (Euc n)) w = intVec w := by
  simp only [dualVec, dualMap, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

section Recover

variable {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)} {hB : IsIntegral M.B}
  {N : ℕ} {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps} {a : Fin m → G}
  {x g : G} {K : ℕ}

/-- **The QFT recovery event** on `K` register outcomes: post-processing the centered lifts
`ũₖ/D` recovers a valid discrete log. -/
noncomputable def qftEvent (O : ProbReductionOracle M hB reps hreps a x g K) :
    Finset (Fin K → Fin (m + 2) → ZMod D) := by
  classical
  exact Finset.univ.filter
    (fun u => ∃ k₀ : ℤ, O.recover (fun k => liftReg (u k)) = some k₀ ∧ x = g ^ k₀)

theorem mem_qftEvent (O : ProbReductionOracle M hB reps hreps a x g K)
    (u : Fin K → Fin (m + 2) → ZMod D) :
    u ∈ qftEvent O ↔ ∃ k₀ : ℤ, O.recover (fun k => liftReg (u k)) = some k₀ ∧ x = g ^ k₀ := by
  classical
  unfold qftEvent
  simp

/-- Under `ℤⁿ`-invariance of the post-processing (`hinv`), every model configuration in the
dlog event reads out, on the register, into `qftEvent`. -/
theorem dlogEvent_sub_reg (O : ProbReductionOracle M hB reps hreps a x g K)
    (hdual : ∀ w, dualVec M.B w = intVec w) (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    O.dlogEvent ⊆ {ω | (fun k => regMap (D := D) (ω k)) ∈ qftEvent (D := D) O} := by
  intro ω hω
  obtain ⟨k₀, hrec, hx⟩ := hω
  have hsa : ∀ k, ∃ z, M.sample (ω k) = liftReg (regMap (D := D) (ω k)) + intVec z :=
    fun k => sample_eq_lift_add hdual hP hc (ω k)
  choose z hz using hsa
  simp only [Set.mem_ofPred_eq, mem_qftEvent]
  refine ⟨k₀, ?_, hx⟩
  have hfun : (fun k => M.sample (ω k)) = fun k => liftReg (regMap (D := D) (ω k)) + intVec (z k) :=
    funext hz
  rw [hfun] at hrec
  unfold ProbReductionOracle.recover at hrec ⊢
  rw [hinv] at hrec
  exact hrec

/-- **Piece 4 (product form): QFT-law recovery with explicit loss `K·δ`.**
`K` i.i.d. QFT measurement outcomes of the centered truncated Gaussian register state
`Ψ_trunc` (width `t`, modulus `D`), post-processed on their centered lifts, recover a valid
discrete log with probability `≥ ((1−ε)/(1+ε))^K·p_red·(1 − 2^{−(m+2)}(1+ε')/(1−ε'))^K − K·δ`,
`δ = deltaQFT (m+2) D t`. -/
theorem regev_qft_recover (O : ProbReductionOracle M hB reps hreps a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ 1)
    {t : ℝ} (ht : 0 < t) (hdual : ∀ w, dualVec M.B w = intVec w)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red * (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K
        - K * deltaQFT (m + 2) D t
      ≤ ∑ u ∈ qftEvent (D := D) O,
          ∏ k, measPn (psiTrunc t : (Fin (m + 2) → ZMod D) → ℂ) (u k) := by
  have h1 := regev_prob_recover O hsol hε hsm hε' hgrid hp
  have h2 := jointProb_mono M (dlogEvent_sub_reg (D := D) O hdual hP hc hinv)
  rw [jointProb_reg_eq ht hP hc hs] at h2
  have h3 := qft_recover_transfer (pRef t) (measPn (psiTrunc t : (Fin (m + 2) → ZMod D) → ℂ))
    (pRef_nonneg ht) (measPn_nonneg _) (pRef_sum ht) (measPn_sum_one _ (psiTrunc_ne t)) K
    (qftEvent (D := D) O) (h1.trans h2)
  have h4 : tvDist (pRef t) (measPn (psiTrunc t : (Fin (m + 2) → ZMod D) → ℂ))
      ≤ deltaQFT (m + 2) D t := by
    rw [tvDist_comm]; exact tvDist_qft_ref ht
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

/-- **Piece 4 (union-bound form):** the same transfer from `regev_prob_recover_union`:
`≥ ((1−ε)/(1+ε))^K·p_red − K·2^{−(m+2)}(1+ε')/(1−ε') − K·δ`. -/
theorem regev_qft_recover_union (O : ProbReductionOracle M hB reps hreps a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    {t : ℝ} (ht : 0 < t) (hdual : ∀ w, dualVec M.B w = intVec w)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')))
        - K * deltaQFT (m + 2) D t
      ≤ ∑ u ∈ qftEvent (D := D) O,
          ∏ k, measPn (psiTrunc t : (Fin (m + 2) → ZMod D) → ℂ) (u k) := by
  have h1 := regev_prob_recover_union O hsol hε hsm hε' hgrid
  have h2 := jointProb_mono M (dlogEvent_sub_reg (D := D) O hdual hP hc hinv)
  rw [jointProb_reg_eq ht hP hc hs] at h2
  have h3 := qft_recover_transfer (pRef t) (measPn (psiTrunc t : (Fin (m + 2) → ZMod D) → ℂ))
    (pRef_nonneg ht) (measPn_nonneg _) (pRef_sum ht) (measPn_sum_one _ (psiTrunc_ne t)) K
    (qftEvent (D := D) O) (h1.trans h2)
  have h4 : tvDist (pRef t) (measPn (psiTrunc t : (Fin (m + 2) → ZMod D) → ℂ))
      ≤ deltaQFT (m + 2) D t := by
    rw [tvDist_comm]; exact tvDist_qft_ref ht
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

end Recover

end QWEEG.QFT
