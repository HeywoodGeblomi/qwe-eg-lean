module

public import QWEEG.QFTCoset

/-!
# QWEEG.Discharge — discharging the side hypotheses of the final theorems

1. **Canonical representatives** of `ℤⁿ ⧸ range(Bᵀ)` via `Quotient.out` (drops `reps`/`IsReps`).

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

/-! ## 1. Canonical class representatives via `Quotient.out` -/

section CanonReps

variable {n : ℕ} {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B)

/-- The class group `ℤⁿ ⧸ range(Bᵀ)` (≅ `L*/ℤⁿ`). -/
abbrev DualQuot : Type := (Fin n → ℤ) ⧸ LinearMap.range hB.dualIdx

theorem natCard_dualQuot_pos : 0 < Nat.card (DualQuot hB) := by
  have h := hB.card_dual_quot
  have hp := absDet_pos B
  rw [← h] at hp
  exact_mod_cast hp

instance finite_dualQuot : Finite (DualQuot hB) :=
  Nat.finite_of_card_ne_zero (natCard_dualQuot_pos hB).ne'

/-- `N = |ℤⁿ ⧸ range(Bᵀ)| = |det B|`. -/
noncomputable def canonN : ℕ := Nat.card (DualQuot hB)

theorem canonN_eq_absDet : (canonN hB : ℝ) = absDet B := hB.card_dual_quot

/-- A fixed enumeration `Fin N ≃ ℤⁿ ⧸ range(Bᵀ)`. -/
noncomputable def canonEquiv : Fin (canonN hB) ≃ DualQuot hB :=
  (Finite.equivFin (DualQuot hB)).symm

/-- **Canonical representatives:** `reps j = (canonEquiv j).out`. -/
noncomputable def canonReps (j : Fin (canonN hB)) : Fin n → ℤ := Quotient.out (canonEquiv hB j)

theorem mk_canonReps (j : Fin (canonN hB)) :
    (Submodule.Quotient.mk (canonReps hB j) : DualQuot hB) = canonEquiv hB j :=
  Quotient.out_eq _

/-- **The canonical representatives form a complete irredundant system:**
`∀ w, ∃! j, w − reps j ∈ range(Bᵀ)`. -/
theorem canonReps_spec (w : Fin n → ℤ) :
    ∃! j, w - canonReps hB j ∈ LinearMap.range hB.dualIdx := by
  refine ⟨(canonEquiv hB).symm (Submodule.Quotient.mk w), ?_, ?_⟩
  · show w - canonReps hB _ ∈ LinearMap.range hB.dualIdx
    rw [← Submodule.Quotient.eq, mk_canonReps, Equiv.apply_symm_apply]
  · intro j hj
    rw [← Submodule.Quotient.eq, mk_canonReps] at hj
    rw [hj, Equiv.symm_apply_apply]

theorem DualCosetModel.canonIsReps (M : DualCosetModel n) (hB : IsIntegral M.B) :
    M.IsReps hB (canonReps hB) :=
  canonReps_spec hB

end CanonReps

section CanonRecover

variable {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)} {hB : IsIntegral M.B}
  {a : Fin m → G} {x g : G} {K : ℕ}

/-- `regev_prob_recover` with the canonical representatives (no `reps`/`IsReps` input). -/
theorem regev_prob_recover_canon
    (O : ProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ 1) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red *
        (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K ≤ M.jointProb K O.dlogEvent :=
  regev_prob_recover O hsol hε hsm hε' hgrid hp

/-- `regev_prob_recover_union` with the canonical representatives. -/
theorem regev_prob_recover_union_canon
    (O : ProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')))
      ≤ M.jointProb K O.dlogEvent :=
  regev_prob_recover_union O hsol hε hsm hε' hgrid

open QFT in
/-- `regev_qft_recover_det` with the canonical representatives. -/
theorem regev_qft_recover_det_canon {D : ℕ} [NeZero D]
    (O : ProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ 1)
    {t : ℝ} (ht : 0 < t) (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red * (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O,
          ∏ k, (latEnum (dualDiv_of_dvd hB hdet) hB (M.canonIsReps hB)).measAvg
            (psiTrunc t) (u k) :=
  regev_qft_recover_det O hsol hε hsm hε' hgrid hp ht hdet hP hc hs hinv

open QFT in
/-- `regev_qft_recover_det_union` with the canonical representatives. -/
theorem regev_qft_recover_det_union_canon {D : ℕ} [NeZero D]
    (O : ProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    {t : ℝ} (ht : 0 < t) (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')))
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O,
          ∏ k, (latEnum (dualDiv_of_dvd hB hdet) hB (M.canonIsReps hB)).measAvg
            (psiTrunc t) (u k) :=
  regev_qft_recover_det_union O hsol hε hsm hε' hgrid ht hdet hP hc hs hinv

end CanonRecover

/-! ## 2. Mod-`ℤⁿ`-invariant reduction oracles (`hinv` derived) -/

/-- A **mod-`ℤⁿ`-invariant probabilistic reduction oracle**: a `ProbReductionOracle` whose
post-processing reads each sample only modulo `ℤ^{m+2}`. -/
structure InvProbReductionOracle {G : Type*} [CommGroup G] {m : ℕ} (M : DualCosetModel (m + 2))
    (hB : IsIntegral M.B) {N : ℕ} (reps : Fin N → (Fin (m + 2) → ℤ)) (hreps : M.IsReps hB reps)
    (a : Fin m → G) (x g : G) (K : ℕ) extends ProbReductionOracle M hB reps hreps a x g K where
  /-- `reduce` is invariant under integer shifts of each sample. -/
  reduce_inv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
    reduce (fun k => v k + intVec (z k)) = reduce v

namespace InvProbReductionOracle

variable {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)} {hB : IsIntegral M.B}
  {N : ℕ} {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps} {a : Fin m → G}
  {x g : G} {K : ℕ}

/-- **`hinv` derived** from the oracle's own invariance field. -/
theorem hinv (O : InvProbReductionOracle M hB reps hreps a x g K)
    (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ) :
    O.toProbReductionOracle.reduce (fun k => v k + intVec (z k)) =
      O.toProbReductionOracle.reduce v :=
  O.reduce_inv v z

/-- Any oracle whose `reduce` factors through `(ℝ/ℤ)^{m+2}` samplewise is invariant: build it from
a `ProbReductionOracle` and an invariance proof. -/
def ofInv (O : ProbReductionOracle M hB reps hreps a x g K)
    (h : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    InvProbReductionOracle M hB reps hreps a x g K :=
  { O with reduce_inv := h }

end InvProbReductionOracle

section InvRecover

open QFT

variable {D : ℕ} [NeZero D] {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)}
  {hB : IsIntegral M.B} {N : ℕ} {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps}
  {a : Fin m → G} {x g : G} {K : ℕ}

/-- `regev_qft_recover_det` for an invariant oracle: **no `hinv` premise**. -/
theorem regev_qft_recover_det_inv (O : InvProbReductionOracle M hB reps hreps a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ 1)
    {t : ℝ} (ht : 0 < t) (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red * (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O.toProbReductionOracle,
          ∏ k, (latEnum (dualDiv_of_dvd hB hdet) hB hreps).measAvg (psiTrunc t) (u k) :=
  regev_qft_recover_det O.toProbReductionOracle hsol hε hsm hε' hgrid hp ht hdet hP hc hs O.hinv

/-- `regev_qft_recover_det_union` for an invariant oracle: **no `hinv` premise**. -/
theorem regev_qft_recover_det_union_inv (O : InvProbReductionOracle M hB reps hreps a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    {t : ℝ} (ht : 0 < t) (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')))
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O.toProbReductionOracle,
          ∏ k, (latEnum (dualDiv_of_dvd hB hdet) hB hreps).measAvg (psiTrunc t) (u k) :=
  regev_qft_recover_det_union O.toProbReductionOracle hsol hε hsm hε' hgrid ht hdet hP hc hs
    O.hinv

end InvRecover

end QWEEG
