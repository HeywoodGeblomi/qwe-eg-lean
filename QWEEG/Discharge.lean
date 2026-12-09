module

public import QWEEG.QFTCoset
public import QWEEG.PoissonMod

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

/-! ## 3. Numeric `hgrid`: smoothing of `(1/D)ℤⁿ` at `s = 1/(√2 t)` -/

section Grid

open Real QFT

variable {n : ℕ}

/-- For `P = (1/D)·I`, the dual map is `D·I`: `B^{-T}` of `P` sends `x ↦ D·x`. -/
theorem dualMap_scalar {D : ℕ} (hD : (D : ℝ) ≠ 0) {P : Euc n ≃L[ℝ] Euc n}
    (hP : ∀ v, P v = (D : ℝ)⁻¹ • v) (x : Euc n) : dualMap P x = (D : ℝ) • x := by
  have hsymm : ∀ y, P.symm y = (D : ℝ) • y := by
    intro y
    apply P.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hP, smul_smul, inv_mul_cancel₀ hD, one_smul]
  refine ext_inner_right ℝ (fun y => ?_)
  rw [inner_dualMap, hsymm, real_inner_smul_right, real_inner_smul_left]

theorem gaussianWeight_scale (W c r : ℝ) (hc : c ≠ 0) :
    gaussianWeight W (c * r) = gaussianWeight (W / c) r := by
  unfold gaussianWeight; congr 1; field_simp

theorem tsum_gauss_eq_one_add_wrapTail {a : ℝ} (ha : 0 < a) :
    ∑' z : ℤ, gaussianWeight a (z : ℝ) = 1 + wrapTail a := by
  rw [(summable_gauss_int ha).tsum_eq_add_tsum_ite 0]
  simp [wrapTail, gaussianWeight_zero]

/-- **The dual mass of the grid factorizes:** for `P = (1/D)·I`,
`ρ_W(P^* ℤⁿ) = ρ_W(Dℤⁿ) = (∑_{k∈ℤ} ρ_W(D k))ⁿ = (1 + wrapTail(W/D))ⁿ`. -/
theorem rhoSum_dualPts_scalar {D : ℕ} [NeZero D] {P : Euc n ≃L[ℝ] Euc n}
    (hP : ∀ v, P v = (D : ℝ)⁻¹ • v) {W : ℝ} (hW : 0 < W) :
    rhoSum W (dualPts P) = (1 + wrapTail (W / D)) ^ n := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hpt : ∀ w : Fin n → ℤ, gaussianWeight W (dualPts P w) =
      ∏ i, gaussianWeight (W / D) (w i : ℝ) := by
    intro w
    rw [dualPts, dualVec, dualMap_scalar hD.ne' hP, norm_smul, Real.norm_eq_abs, abs_of_pos hD,
      gaussianWeight_scale _ _ _ hD.ne']
    simp only [gaussianWeight, ← Real.exp_sum]
    congr 1
    rw [norm_intVec_sq, sqNorm, Finset.mul_sum, Finset.sum_div]
  rw [rhoSum, tsum_congr hpt, tsum_pi_prod_real (fun _ k => gaussianWeight (W / D) (k : ℝ))
    (fun _ => summable_gauss_norm (by positivity)), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, tsum_gauss_eq_one_add_wrapTail (by positivity)]

/-- **The explicit grid-smoothing error** at `s = 1/(√2 t)`:
`ε'(n, D, t) = (1 + wrapTail(√2 t/D))ⁿ − 1`, where
`wrapTail(√2 t/D) = ∑_{z≠0} e^{−π D² z²/(2t²)} ≈ 2e^{−πD²/(2t²)}`. -/
noncomputable def gridEps (n D : ℕ) (t : ℝ) : ℝ := (1 + wrapTail (√2 * t / D)) ^ n - 1

theorem gridEps_nonneg (n D : ℕ) (t : ℝ) : 0 ≤ gridEps n D t := by
  have := wrapTail_nonneg (√2 * t / D)
  unfold gridEps
  have : 1 ≤ (1 + wrapTail (√2 * t / D)) ^ n := one_le_pow₀ (by linarith)
  linarith

/-- **`hgrid` discharged:** `P = (1/D)·I` is `gridEps`-smoothing at `s = dualWidthRho t`. -/
theorem isSmooth_grid {D : ℕ} [NeZero D] {P : Euc n ≃L[ℝ] Euc n}
    (hP : ∀ v, P v = (D : ℝ)⁻¹ • v) {t : ℝ} (ht : 0 < t) :
    IsSmooth P (gridEps n D t) (dualWidthRho t) := by
  unfold IsSmooth
  have h1 : 1 / dualWidthRho t = √2 * t := by rw [dualWidthRho]; field_simp
  rw [h1, rhoSum_dualPts_scalar hP (by positivity), gridEps]
  linarith

theorem isSmooth_grid_model {D : ℕ} [NeZero D] {M : DualCosetModel n}
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) {t : ℝ} (ht : 0 < t) (hs : M.s = dualWidthRho t) :
    IsSmooth M.P (gridEps n D t) M.s := by
  rw [hs]; exact isSmooth_grid hP ht

end Grid

section FinalDet

open QFT

variable {D : ℕ} [NeZero D] {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)}
  {hB : IsIntegral M.B} {a : Fin m → G} {x g : G} {K : ℕ}

/-- **Combined discharge (product form):** canonical representatives, invariant oracle, explicit
grid smoothing `ε' = gridEps (m+2) D t`. Remaining premises: `L*`-smoothing `hsm`, the numeric
conditions `gridEps < 1` and `2^{−(m+2)}(1+ε')/(1−ε') ≤ 1`, `|det B| ∣ D`, and the model shape. -/
theorem regev_qft_recover_det_final
    (O : InvProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {t : ℝ} (ht : 0 < t) (hε' : gridEps (m + 2) D t < 1)
    (hp : (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)) ≤ 1)
    (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red *
        (1 - (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t))) ^ K
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O.toProbReductionOracle,
          ∏ k, (latEnum (dualDiv_of_dvd hB hdet) hB (M.canonIsReps hB)).measAvg
            (psiTrunc t) (u k) :=
  regev_qft_recover_det_inv O hsol hε hsm hε' (isSmooth_grid_model hP ht hs) hp ht hdet hP hc hs

/-- **Combined discharge (union-bound form).** -/
theorem regev_qft_recover_det_union_final
    (O : InvProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {t : ℝ} (ht : 0 < t) (hε' : gridEps (m + 2) D t < 1)
    (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red
        - K * ((1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)))
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O.toProbReductionOracle,
          ∏ k, (latEnum (dualDiv_of_dvd hB hdet) hB (M.canonIsReps hB)).measAvg
            (psiTrunc t) (u k) :=
  regev_qft_recover_det_union_inv O hsol hε hsm hε' (isSmooth_grid_model hP ht hs) ht hdet hP hc
    hs

end FinalDet

/-! ## 4. Arbitrary `D`: the `hD`-free `L*` Poisson form of the coset state -/

section ArbitraryD

open Real QFT

variable {n D : ℕ} [NeZero D]

theorem intVec_neg' (w : Fin n → ℤ) : intVec (-w) = -intVec w := by
  ext i; simp [intVec]

theorem dualVec_neg (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) : dualVec B (-w) = -dualVec B w := by
  rw [dualVec, intVec_neg', map_neg]; rfl

theorem inner_liftReg_intVec (u : Fin n → ZMod D) (y : Fin n → ℤ) :
    inner ℝ (liftReg u) (intVec y) = (∑ i, (y i : ℝ) * ((u i).valMinAbs : ℝ)) / D := by
  rw [PiLp.inner_apply, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [liftReg, intVec, RCLike.inner_apply, conj_trivial]
  ring

theorem gaussZ_eq_norm (t : ℝ) (y : Fin n → ℤ) : gaussZ t y = gaussianWeight t ‖intVec y‖ := by
  rw [gaussZ, gaussianWeight, norm_intVec_sq, sqNorm]

/-- **The coset state's register DFT as one modulated Poisson sum over `L*`, for arbitrary `D`**
(any integral `B`, any modulus `D`, e.g. a power of `2`; **no** `DualDiv`, no `|det B| ∣ D`):
`dftN Ψ_per^{L+v₀}(u) = (tⁿ/|det B|)·∑_{w} e^{−2πi⟨B^{-T}w, v₀⟩}·ρ_{1/t}(B^{-T}w − ũ/D)`.
Proof: the collapse lemma `dftN_cosetPer`, reindex `L + v₀ = B ℤⁿ + v₀`, then
`poissonMod_general` at `c = v₀`, `ξ = ũ/D`. -/
theorem dftN_cosetPer_Lstar_general {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B) {t : ℝ}
    (ht : 0 < t) (v₀ : Fin n → ℤ) (u : Fin n → ZMod D) :
    dftN (cosetPer B t v₀) u = ((t : ℂ) ^ n / (absDet B : ℂ)) *
      ∑' w : Fin n → ℤ, Complex.exp (-(2 * π * Complex.I *
          (inner ℝ (dualVec B w) (intVec v₀) : ℝ))) *
        ((gaussianWeight (1 / t) ‖dualVec B w - liftReg u‖ : ℝ) : ℂ) := by
  classical
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [dftN_cosetPer ht]
  set f : (Fin n → ℤ) → (Fin n → ℤ) := fun z => (hB z).choose + v₀ with hf
  have hfv : ∀ z, intVec (f z) = B (intVec z) + intVec v₀ := by
    intro z; rw [hf, intVec_add]; exact congrArg (· + intVec v₀) (hB z).choose_spec.symm
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg intVec hab
    rw [hfv, hfv, add_left_inj] at h
    exact intVec_injective (B.injective h)
  set F : (Fin n → ℤ) → ℂ := fun y => if InCoset B v₀ y then (gaussZ t y : ℂ) *
      Complex.exp (-(2 * π * Complex.I * (∑ i, (y i : ℂ) * ((u i).valMinAbs : ℂ)) / D)) else 0
    with hF
  have hsupp : Function.support F ⊆ Set.range f := by
    intro y hy
    simp only [Function.mem_support, hF] at hy
    split_ifs at hy with hc
    · obtain ⟨z, hz⟩ := hc
      exact ⟨z, intVec_injective (by rw [hfv, hz])⟩
    · exact absurd rfl hy
  rw [← hinj.tsum_eq hsupp]
  have hterm : ∀ z, F (f z) = (gaussianWeight t ‖B (intVec z) + intVec v₀‖ : ℂ) *
      modChar (liftReg u) (B (intVec z) + intVec v₀) := by
    intro z
    have hc : InCoset B v₀ (f z) := ⟨z, hfv z⟩
    simp only [hF, hc, ↓reduceIte]
    rw [gaussZ_eq_norm, hfv, modChar, ← hfv, inner_liftReg_intVec]
    congr 2
    push_cast
    ring
  rw [tsum_congr hterm, poissonMod_general B ht (intVec v₀) (liftReg u)]
  rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq]
  push_cast
  congr 1
  refine tsum_congr (fun w => ?_)
  simp only [Equiv.neg_apply, dualVec_neg, inner_neg_left]
  rw [show -dualVec B w + liftReg u = -(dualVec B w - liftReg u) by abel, norm_neg]
  push_cast
  ring_nf

end ArbitraryD

end QWEEG
