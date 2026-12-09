module

public import QWEEG.PoissonGeneral

/-!
# QWEEG.PoissonMod — the **modulated** Poisson identity for every invertible `B`

`∑_{z∈ℤⁿ} ρ_s(Bz + c)·e^{−2πi⟨ξ, Bz + c⟩} = sⁿ/|det B| · ∑_{k∈ℤⁿ} e^{2πi⟨B^{-T}k, c⟩}·ρ_{1/s}(B^{-T}k + ξ)`
for every real shift `c` and every real modulation frequency `ξ` (no integrality, no `D`).
Same torus route as `poissonFor_general`: periodize the modulated integrand, expand it in a Fourier
series on `UnitAddTorus (Fin n)`, and evaluate coefficients with `fourier_gaussian_B` at the
shifted frequency `k + Bᵀξ`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real Complex MeasureTheory UnitAddTorus Topology

variable {n : ℕ}

/-- The modulation character `e^{−2πi⟨ξ, v⟩}`. -/
noncomputable def modChar (ξ v : Euc n) : ℂ := Complex.exp (-(2 * π * I * (inner ℝ ξ v : ℂ)))

theorem norm_modChar (ξ v : Euc n) : ‖modChar ξ v‖ = 1 := by
  unfold modChar
  rw [show -(2 * π * I * (inner ℝ ξ v : ℂ)) = ((-(2 * π * inner ℝ ξ v)) : ℝ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem continuous_modChar (ξ : Euc n) : Continuous (modChar ξ) := by
  unfold modChar; fun_prop

/-- The modulated integrand `x ↦ ρ_s(Bx + c)·e^{−2πi⟨ξ, Bx + c⟩}` on `Fin n → ℝ`. -/
noncomputable def hfunM (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c ξ : Euc n) (x : Fin n → ℝ) : ℂ :=
  (hfun B s c x : ℂ) * modChar ξ (B (WithLp.toLp 2 x) + c)

theorem norm_hfunM (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c ξ : Euc n) (x : Fin n → ℝ) :
    ‖hfunM B s c ξ x‖ = hfun B s c x := by
  rw [hfunM, norm_mul, norm_modChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hfun_nonneg B s c x)]

theorem continuous_hfunM (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c ξ : Euc n) :
    Continuous (hfunM B s c ξ) := by
  have h1 : Continuous (fun x : Fin n → ℝ => (WithLp.toLp 2 x : Euc n)) := PiLp.continuous_toLp 2 _
  exact (Complex.continuous_ofReal.comp (continuous_hfun B s c)).mul
    ((continuous_modChar ξ).comp ((B.continuous.comp h1).add continuous_const))

/-- The modulated periodization `x ↦ ∑_z ρ_s(B(x+z)+c)·e^{−2πi⟨ξ, B(x+z)+c⟩}`. -/
noncomputable def perBM (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c ξ : Euc n) (x : Fin n → ℝ) : ℂ :=
  ∑' z, hfunM B s c ξ (x + intR z)

theorem continuous_perBM (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c ξ : Euc n) :
    Continuous (perBM B s c ξ) := by
  rw [continuous_iff_continuousAt]
  intro x0
  set R := ‖(WithLp.toLp 2 x0 : Euc n)‖ + 1
  set U : Set (Fin n → ℝ) := {x | ‖(WithLp.toLp 2 x : Euc n)‖ < R}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hx0 : x0 ∈ U := by show _ < _; linarith
  have hon : ContinuousOn (perBM B s c ξ) U := by
    refine continuousOn_tsum (fun z => ((continuous_hfunM B s c ξ).comp
      (continuous_id.add continuous_const)).continuousOn)
      ((summable_theta_B B hs).mul_left
        (Real.exp (π * (‖(B : Euc n →L[ℝ] Euc n)‖ * R + ‖c‖) ^ 2 / s ^ 2)))
      fun z x hx => ?_
    rw [norm_hfunM]
    exact hfun_shift_le B hs c (le_of_lt hx) z
  exact hon.continuousAt (hU.mem_nhds hx0)

theorem perBM_add_intR (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c ξ : Euc n) (x : Fin n → ℝ)
    (y : Fin n → ℤ) : perBM B s c ξ (x + intR y) = perBM B s c ξ x := by
  unfold perBM
  conv_rhs => rw [← (Equiv.addLeft y).tsum_eq]
  congr 1; funext z
  congr 1
  simp only [Equiv.coe_addLeft]
  funext i; simp only [Pi.add_apply, intR, Int.cast_add]; ring

theorem perBM_zero (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c ξ : Euc n) :
    perBM B s c ξ 0 = ∑' z : Fin n → ℤ, (gaussianWeight s ‖B (intVec z) + c‖ : ℂ) *
      modChar ξ (B (intVec z) + c) := by
  unfold perBM
  refine tsum_congr fun z => ?_
  have h : (WithLp.toLp 2 ((0 : Fin n → ℝ) + intR z) : Euc n) = intVec z := by
    rw [zero_add]; rfl
  simp only [hfunM, hfun, h]

noncomputable def perCM (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c ξ : Euc n) :
    C(Fin n → ℝ, ℂ) :=
  ⟨perBM B s c ξ, continuous_perBM B hs c ξ⟩

theorem perCM_factors (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c ξ : Euc n) :
    Function.FactorsThrough (perCM B hs c ξ) (qTC n) := fun a b h => by
  obtain ⟨y, rfl⟩ := qT_eq h
  simp [perCM, perBM_add_intR]

/-- The modulated periodization descended to `UnitAddTorus (Fin n)`. -/
noncomputable def perTM (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c ξ : Euc n) :
    C(UnitAddTorus (Fin n), ℂ) :=
  (isQuotientMap_qTC n).lift (perCM B hs c ξ) (perCM_factors B hs c ξ)

theorem perTM_qT (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c ξ : Euc n) (x : Fin n → ℝ) :
    perTM B hs c ξ (qT n x) = perBM B s c ξ x :=
  DFunLike.congr_fun ((isQuotientMap_qTC n).lift_comp (perCM B hs c ξ) (perCM_factors B hs c ξ)) x

/-- The modulated coefficient integrand `e_k(y)·hfunM(y)`. -/
noncomputable def ekhM (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c ξ : Euc n) (k : Fin n → ℤ)
    (y : Fin n → ℝ) : ℂ :=
  ek k y * hfunM B s c ξ y

theorem norm_ekhM (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c ξ : Euc n) (k : Fin n → ℤ)
    (y : Fin n → ℝ) : ‖ekhM B s c ξ k y‖ = hfun B s c y := by
  rw [ekhM, norm_mul, norm_ek, one_mul, norm_hfunM]

theorem continuous_ekhM (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c ξ : Euc n) (k : Fin n → ℤ) :
    Continuous (ekhM B s c ξ k) :=
  (continuous_ek k).mul (continuous_hfunM B s c ξ)

theorem integrable_ekhM (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c ξ : Euc n)
    (k : Fin n → ℤ) : Integrable (ekhM B s c ξ k) := by
  refine ⟨(continuous_ekhM B s c ξ k).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_unfold]
  exact lt_of_le_of_lt (tsum_le_tsum fun z =>
    lintegral_cube_le B hs c _ (norm_ekhM B s c ξ k) z) (lt_top_iff_ne_top.2 (tsum_cube_ne_top B hs c))

/-- The modulated Fourier integral: frequency `k` plus `Bᵀξ`. -/
theorem integral_ekhM (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : 0 < s) (c ξ : Euc n)
    (k : Fin n → ℤ) :
    ∫ y, ekhM B s c ξ k y =
      ((s ^ n / absDet B : ℝ) : ℂ) *
        (Complex.exp (2 * π * I * (inner ℝ (dualVec B k) c : ℂ)) *
          (gaussianWeight (1 / s) ‖dualVec B k + ξ‖ : ℂ)) := by
  set η : Euc n := intVec k + ContinuousLinearMap.adjoint (B : Euc n →L[ℝ] Euc n) ξ with hη
  have hdη : dualMap B η = dualVec B k + ξ := by
    rw [hη, map_add, dualMap_right]; rfl
  have h2 : ∫ y, ekhM B s c ξ k y = ∫ v : Euc n,
      modChar ξ c * ((gaussianWeight s ‖B v + c‖ : ℂ) *
        Complex.exp (-(2 * π * I * (inner ℝ η v : ℂ)))) := by
    rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ekhM, ek, hfunM, hfun, modChar, hη]
    simp only [inner_add_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe]
    rw [mul_left_comm, mul_left_comm (Complex.exp (-(2 * π * I * (inner ℝ ξ c : ℂ)))),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h2, integral_const_mul, fourier_gaussian_B B hs c η, hdη, modChar, inner_add_left]
  rw [show ((s ^ n / absDet B : ℝ) : ℂ) * (Complex.exp (2 * π * I *
      ((inner ℝ (dualVec B k) c + inner ℝ ξ c : ℝ) : ℂ)) *
        (gaussianWeight (1 / s) ‖dualVec B k + ξ‖ : ℂ)) =
      Complex.exp (2 * π * I * (inner ℝ ξ c : ℂ)) * (((s ^ n / absDet B : ℝ) : ℂ) *
        (Complex.exp (2 * π * I * (inner ℝ (dualVec B k) c : ℂ)) *
          (gaussianWeight (1 / s) ‖dualVec B k + ξ‖ : ℂ))) by
    push_cast; rw [mul_add, Complex.exp_add]; ring]
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

theorem mFourierCoeff_perTM (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : 0 < s) (c ξ : Euc n)
    (k : Fin n → ℤ) :
    mFourierCoeff (perTM B hs.ne' c ξ) k =
      ((s ^ n / absDet B : ℝ) : ℂ) *
        (Complex.exp (2 * π * I * (inner ℝ (dualVec B k) c : ℂ)) *
          (gaussianWeight (1 / s) ‖dualVec B k + ξ‖ : ℂ)) := by
  have hs' := hs.ne'
  rw [mFourierCoeff_eq_integral _ k 0]
  have hset : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      cube n := by ext x; simp [cube]
  rw [hset]
  have h1 : ∀ x : Fin n → ℝ, mFourier (-k) (fun i => (x i : UnitAddCircle)) •
      perTM B hs' c ξ (fun i => (x i : UnitAddCircle)) = ∑' z, ekhM B s c ξ k (x + intR z) := by
    intro x
    change mFourier (-k) (qT n x) • perTM B hs' c ξ (qT n x) = _
    rw [mFourier_neg_qT, perTM_qT, smul_eq_mul, perBM, ← tsum_mul_left]
    exact tsum_congr fun z => by rw [ekhM, ek_add_intR]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
  rw [integral_tsum (f := fun z x => ekhM B s c ξ k (x + intR z)) (fun z =>
      ((continuous_ekhM B s c ξ k).comp
      (continuous_id.add (continuous_const (y := intR z)))).aestronglyMeasurable)
    (ne_top_of_le_ne_top (tsum_cube_ne_top B hs' c)
      (tsum_le_tsum fun z => lintegral_cube_le B hs' c _ (norm_ekhM B s c ξ k) z))]
  rw [← integral_unfold (ekhM B s c ξ k) (integrable_ekhM B hs' c ξ k), ← integral_ekhM B hs c ξ k]

/-- **The modulated Poisson identity for every invertible `B`** (arbitrary real `c`, `ξ`):
`∑_z ρ_s(Bz+c)·e^{−2πi⟨ξ,Bz+c⟩} = sⁿ/|det B|·∑_k e^{2πi⟨B^{-T}k,c⟩}·ρ_{1/s}(B^{-T}k + ξ)`. -/
theorem poissonMod_general (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : 0 < s) (c ξ : Euc n) :
    ∑' z : Fin n → ℤ, (gaussianWeight s ‖B (intVec z) + c‖ : ℂ) * modChar ξ (B (intVec z) + c) =
      ((s ^ n / absDet B : ℝ) : ℂ) * ∑' k : Fin n → ℤ,
        Complex.exp (2 * π * I * (inner ℝ (dualVec B k) c : ℂ)) *
          (gaussianWeight (1 / s) ‖dualVec B k + ξ‖ : ℂ) := by
  have hs' := hs.ne'
  have hsum : Summable (mFourierCoeff (perTM B hs' c ξ)) := by
    refine Summable.of_norm ?_
    have hg : Summable (fun k : Fin n → ℤ => gaussianWeight (1 / s) ‖dualVec B k + ξ‖) := by
      simpa [GLattice.ofEquiv, dualVec, dualEquiv] using
        (GLattice.ofEquiv (dualEquiv B)).summable_mass (one_div_ne_zero hs') ξ
    have := hg.mul_left (s ^ n / absDet B)
    refine this.congr fun k => ?_
    rw [mFourierCoeff_perTM B hs c ξ k, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by positivity) (absDet_pos B).le),
      abs_of_pos (gaussianWeight_pos _ _),
      show (2 * π * I * (inner ℝ (dualVec B k) c : ℂ)) =
        ((2 * π * inner ℝ (dualVec B k) c : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have h := hasSum_mFourier_series_apply_of_summable hsum (qT n 0)
  rw [perTM_qT, perBM_zero] at h
  rw [← h.tsum_eq]
  simp_rw [mFourier_qT_zero, smul_eq_mul, mul_one, mFourierCoeff_perTM B hs c ξ]
  rw [tsum_mul_left]

end QWEEG
