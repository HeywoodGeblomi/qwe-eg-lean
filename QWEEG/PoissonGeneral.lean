module

public import QWEEG.PoissonDiag

/-!
# QWEEG.PoissonGeneral — toward `PoissonFor B` for general invertible `B`

Route: periodize `x ↦ ρ_s(Bx + c)` over `ℤⁿ`, expand it in a Fourier series on
`UnitAddTorus (Fin n)` (`hasSum_mFourier_series_apply_of_summable`), and evaluate the
coefficients as Fourier transforms on `ℝⁿ`.

Proved here:
* `integral_comp_B`: `∫ f(By) dy = |det B|⁻¹ ∫ f` (Haar pushforward);
* `fourier_gaussian_std`: `∫ ρ_s(y) e^{-2πi⟨η,y⟩} dy = sⁿ ρ_{1/s}(η)`;
* `fourier_gaussian_B`: **`∫ ρ_s(Bx+c) e^{-2πi⟨ξ,x⟩} dx = sⁿ/|det B| · e^{2πi⟨B^{-T}ξ,c⟩} ρ_{1/s}(B^{-T}ξ)`**,
  i.e. the Fourier coefficients appearing in `PoissonFor B`.
-/

@[expose] public section

namespace QWEEG

open Real Complex MeasureTheory

variable {n : ℕ}

/-- Change of variables under `B`: `∫ f(B y) dy = |det B|⁻¹ ∫ f`. -/
theorem integral_comp_B (B : Euc n ≃L[ℝ] Euc n) {f : Euc n → ℂ} (hf : Continuous f) :
    ∫ y, f (B y) = ((absDet B)⁻¹ : ℝ) • ∫ x, f x := by
  have hdet : LinearMap.det (B : Euc n →ₗ[ℝ] Euc n) ≠ 0 :=
    (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Euc n))) hdet
  rw [← MeasureTheory.integral_map B.continuous.aemeasurable hf.aestronglyMeasurable]
  have : Measure.map (B : Euc n → Euc n) volume =
      Measure.map ((B : Euc n →ₗ[ℝ] Euc n) : Euc n → Euc n) volume := rfl
  rw [this, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
  rfl

theorem cpow_sq_half {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ((s : ℂ) ^ 2) ^ ((n : ℂ) / 2) = (s : ℂ) ^ n := by
  have h1 : ((s : ℂ) ^ 2) = ((s ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow (sq_nonneg s)]
  have h3 : (s ^ 2 : ℝ) ^ ((n : ℝ) / 2) = s ^ n := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
    rw [show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [h3]; push_cast; rfl

/-- Gaussian Fourier integral on `ℝⁿ` (repo convention):
`∫ exp(-π‖y‖²/s²) e^{-2πi⟨η,y⟩} dy = sⁿ exp(-π s²‖η‖²)`. -/
theorem fourier_gaussian_std {s : ℝ} (hs : 0 < s) (η : Euc n) :
    ∫ y : Euc n, Complex.exp (-((π / s ^ 2 : ℝ) : ℂ) * (‖y‖ : ℂ) ^ 2 +
        (-(2 * π * I)) * (inner ℝ η y : ℂ)) =
      (s : ℂ) ^ n * (Real.exp (-π * s ^ 2 * ‖η‖ ^ 2) : ℂ) := by
  have hb : 0 < (((π / s ^ 2 : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hI := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb (-(2 * π * I)) η
  rw [hI]
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have e1 : (π : ℂ) / ((π / s ^ 2 : ℝ) : ℂ) = (s : ℂ) ^ 2 := by
    push_cast; field_simp
  rw [e1, Fintype.card_fin, cpow_sq_half hs n]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  have : I ^ 2 = -1 := I_sq
  field_simp
  ring_nf
  rw [this]; ring

theorem inner_dualMap (B : Euc n ≃L[ℝ] Euc n) (ξ y : Euc n) :
    inner ℝ (dualMap B ξ) y = inner ℝ ξ (B.symm y) :=
  ContinuousLinearMap.adjoint_inner_left (B.symm : Euc n →L[ℝ] Euc n) y ξ

theorem gaussianWeight_inv (s r : ℝ) (hs : s ≠ 0) :
    gaussianWeight (1 / s) r = Real.exp (-π * s ^ 2 * r ^ 2) := by
  unfold gaussianWeight; congr 1; field_simp

/-- **Fourier transform of the shifted quadratic-form Gaussian** `x ↦ ρ_s(Bx + c)`:
`∫ ρ_s(Bx+c) e^{-2πi⟨ξ,x⟩} dx = sⁿ/|det B| · e^{2πi⟨B^{-T}ξ, c⟩} ρ_{1/s}(B^{-T}ξ)`. -/
theorem fourier_gaussian_B (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : 0 < s) (c ξ : Euc n) :
    ∫ x : Euc n, (gaussianWeight s ‖B x + c‖ : ℂ) *
        Complex.exp (-(2 * π * I * (inner ℝ ξ x : ℂ))) =
      ((s ^ n / absDet B : ℝ) : ℂ) *
        (Complex.exp (2 * π * I * (inner ℝ (dualMap B ξ) c : ℂ)) *
          (gaussianWeight (1 / s) ‖dualMap B ξ‖ : ℂ)) := by
  set η := dualMap B ξ with hη
  set Φ : Euc n → ℂ := fun y => (gaussianWeight s ‖y + c‖ : ℂ) *
    Complex.exp (-(2 * π * I * (inner ℝ ξ (B.symm y) : ℂ))) with hΦ
  have hΦc : Continuous Φ := by
    simp only [hΦ, gaussianWeight]
    fun_prop
  have h1 : (fun x : Euc n => (gaussianWeight s ‖B x + c‖ : ℂ) *
      Complex.exp (-(2 * π * I * (inner ℝ ξ x : ℂ)))) = fun x => Φ (B x) := by
    funext x; simp [hΦ]
  rw [h1, integral_comp_B B hΦc, ← integral_sub_right_eq_self Φ c]
  have h2 : (fun y => Φ (y - c)) = fun y =>
      Complex.exp (2 * π * I * (inner ℝ η c : ℂ)) *
        Complex.exp (-((π / s ^ 2 : ℝ) : ℂ) * (‖y‖ : ℂ) ^ 2 +
          (-(2 * π * I)) * (inner ℝ η y : ℂ)) := by
    funext y
    simp only [hΦ, sub_add_cancel, map_sub, inner_sub_right, hη, inner_dualMap]
    rw [gaussianWeight, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h2, integral_const_mul, fourier_gaussian_std hs η, gaussianWeight_inv s _ hs.ne']
  rw [Complex.real_smul]
  push_cast
  ring

end QWEEG
