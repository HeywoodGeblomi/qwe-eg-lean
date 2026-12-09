module

public import QWEEG.Poisson

/-!
# QWEEG.PoissonZn — the shifted Gaussian Poisson identity on `ℤⁿ`

For `s > 0` and `c ∈ ℝⁿ` (`poisson_shift_Zn`):

  `∑_{z∈ℤⁿ} exp(-π‖z + c‖²/s²) = sⁿ · ∑_{w∈ℤⁿ} e^{2πi⟨w,c⟩} · exp(-π s²‖w‖²)`,

i.e. `ρ_s(ℤⁿ + c) = sⁿ/det(ℤⁿ) · ∑_{w∈(ℤⁿ)*} e^{2πi⟨w,c⟩} ρ_{1/s}(w)` in the repo's convention
`gaussianWeight s r = exp(-π r²/s²)` (so `ρ_{1/s}(w) = exp(-π s²‖w‖²)`, `det ℤⁿ = 1`,
`(ℤⁿ)* = ℤⁿ`). Proof: the 1-D case from mathlib's `Complex.tsum_exp_neg_quadratic`
(`poisson_shift_1d`), then a general product formula for `tsum` over `Fin n → ℤ`
(`tsum_pi_prod`).

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real Complex

/-- **Product formula** for absolutely summable families: `∑_{z∈ℤⁿ} ∏ᵢ fᵢ(zᵢ) = ∏ᵢ ∑ₖ fᵢ(k)`. -/
theorem tsum_pi_prod : ∀ {n : ℕ} (f : Fin n → ℤ → ℂ), (∀ i, Summable (fun k => ‖f i k‖)) →
    Summable (fun z : Fin n → ℤ => ‖∏ i, f i (z i)‖) ∧
      ∑' z : Fin n → ℤ, ∏ i, f i (z i) = ∏ i, ∑' k, f i k
  | 0, f, _ => by
    have hs : HasSum (fun z : Fin 0 → ℤ => ∏ i, f i (z i)) 1 := by simp
    have hn : HasSum (fun z : Fin 0 → ℤ => ‖∏ i, f i (z i)‖) 1 := by simp
    exact ⟨hn.summable, by rw [hs.tsum_eq]; simp⟩
  | n + 1, f, hf => by
    obtain ⟨hs, he⟩ := tsum_pi_prod (fun i : Fin n => f i.succ) (fun i => hf i.succ)
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    have hcomp : (fun z : Fin (n + 1) → ℤ => ∏ i, f i (z i)) ∘ e =
        fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      funext p
      simp [e, Fin.consEquiv, Fin.prod_univ_succ]
    have hncomp : (fun z : Fin (n + 1) → ℤ => ‖∏ i, f i (z i)‖) ∘ e =
        fun p : ℤ × (Fin n → ℤ) => ‖f 0 p.1‖ * ‖∏ i : Fin n, f i.succ (p.2 i)‖ := by
      funext p
      change ‖((fun z : Fin (n + 1) → ℤ => ∏ i, f i (z i)) ∘ e) p‖ = _
      rw [hcomp, norm_mul]
    have hprod : Summable
        (fun p : ℤ × (Fin n → ℤ) => ‖f 0 p.1‖ * ‖∏ i : Fin n, f i.succ (p.2 i)‖) :=
      (hf 0).mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine ⟨e.summable_iff.mp (hncomp ▸ hprod), ?_⟩
    rw [← Equiv.tsum_eq e]
    change ∑' p, ((fun z : Fin (n + 1) → ℤ => ∏ i, f i (z i)) ∘ e) p = _
    rw [hcomp, ← tsum_mul_tsum_of_summable_norm (hf 0) hs, he, Fin.prod_univ_succ]

/-- One-dimensional shifted Gaussian domination: summability of `exp(-π(k+c)²/s²)`. -/
theorem summable_shift_1d {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Summable (fun k : ℤ => Real.exp (-π * ((k : ℝ) + c) ^ 2 / s ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    ((theta1_summable (by positivity : (0 : ℝ) < 1 / (2 * s ^ 2))).mul_left
      (Real.exp (π * c ^ 2 / s ^ 2)))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs2 : 0 < s ^ 2 := by positivity
  have key : (k : ℝ) ^ 2 / 2 ≤ ((k : ℝ) + c) ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) + 2 * c)]
  have ht : 0 < π / s ^ 2 := by positivity
  have e1 : -π * ((k : ℝ) + c) ^ 2 / s ^ 2 = (π / s ^ 2) * (-((k : ℝ) + c) ^ 2) := by ring
  have e2 : π * c ^ 2 / s ^ 2 + -π * (1 / (2 * s ^ 2)) * (k : ℝ) ^ 2 =
      (π / s ^ 2) * (c ^ 2 - (k : ℝ) ^ 2 / 2) := by field_simp; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (by linarith) ht.le

theorem summable_dual_1d {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Summable (fun w : ℤ => ‖Complex.exp (2 * π * I * c * w) *
      (Real.exp (-π * s ^ 2 * (w : ℝ) ^ 2) : ℂ)‖) := by
  refine (theta1_summable (by positivity : (0 : ℝ) < s ^ 2)).congr fun w => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : (2 * π * I * c * w : ℂ) = ((2 * π * c * w : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Shifted Poisson identity in one dimension:**
`∑ₖ exp(-π(k+c)²/s²) = s · ∑_w e^{2πicw} exp(-π s² w²)`. -/
theorem poisson_shift_1d {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∑' k : ℤ, (Real.exp (-π * ((k : ℝ) + c) ^ 2 / s ^ 2) : ℂ) =
      (s : ℂ) * ∑' w : ℤ, Complex.exp (2 * π * I * c * w) *
        (Real.exp (-π * s ^ 2 * (w : ℝ) ^ 2) : ℂ) := by
  have ha : 0 < ((s : ℂ) ^ 2).re := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]; positivity
  have h := Complex.tsum_exp_neg_quadratic ha (I * c)
  have hsq : ((s : ℂ) ^ 2) ^ (1 / 2 : ℂ) = s := by
    rw [← Complex.ofReal_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (sq_nonneg s), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hlhs : ∑' w : ℤ, Complex.exp (2 * π * I * c * w) *
      (Real.exp (-π * s ^ 2 * (w : ℝ) ^ 2) : ℂ) =
      ∑' n : ℤ, Complex.exp (-π * (s : ℂ) ^ 2 * (n : ℂ) ^ 2 + 2 * π * (I * c) * n) := by
    congr 1; funext w
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hlhs, h, hsq, ← mul_assoc, mul_one_div_cancel hs0, one_mul]
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  congr 1; funext k
  rw [Complex.ofReal_exp]
  congr 1
  simp only [Equiv.neg_apply, Int.cast_neg]
  push_cast
  have hI : I * (I * (c : ℂ)) = -c := by rw [← mul_assoc, I_mul_I]; ring
  rw [hI]
  field_simp
  ring

/-- **Shifted Gaussian Poisson identity on `ℤⁿ`:**
`∑_{z∈ℤⁿ} exp(-π‖z+c‖²/s²) = sⁿ ∑_{w∈ℤⁿ} e^{2πi⟨w,c⟩} exp(-π s²‖w‖²)`. -/
theorem poisson_shift_Zn {n : ℕ} {s : ℝ} (hs : 0 < s) (c : Fin n → ℝ) :
    ((∑' z : Fin n → ℤ, Real.exp (-π * (∑ i, ((z i : ℝ) + c i) ^ 2) / s ^ 2) : ℝ) : ℂ) =
      (s : ℂ) ^ n * ∑' w : Fin n → ℤ,
        Complex.exp (2 * π * I * ∑ i, (c i : ℂ) * (w i : ℂ)) *
          (Real.exp (-π * s ^ 2 * ∑ i, ((w i : ℝ)) ^ 2) : ℂ) := by
  set f : Fin n → ℤ → ℂ := fun i k => (Real.exp (-π * ((k : ℝ) + c i) ^ 2 / s ^ 2) : ℂ)
  set g : Fin n → ℤ → ℂ := fun i w => Complex.exp (2 * π * I * c i * w) *
    (Real.exp (-π * s ^ 2 * (w : ℝ) ^ 2) : ℂ)
  have hf : ∀ i, Summable (fun k => ‖f i k‖) := fun i =>
    (summable_shift_1d hs (c i)).congr fun k => by
      simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hg : ∀ i, Summable (fun w => ‖g i w‖) := fun i => summable_dual_1d hs (c i)
  have hL : ((∑' z : Fin n → ℤ, Real.exp (-π * (∑ i, ((z i : ℝ) + c i) ^ 2) / s ^ 2) : ℝ) : ℂ)
      = ∑' z : Fin n → ℤ, ∏ i, f i (z i) := by
    rw [Complex.ofReal_tsum]
    congr 1; funext z
    simp only [f, ← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum, Finset.sum_div]
  have hR : ∀ w : Fin n → ℤ, Complex.exp (2 * π * I * ∑ i, (c i : ℂ) * (w i : ℂ)) *
      (Real.exp (-π * s ^ 2 * ∑ i, ((w i : ℝ)) ^ 2) : ℂ) = ∏ i, g i (w i) := by
    intro w
    simp only [g, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum,
      ← Complex.exp_sum]
    congr 2
    · rw [Finset.mul_sum]; congr 1; funext i; ring
    · rw [Finset.mul_sum]
  rw [hL, (tsum_pi_prod f hf).2]
  simp_rw [hR]
  rw [(tsum_pi_prod g hg).2, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  congr 1; funext i
  exact poisson_shift_1d hs (c i)

end QWEEG
