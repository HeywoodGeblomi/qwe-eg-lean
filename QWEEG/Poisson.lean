module

public import QWEEG.DiscreteGaussian

/-!
# QWEEG.Poisson — Poisson summation for the Gaussian on `ℤ^n`, and the mass-doubling bound

The analytic engine behind Banaszczyk's tail bound, built from mathlib's one-dimensional
Gaussian Poisson summation `Real.tsum_exp_neg_mul_int_sq`
(`∑ₖ exp(-π a k²) = a^{-1/2} ∑ₖ exp(-π k²/a)`, i.e. the Gaussian is Fourier self-dual).

* `theta1 a = ∑_{k∈ℤ} exp(-π a k²)`; summability (`theta1_summable`), antitonicity.
* `theta1_quarter_le` : **`θ(a/4) ≤ 2 θ(a)`** — from Poisson summation + antitonicity
  (`θ(a/4) = 2a^{-1/2} θ(4/a) ≤ 2a^{-1/2} θ(1/a) = 2θ(a)`).
* `thetaN n a = ∑_{x∈ℤⁿ} exp(-π a ‖x‖²)` with the **Euclidean** `‖x‖² = ∑ xᵢ²`; proved summable
  and equal to `θ(a)ⁿ` (`thetaN_spec`, induction via `Fin.consEquiv` and products of tsums).
* `thetaN_quarter_le` : `Θₙ(a/4) ≤ 2ⁿ Θₙ(a)`.
* `rhoSum_eucl` : in the repo's `rhoSum` language, `ρ_s(ℤⁿ) = Θₙ(1/s²)`, and
  `rhoSum_two_mul_le` : **`ρ_{2s}(ℤⁿ) ≤ 2ⁿ ρ_s(ℤⁿ)`** (mass doubling on `ℤⁿ`, fully proved), with
  `rhoSum_eucl_summable` discharging the full-lattice summability for `ℤⁿ`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real

/-! ## One dimension -/

/-- The one-dimensional Gaussian theta sum `θ(a) = ∑_{k∈ℤ} exp(-π a k²)`. -/
noncomputable def theta1 (a : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-π * a * (k : ℝ) ^ 2)

theorem theta1_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-π * a * (k : ℝ) ^ 2)) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 ha 0).congr fun k => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  congr 1; ring

theorem theta1_summable' {b : ℝ} (hb : 0 < b) :
    Summable (fun k : ℤ => Real.exp (-π / b * (k : ℝ) ^ 2)) :=
  (theta1_summable (inv_pos.2 hb)).congr fun k => by rw [div_eq_mul_inv]

theorem theta1_nonneg (a : ℝ) : 0 ≤ theta1 a := tsum_nonneg fun _ => (Real.exp_pos _).le

/-- **Poisson-summation doubling in one dimension:** `θ(a/4) ≤ 2 θ(a)`. -/
theorem theta1_quarter_le {a : ℝ} (ha : 0 < a) : theta1 (a / 4) ≤ 2 * theta1 a := by
  unfold theta1
  rw [Real.tsum_exp_neg_mul_int_sq (by positivity : (0 : ℝ) < a / 4),
    Real.tsum_exp_neg_mul_int_sq ha]
  have hpos : 0 < a ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
  have hs : (a / 4) ^ (1 / 2 : ℝ) = a ^ (1 / 2 : ℝ) / 2 := by
    rw [Real.div_rpow ha.le (by norm_num)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsum : ∑' k : ℤ, Real.exp (-π / (a / 4) * (k : ℝ) ^ 2) ≤
      ∑' k : ℤ, Real.exp (-π / a * (k : ℝ) ^ 2) := by
    refine Summable.tsum_le_tsum (fun k => ?_) (theta1_summable' (by positivity))
      (theta1_summable' ha)
    apply Real.exp_le_exp.mpr
    have h1 : π / a ≤ π / (a / 4) :=
      div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith)
    have h2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    rw [neg_div, neg_div, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right h1 h2
  rw [hs]
  have hinv : 0 ≤ 1 / a ^ (1 / 2 : ℝ) := by positivity
  calc 1 / (a ^ (1 / 2 : ℝ) / 2) * ∑' k : ℤ, Real.exp (-π / (a / 4) * (k : ℝ) ^ 2)
      = 2 * (1 / a ^ (1 / 2 : ℝ) * ∑' k : ℤ, Real.exp (-π / (a / 4) * (k : ℝ) ^ 2)) := by
        field_simp
    _ ≤ 2 * (1 / a ^ (1 / 2 : ℝ) * ∑' k : ℤ, Real.exp (-π / a * (k : ℝ) ^ 2)) := by
        gcongr

/-! ## `n` dimensions (Euclidean norm on `ℤⁿ`) -/

/-- Euclidean squared norm `‖x‖² = ∑ᵢ xᵢ²` of an integer vector. -/
noncomputable def sqNorm {n : ℕ} (x : Fin n → ℤ) : ℝ := ∑ i, ((x i : ℝ)) ^ 2

theorem sqNorm_nonneg {n : ℕ} (x : Fin n → ℤ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Euclidean norm `‖x‖₂ = √(∑ᵢ xᵢ²)`. -/
noncomputable def eucl {n : ℕ} (x : Fin n → ℤ) : ℝ := Real.sqrt (sqNorm x)

theorem eucl_sq {n : ℕ} (x : Fin n → ℤ) : eucl x ^ 2 = sqNorm x :=
  Real.sq_sqrt (sqNorm_nonneg x)

theorem sqNorm_cons {n : ℕ} (k : ℤ) (y : Fin n → ℤ) :
    sqNorm (Fin.cons k y : Fin (n + 1) → ℤ) = (k : ℝ) ^ 2 + sqNorm y := by
  simp [sqNorm, Fin.sum_univ_succ]

/-- Gaussian term on `ℤⁿ`. -/
noncomputable def thetaTerm {n : ℕ} (a : ℝ) (x : Fin n → ℤ) : ℝ := Real.exp (-π * a * sqNorm x)

theorem thetaTerm_cons {n : ℕ} (a : ℝ) (k : ℤ) (y : Fin n → ℤ) :
    thetaTerm a (Fin.cons k y : Fin (n + 1) → ℤ) =
      Real.exp (-π * a * (k : ℝ) ^ 2) * thetaTerm a y := by
  rw [thetaTerm, thetaTerm, sqNorm_cons, ← Real.exp_add]; congr 1; ring

/-- `Θₙ(a) = ∑_{x∈ℤⁿ} exp(-π a ‖x‖²)`. -/
noncomputable def thetaN (n : ℕ) (a : ℝ) : ℝ := ∑' x : Fin n → ℤ, thetaTerm a x

/-- **`Θₙ` is summable and factorises:** `Θₙ(a) = θ(a)ⁿ`. -/
theorem thetaN_spec {a : ℝ} (ha : 0 < a) :
    ∀ n : ℕ, Summable (thetaTerm (n := n) a) ∧ thetaN n a = theta1 a ^ n
  | 0 => by
    have h1 : ∀ x : Fin 0 → ℤ, thetaTerm a x = 1 := fun x => by simp [thetaTerm, sqNorm]
    have hs : HasSum (thetaTerm (n := 0) a) 1 := by
      have := hasSum_single (f := thetaTerm (n := 0) a) (default : Fin 0 → ℤ)
        (fun b hb => absurd (Subsingleton.elim b default) hb)
      rwa [h1] at this
    exact ⟨hs.summable, by rw [thetaN, hs.tsum_eq, pow_zero]⟩
  | n + 1 => by
    obtain ⟨hs, he⟩ := thetaN_spec ha n
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    have hcomp : (thetaTerm a ∘ e) =
        fun p : ℤ × (Fin n → ℤ) => Real.exp (-π * a * (p.1 : ℝ) ^ 2) * thetaTerm a p.2 := by
      funext p; exact thetaTerm_cons a p.1 p.2
    have hprod : Summable
        (fun p : ℤ × (Fin n → ℤ) => Real.exp (-π * a * (p.1 : ℝ) ^ 2) * thetaTerm a p.2) :=
      (theta1_summable ha).mul_of_nonneg hs (fun _ => (Real.exp_pos _).le)
        (fun _ => (Real.exp_pos _).le)
    refine ⟨e.summable_iff.mp (hcomp ▸ hprod), ?_⟩
    rw [thetaN, ← Equiv.tsum_eq e (thetaTerm a)]
    change ∑' c, (thetaTerm a ∘ e) c = _
    rw [hcomp, ← (theta1_summable ha).tsum_mul_tsum hs hprod]
    rw [show ∑' x : Fin n → ℤ, thetaTerm a x = thetaN n a from rfl, he, pow_succ, theta1]
    ring

/-- **Mass doubling on `ℤⁿ`:** `Θₙ(a/4) ≤ 2ⁿ Θₙ(a)`. -/
theorem thetaN_quarter_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    thetaN n (a / 4) ≤ 2 ^ n * thetaN n a := by
  rw [(thetaN_spec (by positivity) n).2, (thetaN_spec ha n).2, ← mul_pow]
  exact pow_le_pow_left₀ (theta1_nonneg _) (theta1_quarter_le ha) n

/-! ## In the repo's `rhoSum` language -/

theorem gaussianWeight_eucl {n : ℕ} (s : ℝ) (x : Fin n → ℤ) :
    gaussianWeight s (eucl x) = thetaTerm (1 / s ^ 2) x := by
  rw [gaussianWeight, eucl_sq, thetaTerm]; congr 1; ring

theorem gaussianWeight_two_mul_eucl {n : ℕ} (s : ℝ) (x : Fin n → ℤ) :
    gaussianWeight (2 * s) (eucl x) = thetaTerm (1 / s ^ 2 / 4) x := by
  rw [gaussianWeight, eucl_sq, thetaTerm]; congr 1; ring

/-- `ρ_s(ℤⁿ) = Θₙ(1/s²)`. -/
theorem rhoSum_eucl (n : ℕ) (s : ℝ) :
    rhoSum s (eucl (n := n)) = thetaN n (1 / s ^ 2) := by
  unfold rhoSum thetaN; simp_rw [gaussianWeight_eucl]

/-- **Full-lattice summability for `ℤⁿ`, proved** (the `DiscreteGaussianModel.summable` residue,
discharged for the integer lattice). -/
theorem rhoSum_eucl_summable (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    Summable (fun x : Fin n → ℤ => gaussianWeight s (eucl x)) := by
  simp_rw [gaussianWeight_eucl]
  exact (thetaN_spec (by positivity) n).1

/-- **`ρ_{2s}(ℤⁿ) ≤ 2ⁿ ρ_s(ℤⁿ)`** — mass doubling on the integer lattice, from Poisson summation. -/
theorem rhoSum_two_mul_le (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    rhoSum (2 * s) (eucl (n := n)) ≤ 2 ^ n * rhoSum s (eucl (n := n)) := by
  have : rhoSum (2 * s) (eucl (n := n)) = thetaN n (1 / s ^ 2 / 4) := by
    unfold rhoSum thetaN; simp_rw [gaussianWeight_two_mul_eucl]
  rw [this, rhoSum_eucl]
  exact thetaN_quarter_le (by positivity) n

end QWEEG
