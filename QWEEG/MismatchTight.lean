module

public import QWEEG.RecoverG

/-!
# QWEEG.MismatchTight — the tightened grid-mismatch bound `mismatchQFT' = O(√n·t/D)`

Supersedes `mismatchQFT` (`Mismatch.lean`, kept unchanged, growth `n·t^{3/2}/D`).

* **Equal norms (no factor 2).** `tvDist_measPn_le_of_l2_eq`: if `‖Ψ‖₂ = ‖Φ‖₂` then
  `TV(measPn Ψ, measPn Φ) ≤ ‖Ψ − Φ‖₂/‖Φ‖₂`, straight from `tvDist_sq_le_l2` (no
  `norm_normalize_sub_le`). The off-grid phase and a global phase are unit-modulus.
* **Centering (`n → √n`), any parity of `D`.** A global phase `e^{−2πi⟨δ,μ𝟙⟩/D}` (`cPhase`,
  invisible to `measPn`) replaces `⟨δ, x̃⟩` by `⟨δ, x̃ − μ𝟙⟩`, with `μ = meanT D t` the exact 1-D
  mean of `ρ_t(r̃)²` on the box. Then the cross terms vanish exactly (`cross_centered_zero`) for
  odd **and** even `D` — the unpaired endpoint `r̃ = D/2` is absorbed into `μ`, no small error
  term — and the diagonal is the 1-D variance (`diag_centered_le`, `quad_centered_le`).
* **Box mass (`t^{3/2} → t`).** `sum_wTr_ge`: `∑_{r} ρ_t(r̃)² ≥ e^{−π/2}·min(t,D)/2` (elementary
  count of the points `0,1,…,⌊min(t,D)/2⌋`), replacing the crude lower bound `1`.
* `mismatchQFT' n D t = √(π²·n·varBoundT D t/D²)`,
  `varBoundT D t = 2e^{π/2}·t²·ρ_t(ℤ)/(π·e·min(t,D))`; `tvDist_offState_le'`,
  `tvDist_offState_ref'`.
* **Leading order** (`mismatchQFT'_le`): for `1 ≤ t ≤ D`, `mismatchQFT' ≤ cMis·√n·t/D`,
  `cMis = π√(2e^{π/2}θ(1)/(πe)) ≈ 3.48`, via Poisson summation `ρ_t(ℤ) = t·θ(t²)`
  (`tsum_gauss_eq_theta`).
* Wiring: `deltaMargin'`, `tvDist_regLawG_measAvgL'`, `regev_qft_recover_margin'`,
  `regev_qft_recover_margin_union'`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real QFT

variable {n D : ℕ} [NeZero D]

/-! ## Equal-norm TV bound (no normalization factor 2) -/

theorem l2_smul_real {ι : Type*} [Fintype ι] (r : ℝ) (a : ι → ℂ) :
    l2 (fun i => (r : ℂ) * a i) = |r| * l2 a := by
  rw [l2, l2]
  simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- **TV ≤ ℓ²/‖·‖ for equal-norm states:** if `‖Ψ‖₂ = ‖Φ‖₂` then
`TV(measPn Ψ, measPn Φ) ≤ ‖Ψ − Φ‖₂/‖Φ‖₂` (no factor 2). -/
theorem tvDist_measPn_le_of_l2_eq (Ψ Φ : (Fin n → ZMod D) → ℂ) (hΦ : ∃ v, Φ v ≠ 0)
    (hn : l2 Ψ = l2 Φ) :
    tvDist (measPn Ψ) (measPn Φ) ≤ l2 (Ψ - Φ) / l2 Φ := by
  have hΦ0 := l2_pos_of_ne Φ hΦ
  have hΨ : ∃ v, Ψ v ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : l2 Ψ = 0 := by simp [l2, h]
    linarith
  have hDn : (0 : ℝ) < Real.sqrt ((D : ℝ) ^ n) :=
    Real.sqrt_pos.mpr (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)) n)
  set c := l2 (dftN Φ) with hc
  have hcΨ : l2 (dftN Ψ) = c := by rw [hc, l2_dftN, l2_dftN, hn]
  have hc0 : 0 < c := by rw [hc, l2_dftN]; positivity
  have hT := tvDist_sq_le_l2 (normalize (dftN Ψ)) (normalize (dftN Φ))
    (sum_norm_normalize_sq _ (dftN_ne_of_ne Ψ hΨ)) (sum_norm_normalize_sq _ (dftN_ne_of_ne Φ hΦ))
  simp only [norm_normalize_sq] at hT
  rw [measPn_eq_intensity, measPn_eq_intensity]
  refine hT.trans (le_of_eq ?_)
  have hsub : (normalize (dftN Ψ) - normalize (dftN Φ)) =
      fun u => ((c⁻¹ : ℝ) : ℂ) * (dftN (Ψ - Φ)) u := by
    funext u
    simp only [Pi.sub_apply, QFT.normalize, dftN_sub, Complex.real_smul, mul_sub, hcΨ, ← hc]
  rw [hsub, l2_smul_real, abs_of_pos (inv_pos.mpr hc0), l2_dftN, hc, l2_dftN]
  field_simp

/-! ## One-dimensional moments of the truncated Gaussian weight -/

/-- The 1-D register weight `w(r) = ρ_t(r̃)² = |ψ_trunc,1(r)|²`. -/
noncomputable def wTr (t : ℝ) (r : ZMod D) : ℝ := gaussianWeight t (r.valMinAbs : ℝ) ^ 2

theorem wTr_nonneg (t : ℝ) (r : ZMod D) : 0 ≤ wTr t r := by unfold wTr; positivity

/-- **Box-mass lower bound:** `∑_{r ∈ ZMod D} ρ_t(r̃)² ≥ e^{−π/2}·min(t,D)/2` (count the
`⌊min(t,D)/2⌋ + 1` points `0,1,…` of `[0, t/2]`, each of weight `≥ e^{−π/2}`). -/
theorem sum_wTr_ge {t : ℝ} (ht : 0 < t) :
    Real.exp (-(π / 2)) * (min t D / 2) ≤ ∑ r : ZMod D, wTr t r := by
  classical
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  set m := ⌊min t D / 2⌋₊ with hm
  have hm0 : 0 ≤ min t D / 2 := by positivity
  have hmle : (m : ℝ) ≤ min t D / 2 := Nat.floor_le hm0
  have hmt : (m : ℝ) ≤ t / 2 := hmle.trans (by gcongr; exact min_le_left _ _)
  have hmD : m ≤ D / 2 := by
    have h1 : (m : ℝ) ≤ D / 2 := hmle.trans (by gcongr; exact min_le_right _ _)
    have h2 : 2 * m ≤ D := by exact_mod_cast (by linarith : (2 * m : ℝ) ≤ D)
    omega
  have hval : ∀ k ∈ Finset.range (m + 1), ((k : ZMod D)).valMinAbs = k := fun k hk =>
    ZMod.valMinAbs_natCast_of_le_half (by
      have := Finset.mem_range.mp hk; omega)
  have hinj : Set.InjOn (fun k : ℕ => (k : ZMod D)) (Finset.range (m + 1)) := by
    intro a ha b hb hab
    have h1 := hval a ha
    have h2 := hval b hb
    simp only at hab
    rw [hab] at h1
    exact_mod_cast h1.symm.trans h2
  have hsub : ∑ k ∈ Finset.range (m + 1), wTr t (k : ZMod D) ≤ ∑ r : ZMod D, wTr t r := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun r _ _ => wTr_nonneg t r)
  have hterm : ∀ k ∈ Finset.range (m + 1), Real.exp (-(π / 2)) ≤ wTr t (k : ZMod D) := by
    intro k hk
    rw [wTr, hval k hk, gaussianWeight, ← Real.exp_nat_mul, Nat.cast_ofNat]
    apply Real.exp_le_exp.mpr
    have hk' : (k : ℝ) ≤ t / 2 := by
      have := Finset.mem_range.mp hk
      have : (k : ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsq : ((k : ℤ) : ℝ) ^ 2 ≤ t ^ 2 / 4 := by
      push_cast; nlinarith
    rw [show (2 : ℝ) * (-π * ((k : ℤ) : ℝ) ^ 2 / t ^ 2) = -(2 * π * ((k : ℤ) : ℝ) ^ 2 / t ^ 2) by
      ring, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hcount : min t D / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  calc Real.exp (-(π / 2)) * (min t D / 2)
      ≤ Real.exp (-(π / 2)) * ((m + 1 : ℕ) : ℝ) := by gcongr
    _ = ∑ _k ∈ Finset.range (m + 1), Real.exp (-(π / 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ k ∈ Finset.range (m + 1), wTr t (k : ZMod D) := Finset.sum_le_sum hterm
    _ ≤ _ := hsub

/-- The 1-D box mass `W = ∑_r ρ_t(r̃)²`. -/
noncomputable def massT (D : ℕ) [NeZero D] (t : ℝ) : ℝ := ∑ r : ZMod D, wTr t r

/-- The 1-D register mean `μ = (∑_r r̃·ρ_t(r̃)²)/W` (zero for odd `D`; for even `D` it carries the
single unpaired endpoint `r̃ = D/2`). -/
noncomputable def meanT (D : ℕ) [NeZero D] (t : ℝ) : ℝ :=
  (∑ r : ZMod D, (r.valMinAbs : ℝ) * wTr t r) / massT D t

theorem massT_pos {t : ℝ} (ht : 0 < t) : 0 < massT D t := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  exact lt_of_lt_of_le (by positivity) (sum_wTr_ge (D := D) ht)

/-- Centering kills the first moment exactly (any parity of `D`). -/
theorem sum_centered_zero {t : ℝ} (ht : 0 < t) :
    ∑ r : ZMod D, ((r.valMinAbs : ℝ) - meanT D t) * wTr t r = 0 := by
  have hW := massT_pos (D := D) ht
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show ∑ r : ZMod D, wTr t r = massT D t from rfl, meanT]
  field_simp
  ring

/-- Variance ≤ second moment. -/
theorem sum_centered_sq_le {t : ℝ} (ht : 0 < t) :
    ∑ r : ZMod D, ((r.valMinAbs : ℝ) - meanT D t) ^ 2 * wTr t r ≤
      ∑ r : ZMod D, (r.valMinAbs : ℝ) ^ 2 * wTr t r := by
  have h0 := sum_centered_zero (D := D) ht
  have hexp : ∀ r : ZMod D, ((r.valMinAbs : ℝ) - meanT D t) ^ 2 * wTr t r =
      (r.valMinAbs : ℝ) ^ 2 * wTr t r - 2 * meanT D t * (((r.valMinAbs : ℝ) - meanT D t) * wTr t r)
        - meanT D t ^ 2 * wTr t r := by intro r; ring
  rw [Finset.sum_congr rfl (fun r _ => hexp r), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h0, ← Finset.mul_sum]
  have : 0 ≤ meanT D t ^ 2 * ∑ r : ZMod D, wTr t r :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun r _ => wTr_nonneg t r))
  linarith

/-- The tight 1-D variance bound `2·e^{π/2}·t²·ρ_t(ℤ)/(π·e·min(t,D))`. -/
noncomputable def varBoundT (D : ℕ) (t : ℝ) : ℝ :=
  2 * Real.exp (π / 2) * t ^ 2 * (∑' k : ℤ, gaussianWeight t (k : ℝ)) /
    (π * Real.exp 1 * min t D)

theorem varBoundT_nonneg (D : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ varBoundT D t := by
  have : 0 ≤ ∑' k : ℤ, gaussianWeight t (k : ℝ) :=
    tsum_nonneg (fun k => (gaussianWeight_pos _ _).le)
  have hm : 0 ≤ min t D := le_min ht.le (Nat.cast_nonneg D)
  unfold varBoundT; positivity

/-- **1-D centered variance bound:** `∑_r (r̃ − μ)² ρ_t(r̃)² ≤ varBoundT D t · W`. -/
theorem centered_var_le {t : ℝ} (ht : 0 < t) :
    ∑ r : ZMod D, ((r.valMinAbs : ℝ) - meanT D t) ^ 2 * wTr t r ≤ varBoundT D t * massT D t := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  set S := ∑' k : ℤ, gaussianWeight t (k : ℝ) with hS
  have hS0 : 0 ≤ S := tsum_nonneg (fun k => (gaussianWeight_pos _ _).le)
  have hnum : ∑ r : ZMod D, (r.valMinAbs : ℝ) ^ 2 * wTr t r ≤ t ^ 2 / (π * Real.exp 1) * S := by
    have h1 : ∑ r : ZMod D, (r.valMinAbs : ℝ) ^ 2 * wTr t r ≤
        ∑ r : ZMod D, t ^ 2 / (π * Real.exp 1) * gaussianWeight t (r.valMinAbs : ℝ) :=
      Finset.sum_le_sum (fun r _ => moment_pt ht _)
    have h2 : ∑ r : ZMod D, gaussianWeight t (r.valMinAbs : ℝ) ≤ S :=
      sum_valMinAbs_le_tsum (f := fun k : ℤ => gaussianWeight t (k : ℝ))
        (fun k => (gaussianWeight_pos _ _).le) (summable_gauss_int ht)
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hm : 0 < min t D := lt_min ht hD
  have hW := sum_wTr_ge (D := D) ht
  have hkey : t ^ 2 / (π * Real.exp 1) * S =
      varBoundT D t * (Real.exp (-(π / 2)) * (min t D / 2)) := by
    rw [varBoundT, ← hS, Real.exp_neg]
    field_simp
  refine (sum_centered_sq_le ht).trans (hnum.trans ?_)
  rw [hkey]
  exact mul_le_mul_of_nonneg_left hW (varBoundT_nonneg D ht)

/-! ## `n` dimensions: the cross terms vanish, the diagonal is the 1-D variance -/

theorem norm_psiTrunc_sq' (t : ℝ) (x : Fin n → ZMod D) :
    ‖psiTrunc t x‖ ^ 2 = ∏ i, wTr t (x i) := norm_psiTrunc_sq t x

theorem sum_norm_psiTrunc_sq (t : ℝ) :
    ∑ x : Fin n → ZMod D, ‖psiTrunc t x‖ ^ 2 = ∏ _k : Fin n, massT D t := by
  show _ = ∏ _k : Fin n, ∑ r : ZMod D, wTr t r
  rw [← sum_prod_fin]
  exact Finset.sum_congr rfl (fun x _ => norm_psiTrunc_sq' t x)

/-- **Cross terms vanish** (`x ↦` product law; centering): for `i ≠ j`,
`∑ₓ (x̃ᵢ − μ)(x̃ⱼ − μ)|Ψ_trunc(x)|² = 0`. -/
theorem cross_centered_zero {t : ℝ} (ht : 0 < t) {i j : Fin n} (hij : i ≠ j) :
    ∑ x : Fin n → ZMod D, (((x i).valMinAbs : ℝ) - meanT D t) *
      (((x j).valMinAbs : ℝ) - meanT D t) * ‖psiTrunc t x‖ ^ 2 = 0 := by
  classical
  set F : Fin n → ZMod D → ℝ := fun k r =>
    (if k = i then ((r.valMinAbs : ℝ) - meanT D t) else 1) *
      (if k = j then ((r.valMinAbs : ℝ) - meanT D t) else 1) * wTr t r with hF
  have hl : ∀ x : Fin n → ZMod D, (((x i).valMinAbs : ℝ) - meanT D t) *
      (((x j).valMinAbs : ℝ) - meanT D t) * ‖psiTrunc t x‖ ^ 2 = ∏ k, F k (x k) := by
    intro x
    rw [norm_psiTrunc_sq']
    simp only [hF, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl (fun x _ => hl x), sum_prod_fin]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [hF, ↓reduceIte, hij, mul_one]
  exact sum_centered_zero ht

/-- **Diagonal term = 1-D variance:** `∑ₓ (x̃ᵢ − μ)²|Ψ_trunc(x)|² ≤ varBoundT·∑ₓ|Ψ_trunc(x)|²`. -/
theorem diag_centered_le {t : ℝ} (ht : 0 < t) (i : Fin n) :
    ∑ x : Fin n → ZMod D, (((x i).valMinAbs : ℝ) - meanT D t) ^ 2 * ‖psiTrunc t x‖ ^ 2 ≤
      varBoundT D t * ∑ x : Fin n → ZMod D, ‖psiTrunc t x‖ ^ 2 := by
  classical
  set C := varBoundT D t with hC
  set F : Fin n → ZMod D → ℝ := fun k r =>
    (if k = i then ((r.valMinAbs : ℝ) - meanT D t) ^ 2 else 1) * wTr t r with hF
  have hl : ∑ x : Fin n → ZMod D, (((x i).valMinAbs : ℝ) - meanT D t) ^ 2 *
      ‖psiTrunc t x‖ ^ 2 = ∏ k, ∑ r, F k r := by
    rw [← sum_prod_fin]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [norm_psiTrunc_sq']
    simp only [hF, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hl, sum_norm_psiTrunc_sq]
  calc ∏ k, ∑ r, F k r ≤ ∏ k : Fin n, ((if k = i then C else 1) * massT D t) := by
        refine Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg (fun r _ => ?_)) (fun k _ => ?_)
        · simp only [hF]; have := wTr_nonneg t r; split_ifs <;> positivity
        · simp only [hF]
          split_ifs
          · exact centered_var_le ht
          · simp [massT]
    _ = C * ∏ _k : Fin n, massT D t := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp

/-- **Quadratic form bound** (`n → √n`): for `|δᵢ| ≤ 1/2`,
`∑ₓ (∑ᵢ δᵢ(x̃ᵢ − μ))²|Ψ_trunc(x)|² ≤ (n/4)·varBoundT·∑ₓ|Ψ_trunc(x)|²`. -/
theorem quad_centered_le {t : ℝ} (ht : 0 < t) (δ : Fin n → ℝ) (hδ : ∀ i, |δ i| ≤ 1 / 2) :
    ∑ x : Fin n → ZMod D, (∑ i, δ i * (((x i).valMinAbs : ℝ) - meanT D t)) ^ 2 *
      ‖psiTrunc t x‖ ^ 2 ≤ (n / 4 * varBoundT D t) * ∑ x : Fin n → ZMod D, ‖psiTrunc t x‖ ^ 2 := by
  classical
  set P := ∑ x : Fin n → ZMod D, ‖psiTrunc t x‖ ^ 2 with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hV0 := varBoundT_nonneg D ht
  set y : (Fin n → ZMod D) → Fin n → ℝ := fun x i => ((x i).valMinAbs : ℝ) - meanT D t with hy
  have hexp : ∑ x : Fin n → ZMod D, (∑ i, δ i * y x i) ^ 2 * ‖psiTrunc t x‖ ^ 2 =
      ∑ i, ∑ j, δ i * δ j * ∑ x : Fin n → ZMod D, y x i * y x j * ‖psiTrunc t x‖ ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have hdiag : ∀ i, ∑ j, δ i * δ j * ∑ x : Fin n → ZMod D, y x i * y x j * ‖psiTrunc t x‖ ^ 2 =
      δ i ^ 2 * ∑ x : Fin n → ZMod D, y x i ^ 2 * ‖psiTrunc t x‖ ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [sq]
    · intro j _ hji
      rw [show ∑ x : Fin n → ZMod D, y x i * y x j * ‖psiTrunc t x‖ ^ 2 = 0 from
        cross_centered_zero ht (Ne.symm hji), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hδ2 : ∀ i, δ i ^ 2 ≤ 1 / 4 := fun i => by
    have := hδ i
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  change ∑ x : Fin n → ZMod D, (∑ i, δ i * y x i) ^ 2 * ‖psiTrunc t x‖ ^ 2 ≤ _
  rw [hexp, Finset.sum_congr rfl (fun i _ => hdiag i)]
  calc ∑ i, δ i ^ 2 * ∑ x : Fin n → ZMod D, y x i ^ 2 * ‖psiTrunc t x‖ ^ 2
      ≤ ∑ _i : Fin n, (1 / 4) * (varBoundT D t * P) := by
        refine Finset.sum_le_sum (fun i _ => mul_le_mul (hδ2 i) (diag_centered_le ht i)
          (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num))
    _ = (n / 4 * varBoundT D t) * P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## The centered off-grid state and the tightened bound -/

theorem dftN_const_mul (c : ℂ) (Φ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) :
    dftN (fun x => c * Φ x) u = c * dftN Φ u := by
  rw [dftN_apply, dftN_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => by ring)

/-- A global unit phase does not change the measurement law. -/
theorem measPn_const_mul {c : ℂ} (hc : ‖c‖ = 1) (Φ : (Fin n → ZMod D) → ℂ) :
    measPn (fun x => c * Φ x) = measPn Φ := by
  funext u
  simp only [measPn, dftN_const_mul, norm_mul, hc, one_mul]

/-- The global phase `e^{−2πi⟨δ, μ𝟙⟩/D}` that centers the off-grid phase. -/
noncomputable def cPhase (D : ℕ) [NeZero D] (t : ℝ) (δ : Fin n → ℝ) : ℂ :=
  Complex.exp (((-(2 * π * ((∑ i, δ i * meanT D t) / D)) : ℝ) : ℂ) * Complex.I)

theorem norm_cPhase (t : ℝ) (δ : Fin n → ℝ) : ‖cPhase D t δ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Pointwise centered phase bound: `|e^{−iα}e^{2πi⟨δ,x̃⟩/D} − 1| ≤ (2π/D)|∑ᵢ δᵢ(x̃ᵢ − μ)|`. -/
theorem norm_cPhase_offPhase_sub_one_sq (t : ℝ) (δ : Fin n → ℝ) (x : Fin n → ZMod D) :
    ‖cPhase D t δ * offPhase δ x - 1‖ ^ 2 ≤
      (2 * π / D) ^ 2 * (∑ i, δ i * (((x i).valMinAbs : ℝ) - meanT D t)) ^ 2 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  set φ : ℝ := 2 * π / D * ∑ i, δ i * (((x i).valMinAbs : ℝ) - meanT D t) with hφ
  have he : cPhase D t δ * offPhase δ x = Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [cPhase, offPhase, ← Complex.exp_add]
    congr 1
    rw [hφ]
    simp only [mul_sub, Finset.sum_sub_distrib]
    push_cast
    field_simp
    simp only [mul_comm ((meanT D t : ℝ) : ℂ)]
    ring
  have h1 : ‖cPhase D t δ * offPhase δ x - 1‖ ≤ |φ| := by
    rw [he]; exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs φ)
  calc ‖cPhase D t δ * offPhase δ x - 1‖ ^ 2 ≤ |φ| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := by rw [sq_abs, hφ, mul_pow]

/-- **The tightened grid-mismatch term**
`mismatchQFT' n D t = √(π²·n·varBoundT D t/D²) = (π/D)·√(n·varBoundT D t)`, with
`varBoundT D t = 2e^{π/2}t²ρ_t(ℤ)/(πe·min(t,D))`. For `1 ≤ t ≤ D` it is
`≤ cMis·√n·t/D` (`mismatchQFT'_le`). -/
noncomputable def mismatchQFT' (n D : ℕ) (t : ℝ) : ℝ :=
  √(π ^ 2 * n * varBoundT D t / D ^ 2)

theorem mismatchQFT'_nonneg (n D : ℕ) (t : ℝ) : 0 ≤ mismatchQFT' n D t := Real.sqrt_nonneg _

/-- **Tightened grid-mismatch TV bound, uniform over `δ ∈ [−1/2, 1/2]ⁿ`, any `D`:**
`TV(measPn(e^{2πi⟨δ,x̃⟩/D}·Ψ_trunc), measPn Ψ_trunc) ≤ mismatchQFT' n D t`. -/
theorem tvDist_offState_le' {t : ℝ} (ht : 0 < t) (δ : Fin n → ℝ) (hδ : ∀ i, |δ i| ≤ 1 / 2) :
    tvDist (measPn (offState δ (psiTrunc t : (Fin n → ZMod D) → ℂ)))
      (measPn (psiTrunc t : (Fin n → ZMod D) → ℂ)) ≤ mismatchQFT' n D t := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  set ψ : (Fin n → ZMod D) → ℂ := psiTrunc t with hψ
  set Φ : (Fin n → ZMod D) → ℂ := fun x => cPhase D t δ * offState δ ψ x with hΦ
  have hmeas : measPn Φ = measPn (offState δ ψ) := measPn_const_mul (norm_cPhase t δ) _
  have hnormx : ∀ x, ‖Φ x‖ = ‖ψ x‖ := fun x => by
    simp only [hΦ, offState, norm_mul, norm_cPhase, norm_offPhase, one_mul]
  have hl2 : l2 Φ = l2 ψ := by
    rw [l2, l2]; simp_rw [hnormx]
  set Kc : ℝ := π ^ 2 * n * varBoundT D t / D ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by have := varBoundT_nonneg D ht; rw [hKc]; positivity
  have hsum : ∑ x, ‖(Φ - ψ) x‖ ^ 2 ≤ Kc * ∑ x, ‖ψ x‖ ^ 2 := by
    calc ∑ x, ‖(Φ - ψ) x‖ ^ 2
        ≤ ∑ x, (2 * π / D) ^ 2 * ((∑ i, δ i * (((x i).valMinAbs : ℝ) - meanT D t)) ^ 2 *
            ‖ψ x‖ ^ 2) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          simp only [Pi.sub_apply, hΦ, offState]
          rw [show cPhase D t δ * (offPhase δ x * ψ x) - ψ x =
              (cPhase D t δ * offPhase δ x - 1) * ψ x by ring, norm_mul, mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (norm_cPhase_offPhase_sub_one_sq t δ x) (sq_nonneg _)
      _ = (2 * π / D) ^ 2 * ∑ x, (∑ i, δ i * (((x i).valMinAbs : ℝ) - meanT D t)) ^ 2 *
            ‖ψ x‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (2 * π / D) ^ 2 * ((n / 4 * varBoundT D t) * ∑ x, ‖ψ x‖ ^ 2) := by
          gcongr; exact quad_centered_le ht δ hδ
      _ = Kc * ∑ x, ‖ψ x‖ ^ 2 := by rw [hKc]; field_simp; ring
  have hl2pos : 0 < l2 ψ := l2_pos_of_ne ψ (psiTrunc_ne t)
  have hratio : l2 (Φ - ψ) ≤ √Kc * l2 ψ := by
    rw [l2, l2, ← Real.sqrt_mul hKc0]
    exact Real.sqrt_le_sqrt hsum
  rw [← hmeas]
  refine (tvDist_measPn_le_of_l2_eq Φ ψ (psiTrunc_ne t) hl2).trans ?_
  rw [div_le_iff₀ hl2pos]
  exact hratio

/-- **Tightened off-grid cross-term + truncation bound:**
`TV(measPn(e^{2πi⟨δ,x̃⟩/D}Ψ_trunc), pRef t) ≤ deltaQFT n D t + mismatchQFT' n D t`. -/
theorem tvDist_offState_ref' {t : ℝ} (ht : 0 < t) (δ : Fin n → ℝ) (hδ : ∀ i, |δ i| ≤ 1 / 2) :
    tvDist (measPn (offState δ (psiTrunc t : (Fin n → ZMod D) → ℂ))) (pRef t) ≤
      deltaQFT n D t + mismatchQFT' n D t := by
  have h1 := tvDist_offState_le' (D := D) ht δ hδ
  have h2 := tvDist_qft_ref (n := n) (D := D) ht
  have h3 := tvDist_triangle (measPn (offState δ (psiTrunc t : (Fin n → ZMod D) → ℂ)))
    (measPn (psiTrunc t : (Fin n → ZMod D) → ℂ)) (pRef t)
  linarith

/-! ## Leading order: `mismatchQFT' = O(√n·t/D)` -/

/-- Poisson summation: `ρ_t(ℤ) = t·θ(t²)`. -/
theorem tsum_gauss_eq_theta {t : ℝ} (ht : 0 < t) :
    ∑' k : ℤ, gaussianWeight t (k : ℝ) = t * theta1 (t ^ 2) := by
  have h := Real.tsum_exp_neg_mul_int_sq (by positivity : (0 : ℝ) < 1 / t ^ 2)
  have hl : (fun k : ℤ => gaussianWeight t (k : ℝ)) =
      fun k : ℤ => Real.exp (-π * (1 / t ^ 2) * (k : ℝ) ^ 2) := by
    funext k; rw [gaussianWeight]; congr 1; ring
  have hs : (1 / t ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / t := by
    rw [← Real.sqrt_eq_rpow, show (1 / t ^ 2 : ℝ) = (1 / t) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [show (∑' k : ℤ, gaussianWeight t (k : ℝ)) =
    ∑' k : ℤ, Real.exp (-π * (1 / t ^ 2) * (k : ℝ) ^ 2) by rw [hl], h, hs, theta1]
  have hr : (fun k : ℤ => Real.exp (-π / (1 / t ^ 2) * (k : ℝ) ^ 2)) =
      fun k : ℤ => Real.exp (-π * t ^ 2 * (k : ℝ) ^ 2) := by
    funext k; congr 1; field_simp
  rw [hr]; field_simp

theorem theta1_le_theta1_one {a : ℝ} (ha : 1 ≤ a) : theta1 a ≤ theta1 1 := by
  refine Summable.tsum_le_tsum (fun k => ?_) (theta1_summable (by linarith))
    (theta1_summable one_pos)
  apply Real.exp_le_exp.mpr
  have : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have h2 : π * 1 * (k : ℝ) ^ 2 ≤ π * a * (k : ℝ) ^ 2 := by gcongr
  linarith

/-- The leading-order constant `cMis = π·√(2e^{π/2}θ(1)/(πe))` (numerically `≈ 3.48`, using
`θ(1) = ∑ₖ e^{−πk²} ≈ 1.0864`; the numeric value is not formalized). -/
noncomputable def cMis : ℝ := π * √(2 * Real.exp (π / 2) * theta1 1 / (π * Real.exp 1))

/-- **Leading order:** for `1 ≤ t ≤ D`, `mismatchQFT' n D t ≤ cMis·√n·t/D`. -/
theorem mismatchQFT'_le {t : ℝ} (h1 : 1 ≤ t) (htD : t ≤ D) :
    mismatchQFT' n D t ≤ cMis * (√n * t / D) := by
  have ht : 0 < t := by linarith
  have hD : (0 : ℝ) < D := by linarith
  have hmin : min t D = t := min_eq_left htD
  have hθ0 : 0 ≤ theta1 1 := theta1_nonneg 1
  have hθ : theta1 (t ^ 2) ≤ theta1 1 := theta1_le_theta1_one (by nlinarith)
  set c0 : ℝ := 2 * Real.exp (π / 2) * theta1 1 / (π * Real.exp 1) with hc0
  have hc00 : 0 ≤ c0 := by rw [hc0]; positivity
  have hV : varBoundT D t ≤ c0 * t ^ 2 := by
    rw [varBoundT, hmin, tsum_gauss_eq_theta ht, hc0, div_le_iff₀ (by positivity)]
    have : 2 * Real.exp (π / 2) * t ^ 2 * (t * theta1 (t ^ 2)) ≤
        2 * Real.exp (π / 2) * t ^ 2 * (t * theta1 1) := by gcongr
    calc 2 * Real.exp (π / 2) * t ^ 2 * (t * theta1 (t ^ 2))
        ≤ 2 * Real.exp (π / 2) * t ^ 2 * (t * theta1 1) := this
      _ = 2 * Real.exp (π / 2) * theta1 1 / (π * Real.exp 1) * t ^ 2 *
            (π * Real.exp 1 * t) := by field_simp
  have hnn : 0 ≤ cMis * (√n * t / D) := by unfold cMis; positivity
  rw [mismatchQFT', ← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have hsq : (cMis * (√n * t / D)) ^ 2 = π ^ 2 * c0 * n * t ^ 2 / D ^ 2 := by
    rw [cMis, ← hc0, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hc00,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [hsq]
  have : π ^ 2 * n * varBoundT D t ≤ π ^ 2 * n * (c0 * t ^ 2) := by gcongr
  calc π ^ 2 * n * varBoundT D t / D ^ 2 ≤ π ^ 2 * n * (c0 * t ^ 2) / D ^ 2 := by gcongr
    _ = _ := by ring

/-! ## Wiring: `deltaMargin'` and the tightened `hD`-free recovery theorems -/

section Single'

variable {D : ℕ} [NeZero D] {n : ℕ} {M : DualCosetModel n} {hB : IsIntegral M.B}

/-- **Tightened `hD`-free single-sample `δ`:**
`deltaMargin' n D t ε = deltaQFT n D t + mismatchQFT' n D t + ε/(1−ε)`. -/
noncomputable def deltaMargin' (n D : ℕ) (t ε : ℝ) : ℝ :=
  deltaQFT n D t + mismatchQFT' n D t + ε / (1 - ε)

theorem tvDist_regLawG_measAvgL' {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) :
    tvDist (regLawG (D := D) (M := M) (reps := canonReps hB) t)
      (measAvgL M.B (psiTrunc t : (Fin n → ZMod D) → ℂ)) ≤ deltaMargin' n D t ε := by
  have hN : 0 < canonN hB := natCard_dualQuot_pos hB
  have h1 := tvDist_regLawG_mix (D := D) (M.canonIsReps hB) ht hε hsm
  have h2 : tvDist (mixG (D := D) (M := M) (reps := canonReps hB) (fun _ => pRef t))
      (measAvgL M.B (psiTrunc t : (Fin n → ZMod D) → ℂ)) ≤
        deltaQFT n D t + mismatchQFT' n D t := by
    rw [measAvgL_eq_mix]
    refine tvDist_mixG_le hN _ _ (fun j => ?_)
    rw [tvDist_comm]
    exact tvDist_offState_ref' ht _ (abs_offRes_le _ _)
  rw [deltaMargin']
  linarith [tvDist_triangle (regLawG (D := D) (M := M) (reps := canonReps hB) t)
    (mixG (D := D) (M := M) (reps := canonReps hB) (fun _ => pRef t))
    (measAvgL M.B (psiTrunc t : (Fin n → ZMod D) → ℂ))]

end Single'

section FinalMargin'

variable {D : ℕ} [NeZero D] {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)}
  {hB : IsIntegral M.B} {a : Fin m → G} {x g : G} {K : ℕ}

/-- **Tightened `hD`-free QFT-law recovery, product form** (as `regev_qft_recover_margin`, with
`deltaMargin'` in place of `deltaMargin`). -/
theorem regev_qft_recover_margin'
    (O : MarginProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K D)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {t : ℝ} (ht : 0 < t) (hε' : gridEps (m + 2) D t < 1)
    (hp : (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)) ≤ 1)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red *
        (1 - (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t))) ^ K
        - K * deltaMargin' (m + 2) D t ε
      ≤ ∑ u ∈ qftEventM O, ∏ k, measAvgL M.B (psiTrunc t) (u k) := by
  have h1 := margin_model_ge O hsol hε hsm hε' (isSmooth_grid_model hP ht hs) hp hP hc
  rw [jointProb_regG_eq (M.canonIsReps hB) ht hP hc hs] at h1
  have h3 := qft_recover_transfer (regLawG (D := D) (M := M) (reps := canonReps hB) t)
    (measAvgL M.B (psiTrunc t))
    (regLawG_nonneg (M.canonIsReps hB) ht hP hc hs) (measAvgL_nonneg hB (psiTrunc_ne t))
    (regLawG_sum (M.canonIsReps hB) ht) (measAvgL_sum hB (psiTrunc_ne t)) K
    (qftEventM O) h1
  have h4 := tvDist_regLawG_measAvgL' (D := D) (hB := hB) ht hε hsm
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

/-- **Tightened `hD`-free QFT-law recovery, union-bound form.** -/
theorem regev_qft_recover_margin_union'
    (O : MarginProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K D)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {t : ℝ} (ht : 0 < t) (hε' : gridEps (m + 2) D t < 1)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red
        - K * ((1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)))
        - K * deltaMargin' (m + 2) D t ε
      ≤ ∑ u ∈ qftEventM O, ∏ k, measAvgL M.B (psiTrunc t) (u k) := by
  have h1 := margin_model_ge_union O hsol hε hsm hε' (isSmooth_grid_model hP ht hs) hP hc
  rw [jointProb_regG_eq (M.canonIsReps hB) ht hP hc hs] at h1
  have h3 := qft_recover_transfer (regLawG (D := D) (M := M) (reps := canonReps hB) t)
    (measAvgL M.B (psiTrunc t))
    (regLawG_nonneg (M.canonIsReps hB) ht hP hc hs) (measAvgL_nonneg hB (psiTrunc_ne t))
    (regLawG_sum (M.canonIsReps hB) ht) (measAvgL_sum hB (psiTrunc_ne t)) K
    (qftEventM O) h1
  have h4 := tvDist_regLawG_measAvgL' (D := D) (hB := hB) ht hε hsm
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

end FinalMargin'

end QWEEG
