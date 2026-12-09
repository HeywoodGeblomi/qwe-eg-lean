module

public import QWEEG.QFT

/-!
# QWEEG.QFTWrap — wrap-around bound and numeric `δ` for the QFT law

Piece 1: primal `ℓ²` truncation bound (`tvDist_sq_le_l2`, `norm_normalize_sub_le`,
`tvDist_intensity_le`, `tvDist_measPn_le`) and the explicit centered-truncated / periodized
Gaussian states (`psiTrunc`, `psiPer`).

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG.QFT

open Finset

/-! ## `ℓ²` norms and normalized intensities -/

section L2

variable {ι : Type*} [Fintype ι]

/-- The `ℓ²` norm `‖a‖₂ = √(∑ᵢ ‖aᵢ‖²)` of a finite complex vector. -/
noncomputable def l2 (a : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖a i‖ ^ 2)

/-- The normalized intensity `|aᵢ|²/‖a‖₂²` (the measurement law of amplitude `a`). -/
noncomputable def intensity (a : ι → ℂ) (i : ι) : ℝ := ‖a i‖ ^ 2 / ∑ j, ‖a j‖ ^ 2

theorem l2_nonneg (a : ι → ℂ) : 0 ≤ l2 a := Real.sqrt_nonneg _

theorem l2_sq (a : ι → ℂ) : l2 a ^ 2 = ∑ i, ‖a i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))

theorem l2_eq_norm (a : ι → ℂ) : l2 a = ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq, l2]

/-- **TV ≤ ℓ² for unit amplitudes** (Cauchy–Schwarz):
`½∑ᵢ ||aᵢ|² − |bᵢ|²| ≤ ½‖a−b‖₂(‖a‖₂+‖b‖₂) = ‖a − b‖₂` when `‖a‖₂ = ‖b‖₂ = 1`. -/
theorem tvDist_sq_le_l2 (a b : ι → ℂ) (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hb : ∑ i, ‖b i‖ ^ 2 = 1) :
    tvDist (fun i => ‖a i‖ ^ 2) (fun i => ‖b i‖ ^ 2) ≤ l2 (a - b) := by
  have h1 : ∀ i, |‖a i‖ ^ 2 - ‖b i‖ ^ 2| ≤ ‖(a - b) i‖ * (‖a i‖ + ‖b i‖) := by
    intro i
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖a i‖ + ‖b i‖), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  have h2 : ∑ i, ‖(a - b) i‖ * (‖a i‖ + ‖b i‖)
      ≤ l2 (a - b) * Real.sqrt (∑ i, (‖a i‖ + ‖b i‖) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h3 : ∑ i, (‖a i‖ + ‖b i‖) ^ 2 ≤ 4 := by
    calc ∑ i, (‖a i‖ + ‖b i‖) ^ 2 ≤ ∑ i, (2 * ‖a i‖ ^ 2 + 2 * ‖b i‖ ^ 2) :=
          Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)])
      _ = 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb]; norm_num
  have h4 : Real.sqrt (∑ i, (‖a i‖ + ‖b i‖) ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h3
  have hl2 := l2_nonneg (a - b)
  rw [tvDist]
  calc (∑ i, |‖a i‖ ^ 2 - ‖b i‖ ^ 2|) / 2
      ≤ (∑ i, ‖(a - b) i‖ * (‖a i‖ + ‖b i‖)) / 2 := by
        gcongr with i; exact h1 i
    _ ≤ (l2 (a - b) * 2) / 2 := by
        gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h4 hl2)
    _ = l2 (a - b) := by ring

end L2

/-- **Normalization bound** in any real normed space: `‖x/‖x‖ − y/‖y‖‖ ≤ 2‖x − y‖/‖y‖`. -/
theorem norm_normalize_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : F) (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x := by
    rw [smul_sub, sub_smul]; abel
  have h2 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ ≤ ‖x - y‖ / ‖y‖ := by
    by_cases hx : x = 0
    · simp only [hx, norm_zero, mul_zero]; positivity
    · have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hd : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
      have he : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ = |‖y‖ - ‖x‖| / ‖y‖ := by
        rw [show ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) by field_simp, abs_div,
          abs_of_pos (mul_pos hx' hy')]
        field_simp
      rw [he]; gcongr
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hy',
    inv_mul_eq_div]
  have h3 : 2 * ‖x - y‖ / ‖y‖ = ‖x - y‖ / ‖y‖ + ‖x - y‖ / ‖y‖ := by ring
  linarith

section Normalize

variable {ι : Type*} [Fintype ι]

/-- The unit-normalized amplitude `a/‖a‖₂`. -/
noncomputable def normalize (a : ι → ℂ) (i : ι) : ℂ := ((l2 a)⁻¹ : ℝ) • a i

theorem l2_pos_of_ne (a : ι → ℂ) (ha : ∃ i, a i ≠ 0) : 0 < l2 a := by
  obtain ⟨i, hi⟩ := ha
  refine Real.sqrt_pos.mpr ?_
  exact lt_of_lt_of_le (by positivity : 0 < ‖a i‖ ^ 2)
    (Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun _ _ => by positivity) (mem_univ i))

theorem toLp_normalize (a : ι → ℂ) :
    (WithLp.toLp 2 (normalize a) : EuclideanSpace ℂ ι) =
      ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖⁻¹ • (WithLp.toLp 2 a : EuclideanSpace ℂ ι) := by
  rw [← l2_eq_norm]; rfl

theorem norm_normalize_sq (a : ι → ℂ) (i : ι) :
    ‖normalize a i‖ ^ 2 = intensity a i := by
  rw [normalize, intensity, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, l2_sq]
  ring

theorem sum_norm_normalize_sq (a : ι → ℂ) (ha : ∃ i, a i ≠ 0) :
    ∑ i, ‖normalize a i‖ ^ 2 = 1 := by
  have hpos := l2_pos_of_ne a ha
  simp only [norm_normalize_sq, intensity, ← Finset.sum_div]
  rw [← l2_sq]; exact div_self (by positivity)

/-- **TV between normalized intensities is controlled by the unnormalized `ℓ²` error:**
`TV(|a|²/‖a‖², |b|²/‖b‖²) ≤ 2‖a − b‖₂/‖b‖₂`. -/
theorem tvDist_intensity_le (a b : ι → ℂ) (ha : ∃ i, a i ≠ 0) (hb : ∃ i, b i ≠ 0) :
    tvDist (intensity a) (intensity b) ≤ 2 * l2 (a - b) / l2 b := by
  have hT := tvDist_sq_le_l2 (normalize a) (normalize b)
    (sum_norm_normalize_sq a ha) (sum_norm_normalize_sq b hb)
  simp only [norm_normalize_sq] at hT
  refine hT.trans ?_
  have hb0 : (WithLp.toLp 2 b : EuclideanSpace ℂ ι) ≠ 0 := by
    rw [← norm_pos_iff, ← l2_eq_norm]; exact l2_pos_of_ne b hb
  rw [l2_eq_norm, l2_eq_norm (a - b), l2_eq_norm b, WithLp.toLp_sub, toLp_normalize,
    toLp_normalize, WithLp.toLp_sub]
  exact norm_normalize_sub_le _ _ hb0

end Normalize

/-! ## The register specialization: `dftN` is linear and `√(Dⁿ)`-scaled in `ℓ²` -/

section Register

variable {n D : ℕ} [NeZero D]

theorem measPn_eq_intensity (Ψ : (Fin n → ZMod D) → ℂ) : measPn Ψ = intensity (dftN Ψ) := rfl

theorem dftN_sub (Ψ Φ : (Fin n → ZMod D) → ℂ) : dftN (Ψ - Φ) = dftN Ψ - dftN Φ := by
  funext u
  simp only [dftN_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem l2_dftN (Ψ : (Fin n → ZMod D) → ℂ) :
    l2 (dftN Ψ) = Real.sqrt ((D : ℝ) ^ n) * l2 Ψ := by
  rw [l2, l2, parsevalN, Real.sqrt_mul (by positivity)]

/-- `qftN_unitary` in `ℓ²` form: the frequency-domain error equals the primal error. -/
theorem l2_qftN_sub (Ψ Φ : (Fin n → ZMod D) → ℂ) :
    l2 (qftN Ψ - qftN Φ) = l2 (Ψ - Φ) := by
  have h : qftN Ψ - qftN Φ = qftN (Ψ - Φ) := by
    funext u; simp only [qftN_apply, Pi.sub_apply, dftN_sub, mul_sub]
  rw [h, l2, l2, qftN_unitary]

theorem dftN_ne_of_ne (Ψ : (Fin n → ZMod D) → ℂ) (hΨ : ∃ v, Ψ v ≠ 0) : ∃ u, dftN Ψ u ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h0 := l2_dftN Ψ
  have hz : l2 (dftN Ψ) = 0 := by simp [l2, h]
  have hD : (0 : ℝ) < Real.sqrt ((D : ℝ) ^ n) :=
    Real.sqrt_pos.mpr (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)) n)
  have := l2_pos_of_ne Ψ hΨ
  rw [hz] at h0
  nlinarith

/-- **Primal `ℓ²` bound on the measurement law** (via Parseval / `qftN_unitary`):
`TV(measPn Ψ, measPn Φ) ≤ 2‖Ψ − Φ‖₂/‖Φ‖₂`, entirely in primal (register) space. -/
theorem tvDist_measPn_le (Ψ Φ : (Fin n → ZMod D) → ℂ) (hΨ : ∃ v, Ψ v ≠ 0) (hΦ : ∃ v, Φ v ≠ 0) :
    tvDist (measPn Ψ) (measPn Φ) ≤ 2 * l2 (Ψ - Φ) / l2 Φ := by
  rw [measPn_eq_intensity, measPn_eq_intensity]
  refine (tvDist_intensity_le _ _ (dftN_ne_of_ne Ψ hΨ) (dftN_ne_of_ne Φ hΦ)).trans_eq ?_
  have hD : (0 : ℝ) < Real.sqrt ((D : ℝ) ^ n) :=
    Real.sqrt_pos.mpr (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)) n)
  rw [← dftN_sub, l2_dftN, l2_dftN]
  field_simp

end Register

/-! ## Centered truncated and periodized Gaussian register states -/

section States

open Real

variable {n D : ℕ} [NeZero D]

/-- Per-coordinate summability of the `Dℤ`-shifted Gaussian `k ↦ ρ_t(r + D k)`. -/
theorem summable_gauss_shiftD {t : ℝ} (ht : 0 < t) (r : ℝ) :
    Summable (fun k : ℤ => gaussianWeight t (r + (D : ℝ) * k)) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  refine (summable_shift_1d (by positivity : 0 < t / D) (r / D)).congr (fun k => ?_)
  rw [gaussianWeight]
  congr 1
  field_simp
  ring

/-- **Centered truncated Gaussian state** `Ψ_trunc(v) = ∏ᵢ ρ_t(ṽᵢ)`, where
`ṽᵢ = (vᵢ).valMinAbs ∈ (−D/2, D/2]` is the centered representative. -/
noncomputable def psiTrunc (t : ℝ) (v : Fin n → ZMod D) : ℂ :=
  ∏ i, ((gaussianWeight t ((v i).valMinAbs : ℝ) : ℝ) : ℂ)

/-- **Periodized Gaussian state** `Ψ_per(v) = ∏ᵢ ∑_{z∈ℤ} ρ_t(ṽᵢ + D z)`
(equal to the sum over `D·ℤⁿ` shifts, `psiPer_eq_tsum`). -/
noncomputable def psiPer (t : ℝ) (v : Fin n → ZMod D) : ℂ :=
  ∏ i, ((∑' z : ℤ, gaussianWeight t (((v i).valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) : ℝ) : ℂ)

/-- `Ψ_per` **is the periodization over the register**:
`Ψ_per(v) = ∑_{z∈ℤⁿ} exp(−π‖ṽ + D z‖²/t²)`, the `n`-dimensional Gaussian `ρ_t` summed over the
`D·ℤⁿ` shifts of the centered representative `ṽ`. -/
theorem psiPer_eq_tsum {t : ℝ} (ht : 0 < t) (v : Fin n → ZMod D) :
    psiPer t v = ∑' z : Fin n → ℤ,
      ((Real.exp (-π * (∑ i, (((v i).valMinAbs : ℝ) + (D : ℝ) * z i) ^ 2) / t ^ 2) : ℝ) : ℂ) := by
  set f : Fin n → ℤ → ℂ := fun i k =>
    ((gaussianWeight t (((v i).valMinAbs : ℝ) + (D : ℝ) * (k : ℝ)) : ℝ) : ℂ)
  have hf : ∀ i, Summable (fun k => ‖f i k‖) := fun i =>
    (summable_gauss_shiftD (D := D) ht ((v i).valMinAbs : ℝ)).congr fun k => by
      simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussianWeight_pos _ _)]
  have h := (tsum_pi_prod f hf).2
  rw [psiPer]
  simp only [Complex.ofReal_tsum]
  rw [← h]
  congr 1; funext z
  simp only [f, gaussianWeight, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum, Finset.sum_div]

omit [NeZero D] in
theorem psiTrunc_ne (t : ℝ) : ∃ v : Fin n → ZMod D, psiTrunc t v ≠ 0 :=
  ⟨0, Finset.prod_ne_zero_iff.mpr (fun i _ => by
    exact_mod_cast (gaussianWeight_pos _ _).ne')⟩

theorem psiPer_ne {t : ℝ} (ht : 0 < t) : ∃ v : Fin n → ZMod D, psiPer t v ≠ 0 :=
  ⟨0, Finset.prod_ne_zero_iff.mpr (fun i _ => by
    exact_mod_cast (Summable.tsum_pos (summable_gauss_shiftD (D := D) ht (((0 : Fin n → ZMod D) i).valMinAbs : ℝ)) (fun _ => (gaussianWeight_pos _ _).le)
      0 (gaussianWeight_pos _ _)).ne')⟩

/-- **Piece 1 (primal `ℓ²` truncation bound).** The measurement laws of the centered truncated
and periodized Gaussian register states differ in TV by at most twice the relative primal
`ℓ²` tail: `TV(measPn Ψ_trunc, measPn Ψ_per) ≤ 2‖Ψ_trunc − Ψ_per‖₂/‖Ψ_per‖₂`. -/
theorem tvDist_measPn_trunc_per {t : ℝ} (ht : 0 < t) :
    tvDist (measPn (psiTrunc t : (Fin n → ZMod D) → ℂ)) (measPn (psiPer t))
      ≤ 2 * l2 ((psiTrunc t : (Fin n → ZMod D) → ℂ) - psiPer t)
        / l2 (psiPer t : (Fin n → ZMod D) → ℂ) :=
  tvDist_measPn_le _ _ (psiTrunc_ne t) (psiPer_ne ht)

end States

/-! ## Piece 2: exact Poisson rewrite of `dftN Ψ_per` -/

section Poisson

open Real Complex

variable {D : ℕ} [NeZero D]

theorem summable_gauss_int {t : ℝ} (ht : 0 < t) :
    Summable (fun x : ℤ => gaussianWeight t (x : ℝ)) := by
  simpa using summable_gauss_shiftD (D := 1) ht 0

theorem norm_stdAddChar (j : ZMod D) : ‖ZMod.stdAddChar j‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

/-- **Unfolding:** the register DFT of the periodized 1-D Gaussian is the full-lattice
character sum `∑_{x∈ℤ} ρ_t(x)·χ(−x·u)`. -/
theorem dft1_psiPer_unfold {t : ℝ} (ht : 0 < t) (u : ZMod D) :
    ∑ v : ZMod D, ZMod.stdAddChar (-(v * u)) *
        ((∑' z : ℤ, gaussianWeight t ((v.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) : ℝ) : ℂ)
      = ∑' x : ℤ, ((gaussianWeight t (x : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar (-((x : ZMod D) * u)) := by
  classical
  set h : ℤ → ℂ := fun x =>
    ((gaussianWeight t (x : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar (-((x : ZMod D) * u)) with hh
  set H : ZMod D → ℤ → ℂ := fun v x => if (x : ZMod D) = v then h x else 0 with hH
  have hsum : ∀ v, Summable (H v) := by
    intro v
    refine Summable.of_norm_bounded (summable_gauss_int ht) (fun x => ?_)
    simp only [H, h]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussianWeight_pos _ _),
        norm_stdAddChar, mul_one]
    · rw [norm_zero]; exact (gaussianWeight_pos _ _).le
  have hv : ∀ v : ZMod D,
      ∑' z : ℤ, ((gaussianWeight t ((v.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) : ℝ) : ℂ) *
        ZMod.stdAddChar (-(v * u)) = ∑' x, H v x := by
    intro v
    have hinj : Function.Injective (fun z : ℤ => v.valMinAbs + (D : ℤ) * z) := by
      intro a b hab
      have hD : (D : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne D
      exact mul_left_cancel₀ hD (by simpa using hab)
    have hsupp : Function.support (H v) ⊆ Set.range (fun z : ℤ => v.valMinAbs + (D : ℤ) * z) := by
      intro x hx
      simp only [Function.mem_support, H] at hx
      split_ifs at hx with hxv
      · have hc : ((v.valMinAbs : ℤ) : ZMod D) = (x : ZMod D) := by rw [ZMod.coe_valMinAbs, hxv]
        obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
        exact ⟨c, by simp only; linarith⟩
      · exact absurd rfl hx
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr (fun z => ?_)
    have hcast : (((v.valMinAbs + (D : ℤ) * z : ℤ)) : ZMod D) = v := by
      push_cast; simp
    simp only [H, h, hcast, ite_true]
    push_cast
    rfl
  calc ∑ v : ZMod D, ZMod.stdAddChar (-(v * u)) *
        ((∑' z : ℤ, gaussianWeight t ((v.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) : ℝ) : ℂ)
      = ∑ v : ZMod D, ∑' z : ℤ,
          ((gaussianWeight t ((v.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) : ℝ) : ℂ) *
            ZMod.stdAddChar (-(v * u)) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Complex.ofReal_tsum, ← tsum_mul_left]
        exact tsum_congr (fun z => mul_comm _ _)
    _ = ∑ v : ZMod D, ∑' x, H v x := Finset.sum_congr rfl (fun v _ => hv v)
    _ = ∑' x, ∑ v : ZMod D, H v x := (Summable.tsum_finsetSum (fun v _ => hsum v)).symm
    _ = ∑' x, h x := tsum_congr (fun x => by simp [H])

/-- **Exact 1-D Poisson rewrite** of the full-lattice character sum:
`∑_{x∈ℤ} ρ_t(x)·χ(−x·u) = t · ∑_{k∈ℤ} ρ_{1/t}(k − ũ/D)`, `ũ = u.valMinAbs`. -/
theorem tsum_gauss_char_poisson {t : ℝ} (ht : 0 < t) (u : ZMod D) :
    ∑' x : ℤ, ((gaussianWeight t (x : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar (-((x : ZMod D) * u))
      = (t : ℂ) * ((∑' k : ℤ, gaussianWeight (1 / t) ((k : ℝ) - (u.valMinAbs : ℝ) / D) : ℝ) : ℂ) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hP := poisson_shift_1d (s := 1 / t) (by positivity) (-(u.valMinAbs : ℝ) / D)
  have hL : ∀ x : ℤ, ((gaussianWeight t (x : ℝ) : ℝ) : ℂ) *
      ZMod.stdAddChar (-((x : ZMod D) * u)) =
      Complex.exp (2 * π * I * ((-(u.valMinAbs : ℝ) / D : ℝ) : ℂ) * x) *
        (Real.exp (-π * (1 / t) ^ 2 * (x : ℝ) ^ 2) : ℂ) := by
    intro x
    have hc : -((x : ZMod D) * u) = ((-(x * u.valMinAbs) : ℤ) : ZMod D) := by
      simp [ZMod.coe_valMinAbs]
    rw [hc, ZMod.stdAddChar_coe, mul_comm, gaussianWeight]
    congr 1
    · congr 1; push_cast; field_simp
    · congr 2; field_simp
  have hR : ∀ k : ℤ, (Real.exp (-π * ((k : ℝ) + (-(u.valMinAbs : ℝ) / D)) ^ 2 / (1 / t) ^ 2) : ℂ)
      = ((gaussianWeight (1 / t) ((k : ℝ) - (u.valMinAbs : ℝ) / D) : ℝ) : ℂ) := by
    intro k; rw [gaussianWeight]; congr 3; ring
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  calc ∑' x : ℤ, ((gaussianWeight t (x : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar (-((x : ZMod D) * u))
      = ∑' w : ℤ, Complex.exp (2 * π * I * ((-(u.valMinAbs : ℝ) / D : ℝ) : ℂ) * w) *
          (Real.exp (-π * (1 / t) ^ 2 * (w : ℝ) ^ 2) : ℂ) := tsum_congr hL
    _ = (t : ℂ) * (((1 / t : ℝ) : ℂ) * ∑' w : ℤ,
          Complex.exp (2 * π * I * ((-(u.valMinAbs : ℝ) / D : ℝ) : ℂ) * w) *
            (Real.exp (-π * (1 / t) ^ 2 * (w : ℝ) ^ 2) : ℂ)) := by
        rw [← mul_assoc, show (t : ℂ) * ((1 / t : ℝ) : ℂ) = 1 by push_cast; field_simp, one_mul]
    _ = (t : ℂ) * ∑' k : ℤ,
          (Real.exp (-π * ((k : ℝ) + (-(u.valMinAbs : ℝ) / D)) ^ 2 / (1 / t) ^ 2) : ℂ) := by
        rw [← hP]
    _ = _ := by rw [Complex.ofReal_tsum]; exact congrArg _ (tsum_congr hR)

/-- 1-D register DFT of the periodized Gaussian, exact: `t · ∑_{k∈ℤ} ρ_{1/t}(k − ũ/D)`. -/
theorem dft1_psiPer_poisson {t : ℝ} (ht : 0 < t) (u : ZMod D) :
    ∑ v : ZMod D, ZMod.stdAddChar (-(v * u)) *
        ((∑' z : ℤ, gaussianWeight t ((v.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) : ℝ) : ℂ)
      = (t : ℂ) * ((∑' k : ℤ, gaussianWeight (1 / t) ((k : ℝ) - (u.valMinAbs : ℝ) / D) : ℝ) : ℂ) :=
  (dft1_psiPer_unfold ht u).trans (tsum_gauss_char_poisson ht u)

/-- The register DFT of a product state is the product of the 1-D DFTs. -/
theorem dftN_prod {n : ℕ} (f : ZMod D → ℂ) (u : Fin n → ZMod D) :
    dftN (fun v : Fin n → ZMod D => ∏ i, f (v i)) u =
      ∏ i, ∑ v : ZMod D, ZMod.stdAddChar (-(v * u i)) * f v := by
  rw [dftN_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.prod_mul_distrib]

/-- **Piece 2 (exact Poisson rewrite, product form).**
`dftN Ψ_per (u) = tⁿ · ∏ᵢ ∑_{k∈ℤ} ρ_{1/t}(k − ũᵢ/D)`. -/
theorem dftN_psiPer_poisson {n : ℕ} {t : ℝ} (ht : 0 < t) (u : Fin n → ZMod D) :
    dftN (psiPer t) u = (t : ℂ) ^ n *
      ∏ i, ((∑' k : ℤ, gaussianWeight (1 / t) ((k : ℝ) - ((u i).valMinAbs : ℝ) / D) : ℝ) : ℂ) := by
  have hF : (psiPer t : (Fin n → ZMod D) → ℂ) = fun v => ∏ i,
      (fun w : ZMod D => ((∑' z : ℤ, gaussianWeight t ((w.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) : ℝ) : ℂ))
        (v i) := rfl
  rw [hF]
  have h2 := dftN_prod (D := D) (n := n)
    (fun w : ZMod D => ((∑' z : ℤ, gaussianWeight t ((w.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) : ℝ) : ℂ)) u
  rw [h2]
  simp only [dft1_psiPer_poisson ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **Piece 2 (exact Poisson rewrite, lattice-sum form).** The register DFT of `Ψ_per` is exactly
the dual Gaussian `ρ_{1/t}` summed over `L* = ℤⁿ`, evaluated at the grid point `ũ/D`:
`dftN Ψ_per (u) = tⁿ · ∑_{w∈ℤⁿ} exp(−π t² ‖w − ũ/D‖²)`. -/
theorem dftN_psiPer_lattice {n : ℕ} {t : ℝ} (ht : 0 < t) (u : Fin n → ZMod D) :
    dftN (psiPer t) u = (t : ℂ) ^ n *
      ((∑' w : Fin n → ℤ,
        Real.exp (-π * t ^ 2 * ∑ i, ((w i : ℝ) - ((u i).valMinAbs : ℝ) / D) ^ 2) : ℝ) : ℂ) := by
  rw [dftN_psiPer_poisson ht]
  congr 1
  set f : Fin n → ℤ → ℂ := fun i k =>
    ((gaussianWeight (1 / t) ((k : ℝ) - ((u i).valMinAbs : ℝ) / D) : ℝ) : ℂ)
  have hf : ∀ i, Summable (fun k => ‖f i k‖) := fun i =>
    (summable_shift_1d (by positivity : 0 < 1 / t) (-(((u i).valMinAbs : ℝ) / D))).congr
      fun k => by
        simp only [f, Complex.norm_real, Real.norm_eq_abs, gaussianWeight, Real.abs_exp]
        congr 1
  calc ∏ i, ((∑' k : ℤ, gaussianWeight (1 / t) ((k : ℝ) - ((u i).valMinAbs : ℝ) / D) : ℝ) : ℂ)
      = ∏ i, ∑' k, f i k :=
        Finset.prod_congr rfl (fun i _ => Complex.ofReal_tsum _)
    _ = ∑' w : Fin n → ℤ, ∏ i, f i (w i) := (tsum_pi_prod f hf).2.symm
    _ = _ := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr (fun w => ?_)
      simp only [f, gaussianWeight, ← Complex.ofReal_prod, ← Real.exp_sum]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      field_simp

end Poisson

end QWEEG.QFT
