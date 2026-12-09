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

/-! ## Piece 3: cross terms, the mixture (register-image) law, and an explicit `δ` -/

section Delta

open Real

/-- `ℓ¹` normalization bound: for nonnegative `f, g` with positive totals,
`TV(f/∑f, g/∑g) ≤ ∑|f − g| / ∑g`. -/
theorem tvDist_normalize_le {α : Type*} [Fintype α] (f g : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hF : 0 < ∑ a, f a) (hG : 0 < ∑ a, g a) :
    tvDist (fun a => f a / ∑ b, f b) (fun a => g a / ∑ b, g b) ≤
      (∑ a, |f a - g a|) / ∑ a, g a := by
  set F := ∑ a, f a with hFdef
  set G := ∑ a, g a with hGdef
  have key : ∀ a, |f a / F - g a / G| ≤ |f a - g a| / G + f a * |1 / F - 1 / G| := by
    intro a
    have e : f a / F - g a / G = (f a - g a) / G + f a * (1 / F - 1 / G) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hG, abs_mul, abs_of_nonneg (hf a)]
  have h2 : ∑ a, f a * |1 / F - 1 / G| = |G - F| / G := by
    rw [← Finset.sum_mul, ← hFdef, show 1 / F - 1 / G = (G - F) / (F * G) by field_simp,
      abs_div, abs_of_pos (mul_pos hF hG)]
    field_simp
  have h3 : |G - F| ≤ ∑ a, |f a - g a| := by
    rw [hGdef, hFdef, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun a _ => abs_sub_comm _ _)
  rw [tvDist]
  calc (∑ a, |f a / F - g a / G|) / 2
      ≤ (∑ a, (|f a - g a| / G + f a * |1 / F - 1 / G|)) / 2 := by
        gcongr with a; exact key a
    _ = ((∑ a, |f a - g a|) / G + |G - F| / G) / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, h2]
    _ ≤ ((∑ a, |f a - g a|) / G + (∑ a, |f a - g a|) / G) / 2 := by gcongr
    _ = (∑ a, |f a - g a|) / G := by ring

/-- TV triangle inequality. -/
theorem tvDist_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  rw [tvDist, tvDist, tvDist, ← add_div, ← Finset.sum_add_distrib]
  gcongr with a
  calc |p a - r a| = |(p a - q a) + (q a - r a)| := by ring_nf
    _ ≤ |p a - q a| + |q a - r a| := abs_add_le _ _

/-- The off-origin Gaussian mass `ρ_a(ℤ ∖ {0}) = ∑_{z≠0} ρ_a(z)`. -/
noncomputable def wrapTail (a : ℝ) : ℝ :=
  ∑' z : ℤ, if z = 0 then 0 else gaussianWeight a (z : ℝ)

theorem summable_wrapTail {a : ℝ} (ha : 0 < a) :
    Summable (fun z : ℤ => if z = 0 then 0 else gaussianWeight a (z : ℝ)) :=
  Summable.of_nonneg_of_le
    (fun z => by split_ifs; exacts [le_rfl, (gaussianWeight_pos _ _).le])
    (fun z => by split_ifs; exacts [(gaussianWeight_pos _ _).le, le_rfl])
    (summable_gauss_int ha)

theorem wrapTail_nonneg (a : ℝ) : 0 ≤ wrapTail a :=
  tsum_nonneg (fun z => by split_ifs; exacts [le_rfl, (gaussianWeight_pos _ _).le])

theorem gaussianWeight_le_one (W x : ℝ) : gaussianWeight W x ≤ 1 := by
  unfold gaussianWeight
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg x]) (sq_nonneg W)

theorem gaussianWeight_le_of_sq_le {W a b : ℝ} (h : a ^ 2 ≤ b ^ 2) :
    gaussianWeight W b ≤ gaussianWeight W a := by
  unfold gaussianWeight
  exact Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (sq_nonneg W))

/-- Poisson lower bound on the full Gaussian mass: `W ≤ ρ_W(ℤ)`. -/
theorem le_tsum_gauss {W : ℝ} (hW : 0 < W) : W ≤ ∑' x : ℤ, gaussianWeight W (x : ℝ) := by
  have hP := poisson_shift_1d hW 0
  simp only [add_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul] at hP
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at hP
  have hP' := Complex.ofReal_injective hP
  have hs : Summable (fun w : ℤ => Real.exp (-π * W ^ 2 * (w : ℝ) ^ 2)) := by
    have h := summable_gauss_int (by positivity : 0 < 1 / W)
    refine h.congr (fun w => ?_)
    rw [gaussianWeight_inv W _ hW.ne']
  have hS : 1 ≤ ∑' w : ℤ, Real.exp (-π * W ^ 2 * (w : ℝ) ^ 2) := by
    have := hs.le_tsum 0 (fun j _ => (Real.exp_pos _).le)
    simpa using this
  have e : ∑' x : ℤ, gaussianWeight W (x : ℝ) = W * ∑' w : ℤ, Real.exp (-π * W ^ 2 * (w : ℝ) ^ 2) := by
    rw [← hP']; rfl
  rw [e]; nlinarith

/-- `∑' a² ≤ (∑' a)²` for nonnegative summable `a`. -/
theorem tsum_sq_le_sq_tsum {a : ℤ → ℝ} (ha : ∀ z, 0 ≤ a z) (hs : Summable a) :
    Summable (fun z => a z ^ 2) ∧ ∑' z, a z ^ 2 ≤ (∑' z, a z) ^ 2 := by
  set S := ∑' z, a z
  have hle : ∀ z, a z ^ 2 ≤ a z * S := fun z => by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hs.le_tsum z (fun j _ => ha j)) (ha z)
  have hs2 : Summable (fun z => a z ^ 2) :=
    Summable.of_nonneg_of_le (fun z => sq_nonneg _) hle (hs.mul_right S)
  refine ⟨hs2, ?_⟩
  calc ∑' z, a z ^ 2 ≤ ∑' z, a z * S := hs2.tsum_le_tsum hle (hs.mul_right S)
    _ = S ^ 2 := by rw [tsum_mul_right, sq]

variable {D : ℕ} [NeZero D]

theorem abs_valMinAbs_le (r : ZMod D) : |(r.valMinAbs : ℝ)| ≤ (D : ℝ) / 2 := by
  have h := ZMod.natAbs_valMinAbs_le r
  have h1 : (r.valMinAbs.natAbs : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := by exact_mod_cast h
  have h2 : ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) / 2 := Nat.cast_div_le
  rw [Nat.cast_natAbs, Int.cast_abs] at h1
  linarith

/-- Wrap-around tail, pointwise: for `z ≠ 0`, `ρ_W(r̃ + D z) ≤ ρ_{2W/D}(z)` (since `|r̃| ≤ D/2`). -/
theorem gauss_shift_tail_le {W : ℝ} (hW : 0 < W) (r : ZMod D) {z : ℤ} (hz : z ≠ 0) :
    gaussianWeight W ((r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) ≤ gaussianWeight (2 * W / D) (z : ℝ) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h1 := abs_valMinAbs_le r
  have h2 : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
  have hab : (D : ℝ) * |(z : ℝ)| / 2 ≤ |(r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)| := by
    have := abs_sub_abs_le_abs_sub ((D : ℝ) * z) (-(r.valMinAbs : ℝ))
    rw [abs_mul, abs_of_pos hD, abs_neg, sub_neg_eq_add, add_comm] at this
    nlinarith
  have key : ((D : ℝ) * z / 2) ^ 2 ≤ ((r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) ^ 2 := by
    rw [← sq_abs ((D : ℝ) * z / 2), ← sq_abs ((r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ))]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos hD, abs_two]; exact hab
  calc gaussianWeight W ((r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ))
      ≤ gaussianWeight W ((D : ℝ) * z / 2) := gaussianWeight_le_of_sq_le key
    _ = gaussianWeight (2 * W / D) (z : ℝ) := by
        unfold gaussianWeight; congr 1; field_simp

/-- The 1-D periodized Gaussian on the register, `P_W(r) = ∑_{z∈ℤ} ρ_W(r̃ + D z)`. -/
noncomputable def perG (W : ℝ) (r : ZMod D) : ℝ :=
  ∑' z : ℤ, gaussianWeight W ((r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ))

theorem perG_pos {W : ℝ} (hW : 0 < W) (r : ZMod D) : 0 < perG W r :=
  Summable.tsum_pos (summable_gauss_shiftD (D := D) hW _) (fun _ => (gaussianWeight_pos _ _).le)
    0 (gaussianWeight_pos _ _)

/-- `P_W(r) − ρ_W(r̃) ∈ [0, ρ_{2W/D}(ℤ∖0)]`. -/
theorem perG_tail {W : ℝ} (hW : 0 < W) (r : ZMod D) :
    0 ≤ perG W r - gaussianWeight W (r.valMinAbs : ℝ) ∧
      perG W r - gaussianWeight W (r.valMinAbs : ℝ) ≤ wrapTail (2 * W / D) := by
  classical
  have hs := summable_gauss_shiftD (D := D) hW (r.valMinAbs : ℝ)
  have hsplit := hs.tsum_eq_add_tsum_ite 0
  simp only [Int.cast_zero, mul_zero, add_zero] at hsplit
  have hrest : perG W r - gaussianWeight W (r.valMinAbs : ℝ) = ∑' z : ℤ,
      if z = 0 then 0 else gaussianWeight W ((r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) := by
    rw [perG, hsplit]; ring
  have hsi : Summable (fun z : ℤ =>
      if z = 0 then 0 else gaussianWeight W ((r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ))) :=
    Summable.of_nonneg_of_le
      (fun z => by split_ifs; exacts [le_rfl, (gaussianWeight_pos _ _).le])
      (fun z => by split_ifs; exacts [(gaussianWeight_pos _ _).le, le_rfl]) hs
  rw [hrest]
  refine ⟨tsum_nonneg (fun z => by split_ifs; exacts [le_rfl, (gaussianWeight_pos _ _).le]), ?_⟩
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  refine hsi.tsum_le_tsum (fun z => ?_) (summable_wrapTail (by positivity))
  split_ifs with hz
  · exact le_rfl
  · exact gauss_shift_tail_le hW r hz

/-- Unfolding at `u = 0`: `∑_{r∈ℤ/D} P_W(r) = ρ_W(ℤ)`. -/
theorem sum_perG {W : ℝ} (hW : 0 < W) :
    ∑ r : ZMod D, perG W r = ∑' x : ℤ, gaussianWeight W (x : ℝ) := by
  have h := dft1_psiPer_unfold (D := D) hW 0
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul, mul_one] at h
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_sum] at h
  unfold perG
  exact_mod_cast h

end Delta

section Delta2

open Real

variable {D : ℕ} [NeZero D]

/-- The 1-D periodized QFT law `q₁(r) = P_W(r)²/∑ₛ P_W(s)²`. -/
noncomputable def qftLaw1 (W : ℝ) (r : ZMod D) : ℝ := perG W r ^ 2 / ∑ s : ZMod D, perG W s ^ 2

/-- The 1-D mixture law `p₁(r) = P_W(r)/∑ₛ P_W(s)` (the register image of a grid Gaussian). -/
noncomputable def mixLaw1 (W : ℝ) (r : ZMod D) : ℝ := perG W r / ∑ s : ZMod D, perG W s

theorem qftLaw1_nonneg (W : ℝ) (r : ZMod D) : 0 ≤ qftLaw1 W r :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem mixLaw1_nonneg {W : ℝ} (hW : 0 < W) (r : ZMod D) : 0 ≤ mixLaw1 W r :=
  div_nonneg (perG_pos hW r).le (Finset.sum_nonneg (fun s _ => (perG_pos hW s).le))

theorem qftLaw1_sum {W : ℝ} (hW : 0 < W) : ∑ r : ZMod D, qftLaw1 W r = 1 := by
  unfold qftLaw1
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun r _ => pow_pos (perG_pos hW r) 2) Finset.univ_nonempty).ne'

theorem mixLaw1_sum {W : ℝ} (hW : 0 < W) : ∑ r : ZMod D, mixLaw1 W r = 1 := by
  unfold mixLaw1
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun r _ => perG_pos hW r) Finset.univ_nonempty).ne'

omit [NeZero D] in
theorem perG_sq_width {W : ℝ} (hW : 0 < W) (r : ZMod D) :
    perG (W / √2) r = ∑' z : ℤ, gaussianWeight W ((r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) ^ 2 := by
  unfold perG
  exact tsum_congr (fun z => (gaussianWeight_sq _ _ hW.ne').symm)

/-- **Cross terms, 1-D.** The squared periodized amplitude `P_W²` and the mixture `P_{W/√2}`
(`= ∑_z ρ_W(r̃+Dz)²`, no cross terms) give laws within
`TV ≤ D·ε(2+ε)/(W/√2)`, `ε = ρ_{2W/D}(ℤ∖0)`. -/
theorem tvDist_cross_1d {W : ℝ} (hW : 0 < W) :
    tvDist (qftLaw1 (D := D) W) (mixLaw1 (W / √2)) ≤
      D * (wrapTail (2 * W / D) * (2 + wrapTail (2 * W / D))) / (W / √2) := by
  have hW2 : 0 < W / √2 := by positivity
  set ε := wrapTail (2 * W / D) with hεdef
  have hε := wrapTail_nonneg (2 * W / D)
  have hpt : ∀ r : ZMod D, perG (W / √2) r ≤ perG W r ^ 2 ∧
      perG W r ^ 2 - perG (W / √2) r ≤ ε * (2 + ε) := by
    intro r
    set a : ℤ → ℝ := fun z => gaussianWeight W ((r.valMinAbs : ℝ) + (D : ℝ) * (z : ℝ)) with ha_def
    have ha : ∀ z, 0 ≤ a z := fun z => (gaussianWeight_pos _ _).le
    have hs : Summable a := summable_gauss_shiftD (D := D) hW (r.valMinAbs : ℝ)
    obtain ⟨hs2, hle⟩ := tsum_sq_le_sq_tsum ha hs
    have hP : perG W r = ∑' z, a z := rfl
    rw [perG_sq_width hW, hP]
    refine ⟨hle, ?_⟩
    have hg0 : a 0 ^ 2 ≤ ∑' z, a z ^ 2 := hs2.le_tsum 0 (fun j _ => sq_nonneg _)
    have ha0 : a 0 = gaussianWeight W (r.valMinAbs : ℝ) := by simp [a]
    obtain ⟨hT0, hT1⟩ := perG_tail hW r
    rw [hP] at hT0 hT1
    have hg1 := gaussianWeight_le_one W (r.valMinAbs : ℝ)
    have hg0' := (gaussianWeight_pos W (r.valMinAbs : ℝ)).le
    rw [ha0] at hg0
    set g := gaussianWeight W (r.valMinAbs : ℝ)
    set P := ∑' z, a z
    have h1 : P ^ 2 - g ^ 2 = (P - g) * (P + g) := by ring
    have h2 : (P - g) * (P + g) ≤ ε * (2 + ε) :=
      mul_le_mul hT1 (by linarith) (by linarith) hε
    linarith
  have hF : 0 < ∑ r : ZMod D, perG W r ^ 2 :=
    Finset.sum_pos (fun r _ => pow_pos (perG_pos hW r) 2) Finset.univ_nonempty
  have hG : 0 < ∑ r : ZMod D, perG (W / √2) r :=
    Finset.sum_pos (fun r _ => perG_pos hW2 r) Finset.univ_nonempty
  have h := tvDist_normalize_le (fun r : ZMod D => perG W r ^ 2) (fun r => perG (W / √2) r)
    (fun r => sq_nonneg _) hF hG
  refine h.trans ?_
  have hnum : ∑ r : ZMod D, |perG W r ^ 2 - perG (W / √2) r| ≤ D * (ε * (2 + ε)) := by
    calc ∑ r : ZMod D, |perG W r ^ 2 - perG (W / √2) r| ≤ ∑ _r : ZMod D, ε * (2 + ε) :=
          Finset.sum_le_sum (fun r _ => by
            rw [abs_of_nonneg (sub_nonneg.mpr (hpt r).1)]; exact (hpt r).2)
      _ = D * (ε * (2 + ε)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hden : W / √2 ≤ ∑ r : ZMod D, perG (W / √2) r := by
    rw [sum_perG hW2]; exact le_tsum_gauss hW2
  exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hε (by linarith))) hnum hW2 hden

/-- The dual-side 1-D sum is the periodized Gaussian of width `D/t`. -/
theorem perG_eq_dual {t : ℝ} (ht : 0 < t) (r : ZMod D) :
    ∑' k : ℤ, gaussianWeight (1 / t) ((k : ℝ) - (r.valMinAbs : ℝ) / D) = perG (D / t) r := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  rw [perG, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr (fun k => ?_)
  simp only [Equiv.neg_apply, Int.cast_neg]
  unfold gaussianWeight
  congr 1
  field_simp
  ring

theorem sum_prod_pow {n : ℕ} (f : ZMod D → ℝ) :
    ∑ v : Fin n → ZMod D, ∏ i, f (v i) = (∑ r, f r) ^ n := by
  have key := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod D))) (fun _ r => f r)
  rw [Fintype.piFinset_univ] at key
  rw [← key, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The periodized QFT law is a product of 1-D laws:** `measPn Ψ_per (u) = ∏ᵢ q₁(uᵢ)` with
`q₁ = qftLaw1 (D/t)`. -/
theorem measPn_psiPer_prod {n : ℕ} {t : ℝ} (ht : 0 < t) (u : Fin n → ZMod D) :
    measPn (psiPer t) u = ∏ i, qftLaw1 (D / t) (u i) := by
  have hnorm : ∀ u : Fin n → ZMod D,
      ‖dftN (psiPer t) u‖ ^ 2 = (t ^ 2) ^ n * ∏ i, perG (D / t) (u i) ^ 2 := by
    intro u
    rw [dftN_psiPer_poisson ht]
    simp only [perG_eq_dual ht]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow, Finset.prod_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  have hsum := sum_prod_pow (n := n) (fun r : ZMod D => perG (D / t) r ^ 2)
  rw [measPn]
  simp only [hnorm]
  rw [← Finset.mul_sum, hsum]
  unfold qftLaw1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htn : (t ^ 2) ^ n ≠ 0 := by positivity
  field_simp

/-- **Reference (register-image / mixture) law** `pRef t u = ∏ᵢ p₁(uᵢ)`,
`p₁ = mixLaw1 (D/(√2 t))`: the grid Gaussian of width `dualWidthRho t = 1/(√2 t)` on `(1/D)ℤⁿ`,
reduced mod `ℤⁿ` and read on the register (see `regImage_eq_fiber`). -/
noncomputable def pRef {n : ℕ} (t : ℝ) (u : Fin n → ZMod D) : ℝ :=
  ∏ i, mixLaw1 (D / t / √2) (u i)

theorem pRef_nonneg {n : ℕ} {t : ℝ} (ht : 0 < t) (u : Fin n → ZMod D) : 0 ≤ pRef t u := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  exact Finset.prod_nonneg (fun i _ => mixLaw1_nonneg (by positivity) _)

theorem pRef_sum {n : ℕ} {t : ℝ} (ht : 0 < t) : ∑ u : Fin n → ZMod D, pRef t u = 1 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  exact sum_prod_eq_one _ (mixLaw1_sum (by positivity)) n

/-- **Cross-term bound, `n`-D:** `TV(measPn Ψ_per, pRef) ≤ n·√2·t·ε(2+ε)`,
`ε = ρ_{2/t}(ℤ∖0) = ∑_{z≠0} exp(−π t² z²/4)`. -/
theorem tvDist_per_ref {n : ℕ} {t : ℝ} (ht : 0 < t) :
    tvDist (measPn (psiPer t : (Fin n → ZMod D) → ℂ)) (pRef t) ≤
      n * (√2 * t * (wrapTail (2 / t) * (2 + wrapTail (2 / t)))) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hW : 0 < (D : ℝ) / t := by positivity
  have e : measPn (psiPer t : (Fin n → ZMod D) → ℂ) = fun u => ∏ i, qftLaw1 (D / t) (u i) :=
    funext (measPn_psiPer_prod ht)
  rw [e]
  refine (tvDist_prod_le _ _ (qftLaw1_nonneg _) (mixLaw1_nonneg (by positivity))
    (qftLaw1_sum hW) (mixLaw1_sum (by positivity)) n).trans ?_
  gcongr
  refine (tvDist_cross_1d (D := D) hW).trans (le_of_eq ?_)
  rw [show 2 * ((D : ℝ) / t) / D = 2 / t by field_simp]
  field_simp

end Delta2

section Trunc

open Real

variable {D : ℕ} [NeZero D]

omit [NeZero D] in
theorem psiTrunc_eq {n : ℕ} (t : ℝ) (v : Fin n → ZMod D) :
    psiTrunc t v = ((∏ i, gaussianWeight t ((v i).valMinAbs : ℝ) : ℝ) : ℂ) := by
  rw [psiTrunc, Complex.ofReal_prod]

omit [NeZero D] in
theorem psiPer_eq {n : ℕ} (t : ℝ) (v : Fin n → ZMod D) :
    psiPer t v = ((∏ i, perG t (v i) : ℝ) : ℂ) := by
  rw [psiPer, Complex.ofReal_prod]; rfl

/-- Bernoulli-type bound `1 − xⁿ ≤ n(1 − x)` on `[0,1]`. -/
theorem one_sub_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : 1 - x ^ n ≤ n * (1 - x) := by
  have hg := geom_sum_mul x n
  have hs : ∑ i ∈ Finset.range n, x ^ i ≤ n := by
    calc ∑ i ∈ Finset.range n, x ^ i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => pow_le_one₀ h0 h1)
      _ = n := by simp
  have e : (∑ i ∈ Finset.range n, x ^ i) * (1 - x) = -((∑ i ∈ Finset.range n, x ^ i) * (x - 1)) := by
    ring
  have e2 : 1 - x ^ n = (∑ i ∈ Finset.range n, x ^ i) * (1 - x) := by rw [e, hg]; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right hs (by linarith)

/-- **Explicit truncation tail.** `(‖Ψ_trunc − Ψ_per‖₂/‖Ψ_per‖₂)² ≤ 2n·τ·S`,
`τ = ρ_{2t/D}(ℤ∖0) = ∑_{z≠0} exp(−π D² z²/(4t²))`, `S = ρ_t(ℤ)`. -/
theorem trunc_ratio_sq {n : ℕ} {t : ℝ} (ht : 0 < t) :
    (l2 ((psiTrunc t : (Fin n → ZMod D) → ℂ) - psiPer t) /
        l2 (psiPer t : (Fin n → ZMod D) → ℂ)) ^ 2
      ≤ 2 * n * wrapTail (2 * t / D) * ∑' x : ℤ, gaussianWeight t (x : ℝ) := by
  have hTP : ∀ r : ZMod D, gaussianWeight t (r.valMinAbs : ℝ) ≤ perG t r := fun r => by
    have := (perG_tail ht r).1; linarith
  have hT0 : ∀ r : ZMod D, 0 ≤ gaussianWeight t (r.valMinAbs : ℝ) :=
    fun r => (gaussianWeight_pos _ _).le
  set X := ∑ r : ZMod D, perG t r ^ 2 with hXdef
  set Y := ∑ r : ZMod D, gaussianWeight t (r.valMinAbs : ℝ) ^ 2 with hYdef
  have hnum : l2 ((psiTrunc t : (Fin n → ZMod D) → ℂ) - psiPer t) ^ 2 ≤ X ^ n - Y ^ n := by
    rw [l2_sq]
    calc ∑ v : Fin n → ZMod D, ‖(psiTrunc t - psiPer t : (Fin n → ZMod D) → ℂ) v‖ ^ 2
        = ∑ v : Fin n → ZMod D,
            (∏ i, perG t (v i) - ∏ i, gaussianWeight t ((v i).valMinAbs : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [Pi.sub_apply, psiTrunc_eq, psiPer_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
          ring
      _ ≤ ∑ v : Fin n → ZMod D,
            (∏ i, perG t (v i) ^ 2 - ∏ i, gaussianWeight t ((v i).valMinAbs : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          have h0 : 0 ≤ ∏ i, gaussianWeight t ((v i).valMinAbs : ℝ) :=
            Finset.prod_nonneg (fun i _ => hT0 _)
          have h1 : ∏ i, gaussianWeight t ((v i).valMinAbs : ℝ) ≤ ∏ i, perG t (v i) :=
            Finset.prod_le_prod₀ (fun i _ => hT0 _) (fun i _ => hTP _)
          rw [Finset.prod_pow, Finset.prod_pow]
          nlinarith
      _ = X ^ n - Y ^ n := by
          rw [Finset.sum_sub_distrib]
          have h1 := sum_prod_pow (n := n) (fun r : ZMod D => perG t r ^ 2)
          have h2 := sum_prod_pow (n := n)
            (fun r : ZMod D => gaussianWeight t (r.valMinAbs : ℝ) ^ 2)
          rw [h1, h2]
  have hden : l2 (psiPer t : (Fin n → ZMod D) → ℂ) ^ 2 = X ^ n := by
    rw [l2_sq]
    have h1 := sum_prod_pow (n := n) (fun r : ZMod D => perG t r ^ 2)
    rw [← h1]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [psiPer_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]
  have hY : 1 ≤ Y := by
    have h := Finset.single_le_sum (f := fun r : ZMod D => gaussianWeight t (r.valMinAbs : ℝ) ^ 2)
      (fun r _ => sq_nonneg _) (Finset.mem_univ 0)
    have h0 : gaussianWeight t (((0 : ZMod D).valMinAbs : ℤ) : ℝ) ^ 2 = 1 := by
      simp [gaussianWeight]
    rw [h0] at h
    exact h
  have hYX : Y ≤ X := Finset.sum_le_sum (fun r _ => pow_le_pow_left₀ (hT0 r) (hTP r) 2)
  have hX : 0 < X := by linarith
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hτ := wrapTail_nonneg (2 * t / D)
  have hXY : X - Y ≤ 2 * wrapTail (2 * t / D) * ∑' x : ℤ, gaussianWeight t (x : ℝ) := by
    rw [← sum_perG (D := D) ht]
    have hpt : ∀ r : ZMod D, perG t r ^ 2 - gaussianWeight t (r.valMinAbs : ℝ) ^ 2
        ≤ 2 * wrapTail (2 * t / D) * perG t r := by
      intro r
      obtain ⟨h0, h1⟩ := perG_tail ht r
      have hP0 : 0 ≤ perG t r := (perG_pos ht r).le
      nlinarith [hTP r, hT0 r]
    calc X - Y = ∑ r : ZMod D, (perG t r ^ 2 - gaussianWeight t (r.valMinAbs : ℝ) ^ 2) := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ r : ZMod D, 2 * wrapTail (2 * t / D) * perG t r :=
          Finset.sum_le_sum (fun r _ => hpt r)
      _ = 2 * wrapTail (2 * t / D) * ∑ r : ZMod D, perG t r := by rw [← Finset.mul_sum]
  have hS : 0 ≤ ∑' x : ℤ, gaussianWeight t (x : ℝ) :=
    tsum_nonneg (fun _ => (gaussianWeight_pos _ _).le)
  rw [div_pow, hden]
  have hXn : 0 < X ^ n := pow_pos hX n
  calc l2 ((psiTrunc t : (Fin n → ZMod D) → ℂ) - psiPer t) ^ 2 / X ^ n
      ≤ (X ^ n - Y ^ n) / X ^ n := div_le_div_of_nonneg_right hnum hXn.le
    _ = 1 - (Y / X) ^ n := by rw [div_pow]; field_simp
    _ ≤ n * (1 - Y / X) :=
        one_sub_pow_le (div_nonneg (by linarith) hX.le) (div_le_one_of_le₀ hYX hX.le) n
    _ = n * ((X - Y) / X) := by field_simp
    _ ≤ n * (X - Y) := by
        gcongr; exact div_le_self (sub_nonneg.mpr hYX) (by linarith)
    _ ≤ n * (2 * wrapTail (2 * t / D) * ∑' x : ℤ, gaussianWeight t (x : ℝ)) := by gcongr
    _ = 2 * n * wrapTail (2 * t / D) * ∑' x : ℤ, gaussianWeight t (x : ℝ) := by ring

/-- Truncation part of `δ`, explicit: `TV(measPn Ψ_trunc, measPn Ψ_per) ≤ 2√(2n·τ·S)`. -/
theorem tvDist_trunc_per_explicit {n : ℕ} {t : ℝ} (ht : 0 < t) :
    tvDist (measPn (psiTrunc t : (Fin n → ZMod D) → ℂ)) (measPn (psiPer t))
      ≤ 2 * √(2 * n * wrapTail (2 * t / D) * ∑' x : ℤ, gaussianWeight t (x : ℝ)) := by
  refine (tvDist_measPn_trunc_per ht).trans ?_
  rw [mul_div_assoc]
  gcongr
  exact (le_abs_self _).trans (Real.abs_le_sqrt (trunc_ratio_sq ht))

/-- **The explicit single-sample `δ`:**
`δ(n, D, t) = 2√(2n·ρ_{2t/D}(ℤ∖0)·ρ_t(ℤ)) + n·√2·t·ε(2+ε)`, `ε = ρ_{2/t}(ℤ∖0)`. -/
noncomputable def deltaQFT (n D : ℕ) (t : ℝ) : ℝ :=
  2 * √(2 * n * wrapTail (2 * t / D) * ∑' x : ℤ, gaussianWeight t (x : ℝ)) +
    n * (√2 * t * (wrapTail (2 / t) * (2 + wrapTail (2 / t))))

/-- **Piece 3 (single explicit `δ`).** The QFT measurement law of the centered truncated Gaussian
register state is within `deltaQFT n D t` in TV of the reference mixture law `pRef t`. -/
theorem tvDist_qft_ref {n : ℕ} {t : ℝ} (ht : 0 < t) :
    tvDist (measPn (psiTrunc t : (Fin n → ZMod D) → ℂ)) (pRef t) ≤ deltaQFT n D t :=
  (tvDist_triangle _ (measPn (psiPer t)) _).trans
    (add_le_add (tvDist_trunc_per_explicit ht) (tvDist_per_ref ht))

end Trunc

/-! ### The register image of `DualCosetModel` -/

section RegImage

open Real

variable {D : ℕ} [NeZero D]

/-- Register readout of a latent pair `(w, z)` (sample `w + z/D` when `B = id`, `P = (1/D)·I`,
`c = 0`): `D·(w + z/D) = D w + z ≡ z (mod D)`. -/
def regMap {n : ℕ} (p : (Fin n → ℤ) × (Fin n → ℤ)) : Fin n → ZMod D := fun i => (p.2 i : ZMod D)

/-- `ℂ`-free product formula for nonnegative real Gaussians, from `tsum_pi_prod`. -/
theorem tsum_pi_prod_real {n : ℕ} (f : Fin n → ℤ → ℝ) (hf : ∀ i, Summable (fun k => ‖f i k‖)) :
    ∑' z : Fin n → ℤ, ∏ i, f i (z i) = ∏ i, ∑' k, f i k := by
  have h := (tsum_pi_prod (fun i k => ((f i k : ℝ) : ℂ))
    (fun i => (hf i).congr (fun k => by rw [Complex.norm_real]))).2
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, Complex.ofReal_prod]
  simp only [Complex.ofReal_prod]
  rw [h]
  exact Finset.prod_congr rfl (fun i _ => (Complex.ofReal_tsum _).symm)

/-- The grid Gaussian factorizes: with `P = (1/D)·I`, `c = 0`,
`ρ_s(‖P z + c‖) = ∏ᵢ ρ_{D s}(zᵢ)`. -/
theorem gauss_grid_eq {n : ℕ} {M : DualCosetModel n} (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x)
    (hc : M.c = 0) (z : Fin n → ℤ) :
    gaussianWeight M.s ‖M.grid.φ z + M.c‖ = ∏ i, gaussianWeight (D * M.s) (z i : ℝ) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hs := M.s_pos
  have hφ : M.grid.φ z = M.P (intVec z) := rfl
  rw [hc, add_zero, hφ, hP]
  simp only [gaussianWeight, ← Real.exp_sum]
  congr 1
  rw [norm_smul, mul_pow, norm_intVec_sq, sqNorm, Real.norm_eq_abs, abs_inv, abs_of_pos hD,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  field_simp

theorem summable_gauss_norm {W : ℝ} (hW : 0 < W) :
    Summable (fun k : ℤ => ‖gaussianWeight W (k : ℝ)‖) :=
  (summable_gauss_int hW).congr (fun k => by
    rw [Real.norm_eq_abs, abs_of_pos (gaussianWeight_pos _ _)])

/-- The grid mass: `ρ_s(Pℤⁿ + c) = (∑_{r∈ℤ/D} P_{Ds}(r))ⁿ`. -/
theorem grid_mass_eq {n : ℕ} {M : DualCosetModel n} (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x)
    (hc : M.c = 0) : M.grid.mass M.s M.c = (∑ r : ZMod D, perG (D * M.s) r) ^ n := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hW : 0 < (D : ℝ) * M.s := mul_pos hD M.s_pos
  rw [GLattice.mass]
  simp only [gauss_grid_eq hP hc]
  rw [tsum_pi_prod_real (fun _ k => gaussianWeight (D * M.s) (k : ℝ))
    (fun _ => summable_gauss_norm hW), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sum_perG hW]

/-- Fiber sum over a residue class: `∑_{z ≡ u (mod D)} ∏ᵢ ρ_W(zᵢ) = ∏ᵢ P_W(uᵢ)`. -/
theorem fiber_sum {n : ℕ} {W : ℝ} (hW : 0 < W) (u : Fin n → ZMod D) :
    ∑' z : Fin n → ℤ, (if (fun i => (z i : ZMod D)) = u then ∏ i, gaussianWeight W (z i : ℝ)
      else 0) = ∏ i, perG W (u i) := by
  classical
  set f : (Fin n → ℤ) → (Fin n → ℤ) := fun k i => (u i).valMinAbs + (D : ℤ) * k i with hf
  have hD : (D : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hinj : Function.Injective f := by
    intro a b hab
    funext i
    have := congrFun hab i
    simp only [f] at this
    exact mul_left_cancel₀ hD (by linarith)
  have hsupp : Function.support (fun z : Fin n → ℤ =>
      if (fun i => (z i : ZMod D)) = u then ∏ i, gaussianWeight W (z i : ℝ) else 0)
      ⊆ Set.range f := by
    intro z hz
    simp only [Function.mem_support] at hz
    split_ifs at hz with hzu
    · have hc : ∀ i, ∃ c : ℤ, z i = (u i).valMinAbs + (D : ℤ) * c := by
        intro i
        have h1 : (((u i).valMinAbs : ℤ) : ZMod D) = (z i : ZMod D) := by
          rw [ZMod.coe_valMinAbs]; exact (congrFun hzu i).symm
        obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
        exact ⟨c, by linarith⟩
      choose c hc using hc
      exact ⟨c, funext (fun i => (hc i).symm)⟩
    · exact absurd rfl hz
  rw [← hinj.tsum_eq hsupp]
  have hcast : ∀ k : Fin n → ℤ, (fun i => ((f k i : ℤ) : ZMod D)) = u := by
    intro k; funext i; simp [f]
  simp only [hcast, ↓reduceIte]
  have hsum := tsum_pi_prod_real
    (fun i k => gaussianWeight W (((u i).valMinAbs : ℝ) + (D : ℝ) * (k : ℝ)))
    (fun i => (summable_gauss_shiftD (D := D) hW _).congr (fun k => by
      rw [Real.norm_eq_abs, abs_of_pos (gaussianWeight_pos _ _)]))
  unfold perG
  rw [← hsum]
  refine tsum_congr (fun k => Finset.prod_congr rfl (fun i _ => ?_))
  simp [f]

/-- **Register image of `DualCosetModel` = `pRef`.** For a model with `P = (1/D)·I`, `c = 0` and
perturbation width `s = dualWidthRho t = 1/(√2 t)` (any `B`, `σ`), the probability that the
register readout `regMap` of a latent pair equals `u` is exactly `pRef t u`. -/
theorem regImage_eq {n : ℕ} {t : ℝ} (ht : 0 < t) {M : DualCosetModel n}
    (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (u : Fin n → ZMod D) :
    ∑' p : (Fin n → ℤ) × (Fin n → ℤ), (if regMap p = u then M.wt p else 0) = pRef t u := by
  classical
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hDs : (D : ℝ) * M.s = D / t / √2 := by
    rw [hs, dualWidthRho]; field_simp
  set g : (Fin n → ℤ) → ℝ := fun z => if (fun i => (z i : ZMod D)) = u then M.eW z else 0 with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    simp only [g]; split_ifs; exacts [M.eW_nonneg z, le_rfl]
  have hgs : Summable g := Summable.of_nonneg_of_le hg0
    (fun z => by simp only [g]; split_ifs; exacts [le_rfl, M.eW_nonneg z]) M.summable_eW
  have hy : Summable (fun w => ‖M.yW w‖) :=
    M.summable_yW.congr (fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (M.yW_nonneg w)])
  have hgn : Summable (fun z => ‖g z‖) :=
    hgs.congr (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 z)])
  have hprod := tsum_mul_tsum_of_summable_norm hy hgn
  have hterm : ∀ p : (Fin n → ℤ) × (Fin n → ℤ),
      (if regMap p = u then M.wt p else 0) = M.yW p.1 * g p.2 := by
    intro p
    rw [show (regMap p : Fin n → ZMod D) = (fun i => ((p.2 i : ℤ) : ZMod D)) from rfl]
    simp only [g, DualCosetModel.wt]
    split_ifs <;> simp
  rw [tsum_congr hterm, ← hprod, M.tsum_yW, one_mul]
  have hge : ∀ z, g z = (if (fun i => (z i : ZMod D)) = u then
      ∏ i, gaussianWeight (D * M.s) (z i : ℝ) else 0) / M.grid.mass M.s M.c := by
    intro z
    simp only [g, DualCosetModel.eW]
    split_ifs
    · rw [gauss_grid_eq hP hc]
    · simp
  rw [tsum_congr hge, tsum_div_const, fiber_sum (mul_pos hD M.s_pos), grid_mass_eq hP hc, hDs,
    pRef]
  unfold mixLaw1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end RegImage

end QWEEG.QFT
