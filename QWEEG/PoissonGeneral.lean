module

public import QWEEG.PoissonDiag

/-!
# QWEEG.PoissonGeneral — `PoissonFor B` for every invertible `B`

Route: periodize `x ↦ ρ_s(Bx + c)` over `ℤⁿ`, expand it in a Fourier series on
`UnitAddTorus (Fin n)` (`hasSum_mFourier_series_apply_of_summable`), and evaluate the
coefficients as Fourier transforms on `ℝⁿ`.

Proved here:
* `integral_comp_B`: `∫ f(By) dy = |det B|⁻¹ ∫ f` (Haar pushforward);
* `fourier_gaussian_std`: `∫ ρ_s(y) e^{-2πi⟨η,y⟩} dy = sⁿ ρ_{1/s}(η)`;
* `fourier_gaussian_B`: **`∫ ρ_s(Bx+c) e^{-2πi⟨ξ,x⟩} dx = sⁿ/|det B| · e^{2πi⟨B^{-T}ξ,c⟩} ρ_{1/s}(B^{-T}ξ)`**,
  i.e. the Fourier coefficients appearing in `PoissonFor B`;
* tiling of `ℝⁿ` by `z + (0,1]ⁿ` (`integral_unfold`, `lintegral_unfold`), the continuous
  periodization `perB` and its descent `perT` to the torus, and `mFourierCoeff_perT`;
* **`poissonFor_general B : PoissonFor B`** for every invertible `B`, hence
  `mass_ge_of_smooth`, `mass_Icc_of_smooth`, `LatticeSamplingModel.goodProb_ge_smooth` and
  `regev_recover_smooth` with no Poisson or `β` hypothesis.

No `axiom`, no `sorry`, no `native_decide`.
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

/-! ## Tiling `ℝⁿ` by integer translates of the unit cube -/

/-- Integer vector as a point of `Fin n → ℝ`. -/
def intR (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

/-- The unit cube `(0,1]ⁿ`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}

/-- Its translate `z + (0,1]ⁿ`. -/
def tile (z : Fin n → ℤ) : Set (Fin n → ℝ) := {y | ∀ i, y i ∈ Set.Ioc (z i : ℝ) (z i + 1)}

theorem measurableSet_tile (z : Fin n → ℤ) : MeasurableSet (tile z) := by
  have : tile z = Set.pi Set.univ (fun i => Set.Ioc (z i : ℝ) (z i + 1)) := by
    ext y; simp [tile]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem measurableSet_cube (n : ℕ) : MeasurableSet (cube n) := by
  have : cube n = Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) 1) := by ext y; simp [cube]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem mem_tile_iff {z : Fin n → ℤ} {y : Fin n → ℝ} : y ∈ tile z ↔ ∀ i, ⌈y i⌉ = z i + 1 := by
  simp only [tile, Set.mem_ofPred_eq, Set.mem_Ioc]
  refine forall_congr' fun i => ?_
  rw [Int.ceil_eq_iff]; push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

theorem iUnion_tile : (⋃ z : Fin n → ℤ, tile z) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨fun i => ⌈y i⌉ - 1, ?_⟩
  rw [mem_tile_iff]; intro i; ring

theorem tile_disjoint : Pairwise (Function.onFun Disjoint (tile (n := n))) := by
  intro z z' hne
  refine Set.disjoint_left.2 fun y hy hy' => hne ?_
  rw [mem_tile_iff] at hy hy'
  funext i; have := (hy i).symm.trans (hy' i); linarith

theorem preimage_tile (z : Fin n → ℤ) : (fun x => x + intR z) ⁻¹' tile z = cube n := by
  ext x; simp only [Set.mem_preimage, tile, cube, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.add_apply,
    intR]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem setIntegral_tile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : (Fin n → ℝ) → E) (z : Fin n → ℤ) :
    ∫ y in tile z, φ y = ∫ x in cube n, φ (x + intR z) := by
  rw [← preimage_tile z]
  exact ((measurePreserving_add_right volume (intR z)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) φ (tile z)).symm

theorem setLIntegral_tile (φ : (Fin n → ℝ) → ENNReal) (z : Fin n → ℤ) :
    ∫⁻ y in tile z, φ y = ∫⁻ x in cube n, φ (x + intR z) := by
  rw [← preimage_tile z]
  exact ((measurePreserving_add_right volume (intR z)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _) φ (tile z)).symm

/-- **Unfolding (lintegral).** `∫⁻ φ = ∑_z ∫⁻_{cube} φ(x + z)`. -/
theorem lintegral_unfold (φ : (Fin n → ℝ) → ENNReal) :
    ∫⁻ y, φ y = ∑' z, ∫⁻ x in cube n, φ (x + intR z) := by
  rw [← setLIntegral_univ, ← iUnion_tile, lintegral_iUnion measurableSet_tile tile_disjoint]
  exact tsum_congr fun z => setLIntegral_tile φ z

/-- **Unfolding (integral).** For integrable `φ`, `∫ φ = ∑_z ∫_{cube} φ(x + z)`. -/
theorem integral_unfold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : (Fin n → ℝ) → E) (hφ : Integrable φ) :
    ∫ y, φ y = ∑' z, ∫ x in cube n, φ (x + intR z) := by
  rw [← setIntegral_univ, ← iUnion_tile,
    integral_iUnion measurableSet_tile tile_disjoint hφ.integrableOn]
  exact tsum_congr fun z => setIntegral_tile φ z

theorem volume_cube (n : ℕ) : volume (cube n) = 1 := by
  have : cube n = Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) 1) := by ext y; simp [cube]
  rw [this, volume_pi_pi]; simp

/-! ## Periodization of `x ↦ ρ_s(Bx + c)` -/

/-- `x ↦ ρ_s(B x + c)` on `Fin n → ℝ`. -/
noncomputable def hfun (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) (x : Fin n → ℝ) : ℝ :=
  gaussianWeight s ‖B (WithLp.toLp 2 x) + c‖

theorem continuous_hfun (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) : Continuous (hfun B s c) := by
  unfold hfun gaussianWeight
  have : Continuous (fun x : Fin n → ℝ => WithLp.toLp 2 x) := PiLp.continuous_toLp 2 _
  fun_prop

theorem toLp_add_intR (x : Fin n → ℝ) (z : Fin n → ℤ) :
    WithLp.toLp 2 (x + intR z) = WithLp.toLp 2 x + intVec z := by
  rw [WithLp.toLp_add]; rfl

theorem hfun_shift (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) (x : Fin n → ℝ) (z : Fin n → ℤ) :
    hfun B s c (x + intR z) =
      gaussianWeight s ‖(GLattice.ofEquiv B).φ z + (B (WithLp.toLp 2 x) + c)‖ := by
  unfold hfun
  rw [toLp_add_intR, map_add]
  congr 2
  show B (WithLp.toLp 2 x) + B (intVec z) + c = B (intVec z) + (B (WithLp.toLp 2 x) + c)
  abel

/-- Uniform Gaussian domination of the translates on `‖x‖ ≤ R`. -/
theorem hfun_shift_le (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n) {R : ℝ}
    {x : Fin n → ℝ} (hx : ‖(WithLp.toLp 2 x : Euc n)‖ ≤ R) (z : Fin n → ℤ) :
    hfun B s c (x + intR z) ≤
      Real.exp (π * (‖(B : Euc n →L[ℝ] Euc n)‖ * R + ‖c‖) ^ 2 / s ^ 2) *
        thetaTerm (1 / (2 * s ^ 2 * (GLattice.ofEquiv B).K)) z := by
  rw [hfun_shift]
  refine (gaussianWeight_shift_le (GLattice.ofEquiv B).K_pos
    (GLattice.ofEquiv B).coercive hs (B (WithLp.toLp 2 x) + c) z).trans ?_
  have h1 : ‖B (WithLp.toLp 2 x) + c‖ ≤ ‖(B : Euc n →L[ℝ] Euc n)‖ * R + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add
      (((B : Euc n →L[ℝ] Euc n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) le_rfl)
  have h2 : ‖B (WithLp.toLp 2 x) + c‖ ^ 2 ≤
      (‖(B : Euc n →L[ℝ] Euc n)‖ * R + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hs2 : 0 < s ^ 2 := by positivity
  have ht : 0 ≤ π / s ^ 2 := div_nonneg Real.pi_pos.le hs2.le
  have : π * ‖B (WithLp.toLp 2 x) + c‖ ^ 2 / s ^ 2 ≤
      π * (‖(B : Euc n →L[ℝ] Euc n)‖ * R + ‖c‖) ^ 2 / s ^ 2 := by
    rw [div_le_div_iff_of_pos_right hs2]; nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 this)
    (by unfold thetaTerm; exact (Real.exp_pos _).le)

theorem summable_theta_B (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) :
    Summable (thetaTerm (n := n) (1 / (2 * s ^ 2 * (GLattice.ofEquiv B).K))) :=
  (thetaN_spec (by have := (GLattice.ofEquiv B).K_pos; positivity) n).1

/-- The periodization `P(x) = ∑_{z∈ℤⁿ} ρ_s(B(x+z) + c)`. -/
noncomputable def perB (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) (x : Fin n → ℝ) : ℝ :=
  ∑' z, hfun B s c (x + intR z)

theorem continuous_perB (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n) :
    Continuous (perB B s c) := by
  rw [continuous_iff_continuousAt]
  intro x0
  set R := ‖(WithLp.toLp 2 x0 : Euc n)‖ + 1
  set U : Set (Fin n → ℝ) := {x | ‖(WithLp.toLp 2 x : Euc n)‖ < R}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hx0 : x0 ∈ U := by show _ < _; linarith
  have hon : ContinuousOn (perB B s c) U := by
    refine continuousOn_tsum (fun z => ((continuous_hfun B s c).comp
      (continuous_id.add continuous_const)).continuousOn)
      ((summable_theta_B B hs).mul_left
        (Real.exp (π * (‖(B : Euc n →L[ℝ] Euc n)‖ * R + ‖c‖) ^ 2 / s ^ 2)))
      fun z x hx => ?_
    rw [Real.norm_eq_abs, abs_of_pos (by unfold hfun; exact gaussianWeight_pos _ _)]
    exact hfun_shift_le B hs c (le_of_lt hx) z
  exact hon.continuousAt (hU.mem_nhds hx0)

theorem perB_add_intR (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) (x : Fin n → ℝ)
    (y : Fin n → ℤ) : perB B s c (x + intR y) = perB B s c x := by
  unfold perB
  conv_rhs => rw [← (Equiv.addLeft y).tsum_eq]
  congr 1; funext z
  congr 1
  simp only [Equiv.coe_addLeft]
  funext i; simp only [Pi.add_apply, intR, Int.cast_add]; ring

theorem perB_zero (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) :
    perB B s c 0 = (GLattice.ofEquiv B).mass s c := by
  unfold perB GLattice.mass
  congr 1; funext z
  rw [hfun_shift, WithLp.toLp_zero, map_zero, zero_add]

/-! ## Descending to the torus -/

open UnitAddTorus Topology

/-- The quotient map `ℝⁿ → (ℝ/ℤ)ⁿ`. -/
def qT (n : ℕ) (x : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i => (x i : UnitAddCircle)

theorem isQuotientMap_qT (n : ℕ) : IsQuotientMap (qT n) :=
  (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

theorem qT_eq {a b : Fin n → ℝ} (h : qT n a = qT n b) : ∃ y : Fin n → ℤ, b = a + intR y := by
  have hi : ∀ i, ∃ k : ℤ, (k : ℝ) = -a i + b i := by
    intro i
    have := congrFun h i
    simp only [qT] at this
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 this)
    exact ⟨k, by simpa using hk⟩
  choose y hy using hi
  exact ⟨y, funext fun i => by simp only [Pi.add_apply, intR, hy i]; ring⟩

/-- `qT` as a continuous map. -/
def qTC (n : ℕ) : C(Fin n → ℝ, UnitAddTorus (Fin n)) := ⟨qT n, (isQuotientMap_qT n).continuous⟩

theorem isQuotientMap_qTC (n : ℕ) : IsQuotientMap (qTC n) := isQuotientMap_qT n

/-- The periodization as a continuous complex function on `ℝⁿ`. -/
noncomputable def perC (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n) :
    C(Fin n → ℝ, ℂ) :=
  ⟨fun x => (perB B s c x : ℂ), Complex.continuous_ofReal.comp (continuous_perB B hs c)⟩

theorem perC_factors (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n) :
    Function.FactorsThrough (perC B hs c) (qTC n) := fun a b h => by
  obtain ⟨y, rfl⟩ := qT_eq h
  simp [perC, perB_add_intR]

/-- The periodization descended to `UnitAddTorus (Fin n)`. -/
noncomputable def perT (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n) :
    C(UnitAddTorus (Fin n), ℂ) :=
  (isQuotientMap_qTC n).lift (perC B hs c) (perC_factors B hs c)

theorem perT_qT (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n) (x : Fin n → ℝ) :
    perT B hs c (qT n x) = (perB B s c x : ℂ) :=
  DFunLike.congr_fun ((isQuotientMap_qTC n).lift_comp (perC B hs c) (perC_factors B hs c)) x

/-- Exponential monomials pulled back to `ℝⁿ`. -/
theorem mFourier_qT (k : Fin n → ℤ) (x : Fin n → ℝ) :
    mFourier k (qT n x) =
      Complex.exp (2 * π * I * (inner ℝ (intVec k) (WithLp.toLp 2 x : Euc n) : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, qT, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [intVec]; ring

theorem mFourier_qT_zero (k : Fin n → ℤ) : mFourier k (qT n 0) = 1 := by
  rw [mFourier_qT, WithLp.toLp_zero, inner_zero_right]; simp

/-! ## Fourier coefficients of the periodization -/

theorem norm_toLp_le_of_cube {x : Fin n → ℝ} (hx : x ∈ cube n) :
    ‖(WithLp.toLp 2 x : Euc n)‖ ≤ √(n : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have : ∀ i, ‖(WithLp.toLp 2 x : Euc n).ofLp i‖ ^ 2 ≤ 1 := fun i => by
    have h := hx i
    simp only [Set.mem_Ioc] at h
    rw [Real.norm_eq_abs, sq_abs]
    show x i ^ 2 ≤ 1
    nlinarith [h.1, h.2]
  calc ∑ i, ‖(WithLp.toLp 2 x : Euc n).ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => this i
    _ = n := by simp

/-- `e_k(x) = e^{-2πi⟨k,x⟩}`. -/
noncomputable def ek (k : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (-(2 * π * I * (inner ℝ (intVec k) (WithLp.toLp 2 x : Euc n) : ℂ)))

theorem continuous_ek (k : Fin n → ℤ) : Continuous (ek k) := by
  unfold ek
  have : Continuous (fun x : Fin n → ℝ => (WithLp.toLp 2 x : Euc n)) := PiLp.continuous_toLp 2 _
  fun_prop

theorem norm_ek (k : Fin n → ℤ) (x : Fin n → ℝ) : ‖ek k x‖ = 1 := by
  unfold ek
  rw [show -(2 * π * I * (inner ℝ (intVec k) (WithLp.toLp 2 x : Euc n) : ℂ)) =
      ((-(2 * π * inner ℝ (intVec k) (WithLp.toLp 2 x : Euc n)) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem ek_add_intR (k : Fin n → ℤ) (x : Fin n → ℝ) (z : Fin n → ℤ) :
    ek k (x + intR z) = ek k x := by
  unfold ek
  rw [toLp_add_intR, inner_add_right, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]
  have hm : (inner ℝ (intVec k) (intVec z) : ℝ) = ((∑ i, k i * z i : ℤ) : ℝ) := by
    rw [PiLp.inner_apply]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [intVec]; ring
  rw [hm, show -(2 * π * I * ((((∑ i, k i * z i : ℤ) : ℝ)) : ℂ)) =
      ((-(∑ i, k i * z i) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem mFourier_neg_qT (k : Fin n → ℤ) (x : Fin n → ℝ) : mFourier (-k) (qT n x) = ek k x := by
  rw [mFourier_qT, ek]
  congr 1
  have : intVec (-k) = -intVec k := by
    unfold intVec; rw [← WithLp.toLp_neg]; congr 1; funext i; simp
  rw [this, inner_neg_left]; push_cast; ring

/-- The domination constant on the unit cube. -/
noncomputable def cubeConst (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) : ℝ :=
  Real.exp (π * (‖(B : Euc n →L[ℝ] Euc n)‖ * √(n : ℝ) + ‖c‖) ^ 2 / s ^ 2)

theorem hfun_cube_le (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n)
    {x : Fin n → ℝ} (hx : x ∈ cube n) (z : Fin n → ℤ) :
    hfun B s c (x + intR z) ≤
      cubeConst B s c * thetaTerm (1 / (2 * s ^ 2 * (GLattice.ofEquiv B).K)) z :=
  hfun_shift_le B hs c (norm_toLp_le_of_cube hx) z

theorem summable_cube_bound (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n) :
    Summable (fun z : Fin n → ℤ => cubeConst B s c * thetaTerm (1 / (2 * s ^ 2 * (GLattice.ofEquiv B).K)) z) :=
  (summable_theta_B B hs).mul_left _

theorem cube_bound_nonneg (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) (z : Fin n → ℤ) :
    0 ≤ cubeConst B s c * thetaTerm (1 / (2 * s ^ 2 * (GLattice.ofEquiv B).K)) z :=
  mul_nonneg (Real.exp_pos _).le (by unfold thetaTerm; exact (Real.exp_pos _).le)

theorem hfun_nonneg (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) (x : Fin n → ℝ) :
    0 ≤ hfun B s c x := (gaussianWeight_pos _ _).le

/-- Per-tile lintegral bound for any function dominated by `hfun`. -/
theorem lintegral_cube_le (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n)
    (f : (Fin n → ℝ) → ℂ) (hf : ∀ x, ‖f x‖ = hfun B s c x) (z : Fin n → ℤ) :
    ∫⁻ x in cube n, ‖f (x + intR z)‖ₑ ≤
      ENNReal.ofReal (cubeConst B s c * thetaTerm (1 / (2 * s ^ 2 * (GLattice.ofEquiv B).K)) z) := by
  calc ∫⁻ x in cube n, ‖f (x + intR z)‖ₑ
      ≤ ∫⁻ _x in cube n, ENNReal.ofReal
          (cubeConst B s c * thetaTerm (1 / (2 * s ^ 2 * (GLattice.ofEquiv B).K)) z) := by
        refine setLIntegral_mono' (measurableSet_cube n) fun x hx => ?_
        rw [← ofReal_norm, hf]
        exact ENNReal.ofReal_le_ofReal (hfun_cube_le B hs c hx z)
    _ = _ := by rw [setLIntegral_const, volume_cube, mul_one]

theorem tsum_cube_ne_top (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n) :
    ∑' z : Fin n → ℤ, ENNReal.ofReal
      (cubeConst B s c * thetaTerm (1 / (2 * s ^ 2 * (GLattice.ofEquiv B).K)) z) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (cube_bound_nonneg B s c) (summable_cube_bound B hs c)]
  exact ENNReal.ofReal_ne_top

/-- `x ↦ e_k(x) ρ_s(Bx + c)` is integrable on `ℝⁿ`. -/
theorem integrable_ek_hfun (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) (c : Euc n)
    (k : Fin n → ℤ) : Integrable (fun x => ek k x * (hfun B s c x : ℂ)) := by
  have hnorm : ∀ x, ‖ek k x * (hfun B s c x : ℂ)‖ = hfun B s c x := fun x => by
    rw [norm_mul, norm_ek, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hfun_nonneg B s c x)]
  refine ⟨((continuous_ek k).mul (Complex.continuous_ofReal.comp
    (continuous_hfun B s c))).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_unfold]
  exact lt_of_le_of_lt (tsum_le_tsum fun z =>
    lintegral_cube_le B hs c _ hnorm z) (lt_top_iff_ne_top.2 (tsum_cube_ne_top B hs c))

/-- The coefficient integrand `e_k(y) ρ_s(By + c)`. -/
noncomputable def ekh (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) (k : Fin n → ℤ)
    (y : Fin n → ℝ) : ℂ :=
  ek k y * (hfun B s c y : ℂ)

theorem norm_ekh (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) (k : Fin n → ℤ) (y : Fin n → ℝ) :
    ‖ekh B s c k y‖ = hfun B s c y := by
  rw [ekh, norm_mul, norm_ek, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hfun_nonneg B s c y)]

theorem continuous_ekh (B : Euc n ≃L[ℝ] Euc n) (s : ℝ) (c : Euc n) (k : Fin n → ℤ) :
    Continuous (ekh B s c k) :=
  (continuous_ek k).mul (Complex.continuous_ofReal.comp (continuous_hfun B s c))

theorem integral_ekh (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : 0 < s) (c : Euc n)
    (k : Fin n → ℤ) :
    ∫ y, ekh B s c k y =
      ((s ^ n / absDet B : ℝ) : ℂ) *
        (Complex.exp (2 * π * I * (inner ℝ (dualVec B k) c : ℂ)) *
          (gaussianWeight (1 / s) (dualPts B k) : ℂ)) := by
  have h2 : ∫ y, ekh B s c k y = ∫ v : Euc n, (gaussianWeight s ‖B v + c‖ : ℂ) *
      Complex.exp (-(2 * π * I * (inner ℝ (intVec k) v : ℂ))) := by
    rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ekh, ek, hfun]
    ring
  rw [h2, fourier_gaussian_B B hs c (intVec k)]
  rfl

/-- **Fourier coefficients of the periodization**:
`ĉ_k = sⁿ/|det B| · e^{2πi⟨B^{-T}k, c⟩} ρ_{1/s}(B^{-T}k)`. -/
theorem mFourierCoeff_perT (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : 0 < s) (c : Euc n)
    (k : Fin n → ℤ) :
    mFourierCoeff (perT B hs.ne' c) k =
      ((s ^ n / absDet B : ℝ) : ℂ) *
        (Complex.exp (2 * π * I * (inner ℝ (dualVec B k) c : ℂ)) *
          (gaussianWeight (1 / s) (dualPts B k) : ℂ)) := by
  have hs' := hs.ne'
  rw [mFourierCoeff_eq_integral _ k 0]
  have hset : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      cube n := by ext x; simp [cube]
  rw [hset]
  have h1 : ∀ x : Fin n → ℝ, mFourier (-k) (fun i => (x i : UnitAddCircle)) •
      perT B hs' c (fun i => (x i : UnitAddCircle)) = ∑' z, ekh B s c k (x + intR z) := by
    intro x
    change mFourier (-k) (qT n x) • perT B hs' c (qT n x) = _
    rw [mFourier_neg_qT, perT_qT, smul_eq_mul, perB, Complex.ofReal_tsum, ← tsum_mul_left]
    exact tsum_congr fun z => by rw [ekh, ek_add_intR]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
  rw [integral_tsum (f := fun z x => ekh B s c k (x + intR z)) (fun z => ((continuous_ekh B s c k).comp
      (continuous_id.add (continuous_const (y := intR z)))).aestronglyMeasurable)
    (ne_top_of_le_ne_top (tsum_cube_ne_top B hs' c)
      (tsum_le_tsum fun z => lintegral_cube_le B hs' c _ (norm_ekh B s c k) z))]
  rw [← integral_unfold (ekh B s c k) (integrable_ek_hfun B hs' c k), ← integral_ekh B hs c k]

/-- **The Poisson identity for every invertible `B`.** -/
theorem poissonFor_general (B : Euc n ≃L[ℝ] Euc n) : PoissonFor B := by
  intro s hs c
  have hs' := hs.ne'
  have hsum : Summable (mFourierCoeff (perT B hs' c)) := by
    refine Summable.of_norm ?_
    have := (summable_dual B (one_div_ne_zero hs')).mul_left (s ^ n / absDet B)
    refine this.congr fun k => ?_
    rw [mFourierCoeff_perT B hs c k, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by positivity) (absDet_pos B).le),
      abs_of_pos (gaussianWeight_pos _ _),
      show (2 * π * I * (inner ℝ (dualVec B k) c : ℂ)) =
        ((2 * π * inner ℝ (dualVec B k) c : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have h := hasSum_mFourier_series_apply_of_summable hsum (qT n 0)
  rw [perT_qT, perB_zero] at h
  rw [← h.tsum_eq]
  simp_rw [mFourier_qT_zero, smul_eq_mul, mul_one, mFourierCoeff_perT B hs c]
  rw [tsum_mul_left]

/-- **`β` eliminated for every `L = B·ℤⁿ`:** `ρ_s(L+c) ≥ (1−ε)/(1+ε)·ρ_s(L)` whenever
`ρ_{1/s}(L*) ≤ 1 + ε`. -/
theorem mass_ge_of_smooth (B : Euc n ≃L[ℝ] Euc n) {ε s : ℝ} (hs : 0 < s)
    (hsm : IsSmooth B ε s) (c : Euc n) :
    (1 - ε) / (1 + ε) * (GLattice.ofEquiv B).mass s 0 ≤ (GLattice.ofEquiv B).mass s c :=
  PoissonFor.mass_ge (poissonFor_general B) hs hsm c

/-- `ρ_s(L+c) ∈ [1−ε, 1+ε]·sⁿ/|det B|` for every `L = B·ℤⁿ` and `ε`-smoothing `s`. -/
theorem mass_Icc_of_smooth (B : Euc n ≃L[ℝ] Euc n) {ε s : ℝ} (hs : 0 < s)
    (hsm : IsSmooth B ε s) (c : Euc n) :
    s ^ n / absDet B * (1 - ε) ≤ (GLattice.ofEquiv B).mass s c ∧
      (GLattice.ofEquiv B).mass s c ≤ s ^ n / absDet B * (1 + ε) :=
  PoissonFor.mass_mem_Icc (poissonFor_general B) hs hsm c

/-- **`β`-free sampling bound, every `B`:** `Pr[CloseToCoset] ≥ 1 − 2⁻ⁿ(1+ε)/(1−ε)`. -/
theorem LatticeSamplingModel.goodProb_ge_smooth (M : LatticeSamplingModel (Euc n) n)
    {B : Euc n ≃L[ℝ] Euc n} (hL : M.L = GLattice.ofEquiv B) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth B ε M.s) :
    1 - (1 / 2) ^ n * ((1 + ε) / (1 - ε)) ≤ M.goodProb :=
  M.goodProb_ge_of_smooth hL (poissonFor_general B) hε hsm

variable {m : ℕ} {G : Type*} [CommGroup G]

/-- **Regev/EG end to end, `β`-free, for every error basis `B'`.** -/
theorem regev_recover_smooth (B : Euc (m + 2) ≃L[ℝ] Euc (m + 2)) (t : Euc (m + 2))
    (a : Fin m → G) (x g : G) (B' : Euc (m + 2) ≃L[ℝ] Euc (m + 2))
    (shift : Euc (m + 2)) {k : ℤ} (hx : x = g ^ k) {s : ℝ} (hs : 0 < s)
    {eps : ℝ} (heps : 0 < eps) (hrad : 2 * (√((m + 2 : ℕ) : ℝ) * s) < embedSep B)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth B' ε s) :
    1 - (1 / 2) ^ (m + 2) * ((1 + ε) / (1 - ε)) ≤
      (regevModel B t a x g (GLattice.ofEquiv B') shift hx s hs eps heps).prob
        {z | recoverReal (regevCoset a x g B t) (√((m + 2 : ℕ) : ℝ) * s) (readEmbed B t)
          ((regevModel B t a x g (GLattice.ofEquiv B') shift hx s hs eps heps).sample z) =
            some k} :=
  regev_recover_of_smooth B t a x g B' (poissonFor_general B') shift hx hs heps hrad hε hsm

end QWEEG
