module

public import QWEEG.Smoothing
public import QWEEG.PoissonZn

/-!
# QWEEG.PoissonDiag — the Poisson identity for diagonal `B` (separable case)
-/

@[expose] public section

namespace QWEEG

open Real Complex

variable {n : ℕ}

/-- **Separable Poisson identity with per-coordinate widths** `tᵢ > 0`:
`∑_z exp(-π∑ᵢ(zᵢ+uᵢ)²/tᵢ²) = (∏ tᵢ)·∑_w e^{2πi∑uᵢwᵢ} exp(-π∑ tᵢ²wᵢ²)`. -/
theorem poisson_shift_diag {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) (u : Fin n → ℝ) :
    ((∑' z : Fin n → ℤ, Real.exp (-π * ∑ i, ((z i : ℝ) + u i) ^ 2 / t i ^ 2) : ℝ) : ℂ) =
      (∏ i, (t i : ℂ)) * ∑' w : Fin n → ℤ,
        Complex.exp (2 * π * I * ∑ i, (u i : ℂ) * (w i : ℂ)) *
          (Real.exp (-π * ∑ i, t i ^ 2 * (w i : ℝ) ^ 2) : ℂ) := by
  set f : Fin n → ℤ → ℂ := fun i k => (Real.exp (-π * ((k : ℝ) + u i) ^ 2 / t i ^ 2) : ℂ)
  set g : Fin n → ℤ → ℂ := fun i w => Complex.exp (2 * π * I * u i * w) *
    (Real.exp (-π * t i ^ 2 * (w : ℝ) ^ 2) : ℂ)
  have hf : ∀ i, Summable (fun k => ‖f i k‖) := fun i =>
    (summable_shift_1d (ht i) (u i)).congr fun k => by
      simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hg : ∀ i, Summable (fun w => ‖g i w‖) := fun i => summable_dual_1d (ht i) (u i)
  have hL : ((∑' z : Fin n → ℤ, Real.exp (-π * ∑ i, ((z i : ℝ) + u i) ^ 2 / t i ^ 2) : ℝ) : ℂ)
      = ∑' z : Fin n → ℤ, ∏ i, f i (z i) := by
    rw [Complex.ofReal_tsum]
    congr 1; funext z
    simp only [f, ← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum]; congr 1; funext i; ring
  have hR : ∀ w : Fin n → ℤ, Complex.exp (2 * π * I * ∑ i, (u i : ℂ) * (w i : ℂ)) *
      (Real.exp (-π * ∑ i, t i ^ 2 * (w i : ℝ) ^ 2) : ℂ) = ∏ i, g i (w i) := by
    intro w
    simp only [g, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum,
      ← Complex.exp_sum]
    congr 2
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    · congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hL, (tsum_pi_prod f hf).2]
  simp_rw [hR]
  rw [(tsum_pi_prod g hg).2, ← Finset.prod_mul_distrib]
  congr 1; funext i
  exact poisson_shift_1d (ht i) (u i)

/-! ## Diagonal `B` -/

/-- Coordinatewise scaling `v ↦ (bᵢ vᵢ)ᵢ`. -/
noncomputable def diagLin (b : Fin n → ℝ) : Euc n →ₗ[ℝ] Euc n where
  toFun v := WithLp.toLp 2 (fun i => b i * v.ofLp i)
  map_add' v w := by rw [← WithLp.toLp_add]; congr 1; funext i; simp [mul_add]
  map_smul' r v := by rw [← WithLp.toLp_smul]; congr 1; funext i; simp; ring

theorem diagLin_comp {b b' : Fin n → ℝ} (h : ∀ i, b i * b' i = 1) :
    diagLin b ∘ₗ diagLin b' = LinearMap.id := by
  ext v i
  simp [diagLin, ← mul_assoc, h]

/-- **Diagonal `B = diag(b)`** (`bᵢ ≠ 0`) as a continuous linear equivalence. -/
noncomputable def diagEquiv (b : Fin n → ℝ) (hb : ∀ i, b i ≠ 0) : Euc n ≃L[ℝ] Euc n :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofLinearMap (diagLin b) (diagLin fun i => (b i)⁻¹)
      (diagLin_comp fun i => mul_inv_cancel₀ (hb i))
      (diagLin_comp fun i => inv_mul_cancel₀ (hb i)))

variable (b : Fin n → ℝ) (hb : ∀ i, b i ≠ 0)

theorem diagEquiv_apply (v : Euc n) :
    diagEquiv b hb v = WithLp.toLp 2 (fun i => b i * v.ofLp i) := rfl

theorem diagEquiv_symm_apply (v : Euc n) :
    (diagEquiv b hb).symm v = WithLp.toLp 2 (fun i => (b i)⁻¹ * v.ofLp i) := rfl

theorem det_diagEquiv :
    LinearMap.det ((diagEquiv b hb : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) = ∏ i, b i := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ((diagEquiv b hb : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) = Matrix.diagonal b := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [diagEquiv_apply, Matrix.diagonal_apply, eq_comm]
  rw [this, Matrix.det_diagonal]

theorem absDet_diagEquiv : absDet (diagEquiv b hb) = ∏ i, |b i| := by
  rw [absDet, ← Finset.abs_prod]
  congr 1
  exact det_diagEquiv b hb

theorem dualMap_diagEquiv :
    dualMap (diagEquiv b hb) = ((diagEquiv b hb).symm : Euc n →L[ℝ] Euc n) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  simp only [ContinuousLinearEquiv.coe_coe, diagEquiv_symm_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  congr 1; funext i; ring

theorem dualVec_diagEquiv (w : Fin n → ℤ) :
    dualVec (diagEquiv b hb) w = WithLp.toLp 2 (fun i => (b i)⁻¹ * (w i : ℝ)) := by
  rw [dualVec, dualMap_diagEquiv, ContinuousLinearEquiv.coe_coe, diagEquiv_symm_apply]
  rfl

/-- **The Poisson identity holds for every diagonal `B`.** -/
theorem poissonFor_diag : PoissonFor (diagEquiv b hb) := by
  intro s hs c
  set t : Fin n → ℝ := fun i => s / |b i| with htdef
  set u : Fin n → ℝ := fun i => c.ofLp i / b i with hudef
  have hb' : ∀ i, 0 < |b i| := fun i => abs_pos.2 (hb i)
  have ht : ∀ i, 0 < t i := fun i => div_pos hs (hb' i)
  have hmass : (GLattice.ofEquiv (diagEquiv b hb)).mass s c =
      ∑' z : Fin n → ℤ, Real.exp (-π * ∑ i, ((z i : ℝ) + u i) ^ 2 / t i ^ 2) := by
    unfold GLattice.mass
    congr 1; funext z
    show gaussianWeight s ‖diagEquiv b hb (intVec z) + c‖ = _
    unfold gaussianWeight
    rw [EuclideanSpace.real_norm_sq_eq]
    congr 1
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diagEquiv_apply, PiLp.add_apply, intVec, htdef, hudef]
    have hbi := hb i
    rw [div_pow, sq_abs]
    field_simp
  have hV : s ^ n / absDet (diagEquiv b hb) = ∏ i, t i := by
    rw [absDet_diagEquiv, htdef, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hmass, poisson_shift_diag ht u, hV, Complex.ofReal_prod]
  congr 1
  congr 1; funext w
  congr 1
  · congr 2
    rw [dualVec_diagEquiv, PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, hudef]
    push_cast; ring
  · unfold gaussianWeight
    rw [dualPts, EuclideanSpace.real_norm_sq_eq, dualVec_diagEquiv]
    congr 2
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [htdef]
    have hbi := hb i
    rw [div_pow, sq_abs]
    field_simp

/-! ## `β` eliminated for diagonal error lattices -/

/-- `β`-free `goodProb` bound for a diagonal error lattice `diag(b)·ℤⁿ` and **any** shift. -/
theorem LatticeSamplingModel.goodProb_ge_diag (M : LatticeSamplingModel (Euc n) n)
    (hL : M.L = GLattice.ofEquiv (diagEquiv b hb)) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (diagEquiv b hb) ε M.s) :
    1 - (1 / 2) ^ n * ((1 + ε) / (1 - ε)) ≤ M.goodProb :=
  M.goodProb_ge_of_smooth hL (poissonFor_diag b hb) hε hsm

/-- `ρ_s(L+c) ≥ (1−ε)/(1+ε)·ρ_s(L)` for diagonal `L`, hypothesis-free beyond smoothing. -/
theorem mass_ge_diag {ε s : ℝ} (hs : 0 < s) (hsm : IsSmooth (diagEquiv b hb) ε s) (c : Euc n) :
    (1 - ε) / (1 + ε) * (GLattice.ofEquiv (diagEquiv b hb)).mass s 0 ≤
      (GLattice.ofEquiv (diagEquiv b hb)).mass s c :=
  PoissonFor.mass_ge (poissonFor_diag b hb) hs hsm c

variable {m : ℕ} {G : Type*} [CommGroup G]

/-- **Regev/EG end to end, `β`-free, diagonal error lattice `diag(b)·ℤ^{m+2}`.** -/
theorem regev_recover_diag (B : Euc (m + 2) ≃L[ℝ] Euc (m + 2)) (t : Euc (m + 2))
    (a : Fin m → G) (x g : G) (b : Fin (m + 2) → ℝ) (hb : ∀ i, b i ≠ 0)
    (shift : Euc (m + 2)) {k : ℤ} (hx : x = g ^ k) {s : ℝ} (hs : 0 < s)
    {eps : ℝ} (heps : 0 < eps) (hrad : 2 * (√((m + 2 : ℕ) : ℝ) * s) < embedSep B)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (diagEquiv b hb) ε s) :
    1 - (1 / 2) ^ (m + 2) * ((1 + ε) / (1 - ε)) ≤
      (regevModel B t a x g (GLattice.ofEquiv (diagEquiv b hb)) shift hx s hs eps heps).prob
        {z | recoverReal (regevCoset a x g B t) (√((m + 2 : ℕ) : ℝ) * s) (readEmbed B t)
          ((regevModel B t a x g (GLattice.ofEquiv (diagEquiv b hb)) shift hx s hs eps
            heps).sample z) = some k} :=
  regev_recover_of_smooth B t a x g _ (poissonFor_diag b hb) shift hx hs heps hrad hε hsm

end QWEEG
