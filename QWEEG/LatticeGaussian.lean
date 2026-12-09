module

public import QWEEG.Banaszczyk

/-!
# QWEEG.LatticeGaussian — general full-rank lattices: coset bound, mass doubling, Banaszczyk

A lattice is enumerated as `L = φ(ℤⁿ)` with `φ : ℤⁿ →+ E` into a real inner-product space, with
a **coercivity** bound `‖z‖₂² ≤ K‖φ z‖²` and a **covering** radius `R`. Every `L = B·ℤⁿ` with
`B : ℝⁿ ≃L[ℝ] ℝⁿ` invertible gives one (`GLattice.ofEquiv`), with no further hypotheses.

Main results (no analytic hypotheses):
* `GLattice.mass_mul_mass` : the **parallelogram identity**
  `ρ_s(L+c)·ρ_s(L+c') = ∑_{a∈{0,1}ⁿ} A_a(c+c')·A_a(c−c')`;
* `GLattice.mass_pow_four_le` : `ρ_s(L+c)⁴ ≤ ρ_s(L+2c)·ρ_s(L)³` (Cauchy–Schwarz);
* `GLattice.mass_le_mass_zero` : **the shifted-coset bound `ρ_s(L+c) ≤ ρ_s(L)`** (sup argument,
  using L-periodicity and the covering radius for boundedness);
* `GLattice.rhoSum_two_mul_le` : **mass doubling `ρ_{2s}(L) ≤ 2ⁿ ρ_s(L)`**, via `L = ⋃ₐ (2L + a)`;
* `GLattice.massDoubling`, `GLattice.banaszczyk` : **Banaszczyk `ρ_s(L∖√n·s·B) ≤ 2⁻ⁿ ρ_s(L)`**;
* `GLattice.banaszczyk_coset` : the coset variant `ρ_s((L+c)∖√n·s·B) ≤ 2⁻ⁿ ρ_s(L)`.

This route avoids Fourier analysis on `L`; it does **not** prove the Poisson identity for `L`.
No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real

/-! ## Combinatorial reindexings of `ℤⁿ` -/

/-- A bit vector `a ∈ {0,1}ⁿ` as an integer vector. -/
def liftBit {n : ℕ} (a : Fin n → Fin 2) : Fin n → ℤ := fun i => ((a i : ℕ) : ℤ)

/-- `ℤⁿ ≃ {0,1}ⁿ × ℤⁿ`, `(a, p) ↦ 2p + a`. -/
def splitEquiv (n : ℕ) : (Fin n → Fin 2) × (Fin n → ℤ) ≃ (Fin n → ℤ) where
  toFun t := t.2 + t.2 + liftBit t.1
  invFun z := (fun i => ⟨(z i % 2).toNat, by omega⟩, fun i => z i / 2)
  left_inv t := by
    obtain ⟨a, p⟩ := t
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => ?_)
    · have := (a i).isLt
      simp only [Pi.add_apply, liftBit]
      omega
    · have := (a i).isLt
      simp only [Pi.add_apply, liftBit]
      omega
  right_inv z := by
    funext i
    simp only [Pi.add_apply, liftBit]
    omega

/-- `ℤⁿ × ℤⁿ ≃ {0,1}ⁿ × ℤⁿ × ℤⁿ`, `(a, p, q) ↦ (p + q + a, p − q)`; then
`x + y = 2p + a` and `x − y = 2q + a`. -/
def pairEquiv (n : ℕ) : (Fin n → Fin 2) × ((Fin n → ℤ) × (Fin n → ℤ)) ≃
    (Fin n → ℤ) × (Fin n → ℤ) where
  toFun t := (t.2.1 + t.2.2 + liftBit t.1, t.2.1 - t.2.2)
  invFun xy := (fun i => ⟨((xy.1 i - xy.2 i) % 2).toNat, by omega⟩,
    (fun i => xy.2 i + (xy.1 i - xy.2 i) / 2, fun i => (xy.1 i - xy.2 i) / 2))
  left_inv t := by
    obtain ⟨a, p, q⟩ := t
    refine Prod.ext (funext fun i => Fin.ext ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have := (a i).isLt
      simp only [Pi.add_apply, Pi.sub_apply, liftBit]
      omega
    · have := (a i).isLt
      simp only [Pi.add_apply, Pi.sub_apply, liftBit]
      omega
    · have := (a i).isLt
      simp only [Pi.add_apply, Pi.sub_apply, liftBit]
      omega
  right_inv xy := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [Pi.add_apply, liftBit]
      omega
    · simp only [Pi.sub_apply]
      omega

theorem card_bits (n : ℕ) : Fintype.card (Fin n → Fin 2) = 2 ^ n := by
  simp

/-! ## Gaussian algebra -/

theorem gaussianWeight_mul_parallelogram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℝ} (hs : s ≠ 0) (X Y : E) :
    gaussianWeight s ‖X‖ * gaussianWeight s ‖Y‖ =
      gaussianWeight (√2 * s) ‖X + Y‖ * gaussianWeight (√2 * s) ‖X - Y‖ := by
  have hp := parallelogram_law_with_norm ℝ X Y
  have h2 : (√2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  unfold gaussianWeight
  rw [← Real.exp_add, ← Real.exp_add, h2]
  congr 1
  field_simp
  linarith

/-- Pointwise Gaussian domination for a coercive enumeration `ψ`. -/
theorem gaussianWeight_shift_le {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {ψ : (Fin n → ℤ) → E} {κ : ℝ} (hκ : 0 < κ) (hψ : ∀ z, sqNorm z ≤ κ * ‖ψ z‖ ^ 2)
    {s : ℝ} (hs : s ≠ 0) (c : E) (z : Fin n → ℤ) :
    gaussianWeight s ‖ψ z + c‖ ≤
      Real.exp (π * ‖c‖ ^ 2 / s ^ 2) * thetaTerm (1 / (2 * s ^ 2 * κ)) z := by
  unfold gaussianWeight thetaTerm
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 : ‖ψ z‖ ≤ ‖ψ z + c‖ + ‖c‖ := by
    have := norm_sub_le (ψ z + c) c
    simpa using this
  have h2 : ‖ψ z‖ ^ 2 ≤ 2 * ‖ψ z + c‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    have := norm_nonneg (ψ z)
    nlinarith [sq_nonneg (‖ψ z + c‖ - ‖c‖), norm_nonneg (ψ z + c), norm_nonneg c]
  have key : sqNorm z / (2 * κ) ≤ ‖ψ z + c‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hψ z]
  have ht : 0 < π / s ^ 2 := by positivity
  have e1 : -π * ‖ψ z + c‖ ^ 2 / s ^ 2 = (π / s ^ 2) * (-‖ψ z + c‖ ^ 2) := by ring
  have e2 : π * ‖c‖ ^ 2 / s ^ 2 + -π * (1 / (2 * s ^ 2 * κ)) * sqNorm z =
      (π / s ^ 2) * (‖c‖ ^ 2 - sqNorm z / (2 * κ)) := by field_simp; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (by linarith) ht.le

theorem summable_gaussianWeight_shift {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {ψ : (Fin n → ℤ) → E} {κ : ℝ} (hκ : 0 < κ) (hψ : ∀ z, sqNorm z ≤ κ * ‖ψ z‖ ^ 2)
    {s : ℝ} (hs : s ≠ 0) (c : E) :
    Summable (fun z => gaussianWeight s ‖ψ z + c‖) :=
  Summable.of_nonneg_of_le (fun _ => (gaussianWeight_pos _ _).le)
    (gaussianWeight_shift_le hκ hψ hs c)
    ((thetaN_spec (by positivity) n).1.mul_left _)

/-! ## General lattices -/

/-- A lattice `L = φ(ℤⁿ)` in a real inner-product space, with coercivity constant `K`
(`‖z‖₂² ≤ K‖φ z‖²`, so `φ` is injective and `L` discrete) and covering radius `R`. -/
structure GLattice (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) where
  φ : (Fin n → ℤ) →+ E
  K : ℝ
  K_pos : 0 < K
  coercive : ∀ z, sqNorm z ≤ K * ‖φ z‖ ^ 2
  R : ℝ
  covering : ∀ c : E, ∃ y, ‖c + φ y‖ ≤ R

namespace GLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (L : GLattice E n)

/-- Coset mass `ρ_s(L + c) = ∑_{z∈ℤⁿ} exp(-π‖φ z + c‖²/s²)`. -/
noncomputable def mass (s : ℝ) (c : E) : ℝ := ∑' z, gaussianWeight s ‖L.φ z + c‖

/-- Lattice-point norms, for the `rhoSum`/`tailMass` API. -/
noncomputable def pts : (Fin n → ℤ) → ℝ := fun z => ‖L.φ z‖

theorem summable_mass {s : ℝ} (hs : s ≠ 0) (c : E) :
    Summable (fun z => gaussianWeight s ‖L.φ z + c‖) :=
  summable_gaussianWeight_shift L.K_pos L.coercive hs c

theorem mass_zero_eq (s : ℝ) : L.mass s 0 = rhoSum s L.pts := by
  simp [mass, rhoSum, pts]

theorem mass_nonneg (s : ℝ) (c : E) : 0 ≤ L.mass s c :=
  tsum_nonneg fun _ => (gaussianWeight_pos _ _).le

theorem one_le_mass_zero {s : ℝ} (hs : s ≠ 0) : 1 ≤ L.mass s 0 := by
  have h := (L.summable_mass hs 0).le_tsum 0 (fun j _ => (gaussianWeight_pos _ _).le)
  simpa [mass, gaussianWeight_zero] using h

/-- `L`-periodicity of the coset mass. -/
theorem mass_add_lattice (s : ℝ) (c : E) (y : Fin n → ℤ) :
    L.mass s (c + L.φ y) = L.mass s c := by
  unfold mass
  rw [← Equiv.tsum_eq (Equiv.addRight y) (fun z => gaussianWeight s ‖L.φ z + c‖)]
  congr 1; funext z
  simp only [Equiv.coe_addRight, map_add]
  congr 2; abel

/-- **Uniform bound** on all coset masses (periodicity + covering radius). -/
theorem mass_le_uniform {s : ℝ} (hs : s ≠ 0) (c : E) :
    L.mass s c ≤ Real.exp (π * L.R ^ 2 / s ^ 2) * thetaN n (1 / (2 * s ^ 2 * L.K)) := by
  obtain ⟨y, hy⟩ := L.covering c
  rw [← L.mass_add_lattice s c y, mass, thetaN, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun z => ?_) (L.summable_mass hs _)
    ((thetaN_spec (by have := L.K_pos; positivity) n).1.mul_left _)
  refine (gaussianWeight_shift_le L.K_pos L.coercive hs _ z).trans ?_
  gcongr
  exact (Real.exp_pos _).le

/-- Half-lattice coset sums `A_a(z) = ∑_p exp(-π‖φ(2p) + φ(a) + z‖²/(2s²))`. -/
noncomputable def half (s : ℝ) (a : Fin n → Fin 2) (z : E) : ℝ :=
  ∑' p, gaussianWeight (√2 * s) ‖L.φ (p + p) + (L.φ (liftBit a) + z)‖

theorem summable_half {s : ℝ} (hs : s ≠ 0) (a : Fin n → Fin 2) (z : E) :
    Summable (fun p => gaussianWeight (√2 * s) ‖L.φ (p + p) + (L.φ (liftBit a) + z)‖) := by
  refine summable_gaussianWeight_shift (ψ := fun p => L.φ (p + p)) L.K_pos (fun p => ?_)
    (by positivity) _
  have h := L.coercive p
  rw [map_add, ← two_smul ℝ (L.φ p), norm_smul] at *
  have := sq_nonneg ‖L.φ p‖
  have hK := L.K_pos
  norm_num
  nlinarith

/-- **Parallelogram identity** for coset masses. -/
theorem mass_mul_mass {s : ℝ} (hs : s ≠ 0) (c c' : E) :
    L.mass s c * L.mass s c' = ∑ a, L.half s a (c + c') * L.half s a (c - c') := by
  set F := fun x => gaussianWeight s ‖L.φ x + c‖ with hF
  set G := fun y => gaussianWeight s ‖L.φ y + c'‖ with hG
  have hFs : Summable F := L.summable_mass hs c
  have hGs : Summable G := L.summable_mass hs c'
  have hFG : Summable (fun xy : (Fin n → ℤ) × (Fin n → ℤ) => F xy.1 * G xy.2) :=
    hFs.mul_of_nonneg hGs (fun _ => (gaussianWeight_pos _ _).le)
      (fun _ => (gaussianWeight_pos _ _).le)
  set T := fun t : (Fin n → Fin 2) × ((Fin n → ℤ) × (Fin n → ℤ)) =>
    gaussianWeight (√2 * s) ‖L.φ (t.2.1 + t.2.1) + (L.φ (liftBit t.1) + (c + c'))‖ *
      gaussianWeight (√2 * s) ‖L.φ (t.2.2 + t.2.2) + (L.φ (liftBit t.1) + (c - c'))‖ with hT
  have hcomp : (fun xy : (Fin n → ℤ) × (Fin n → ℤ) => F xy.1 * G xy.2) ∘ pairEquiv n = T := by
    funext t
    obtain ⟨a, p, q⟩ := t
    simp only [Function.comp, hF, hG, hT, pairEquiv, Equiv.coe_fn_mk]
    rw [gaussianWeight_mul_parallelogram hs]
    congr 3
    · simp only [map_add, map_sub]; abel
    · simp only [map_add, map_sub]; abel
  have hTs : Summable T := hcomp ▸ (pairEquiv n).summable_iff.mpr hFG
  rw [mass, mass, hFs.tsum_mul_tsum hGs hFG, ← Equiv.tsum_eq (pairEquiv n)]
  change ∑' t, ((fun xy : (Fin n → ℤ) × (Fin n → ℤ) => F xy.1 * G xy.2) ∘ pairEquiv n) t = _
  rw [hcomp, hTs.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [half, half, (L.summable_half hs a _).tsum_mul_tsum (L.summable_half hs a _)
    (hTs.prod_factor a)]

theorem mass_mul_self_eq_sum_sq {s : ℝ} (hs : s ≠ 0) (z : E) :
    L.mass s z * L.mass s 0 = ∑ a, L.half s a z ^ 2 := by
  rw [L.mass_mul_mass hs z 0]
  simp [sq]

/-- **Cauchy–Schwarz step:** `ρ_s(L+c)⁴ ≤ ρ_s(L+2c)·ρ_s(L)³`. -/
theorem mass_pow_four_le {s : ℝ} (hs : s ≠ 0) (c : E) :
    L.mass s c ^ 4 ≤ L.mass s (c + c) * L.mass s 0 ^ 3 := by
  have h1 : L.mass s c * L.mass s c = ∑ a, L.half s a (c + c) * L.half s a 0 := by
    rw [L.mass_mul_mass hs c c, sub_self]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => L.half s a (c + c)) (fun a => L.half s a 0)
  rw [← h1, ← L.mass_mul_self_eq_sum_sq hs, ← L.mass_mul_self_eq_sum_sq hs] at hcs
  calc L.mass s c ^ 4 = (L.mass s c * L.mass s c) ^ 2 := by ring
    _ ≤ _ := hcs
    _ = _ := by ring

/-- **The shifted-coset bound `ρ_s(L + c) ≤ ρ_s(L)`**, for every shift `c`. -/
theorem mass_le_mass_zero {s : ℝ} (hs : s ≠ 0) (c : E) : L.mass s c ≤ L.mass s 0 := by
  set m := L.mass s 0
  have hm : 0 < m := lt_of_lt_of_le one_pos (L.one_le_mass_zero hs)
  set S := Set.range (L.mass s)
  have hbdd : BddAbove S := ⟨_, by rintro _ ⟨c, rfl⟩; exact L.mass_le_uniform hs c⟩
  have hne : S.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  set M := sSup S
  have hle : ∀ c, L.mass s c ≤ M := fun c => le_csSup hbdd ⟨c, rfl⟩
  by_contra hlt
  push Not at hlt
  have hmM : m < M := lt_of_lt_of_le hlt (hle c)
  set d := M - m
  have hd : 0 < d := by simp [d]; linarith
  have hq : m + d / 2 < M := by simp [d]; linarith
  obtain ⟨_, ⟨c₁, rfl⟩, hc₁⟩ := exists_lt_of_lt_csSup hne hq
  have h4 := L.mass_pow_four_le hs c₁
  have hupper : L.mass s c₁ ^ 4 ≤ M * m ^ 3 :=
    h4.trans (mul_le_mul_of_nonneg_right (hle _) (by positivity))
  have hlower : (m + d / 2) ^ 4 < L.mass s c₁ ^ 4 :=
    pow_lt_pow_left₀ hc₁ (by positivity) (by norm_num)
  have hexp : M * m ^ 3 < (m + d / 2) ^ 4 := by
    have hM : M = m + d := by simp [d]
    rw [hM]
    have : (m + d / 2) ^ 4 - (m + d) * m ^ 3 =
        m ^ 3 * d + 6 * m ^ 2 * (d / 2) ^ 2 + 4 * m * (d / 2) ^ 3 + (d / 2) ^ 4 := by ring
    have : 0 < m ^ 3 * d + 6 * m ^ 2 * (d / 2) ^ 2 + 4 * m * (d / 2) ^ 3 + (d / 2) ^ 4 := by
      positivity
    linarith
  linarith

/-- **Mass doubling `ρ_{2s}(L) ≤ 2ⁿ ρ_s(L)`** for every lattice `L`. -/
theorem rhoSum_two_mul_le {s : ℝ} (hs : s ≠ 0) :
    rhoSum (2 * s) L.pts ≤ 2 ^ n * rhoSum s L.pts := by
  have h2s : (2 * s) ≠ 0 := by positivity
  have hsum : Summable (fun z => gaussianWeight (2 * s) (L.pts z)) := by
    simpa [pts] using L.summable_mass h2s 0
  have hpt : ∀ t : (Fin n → Fin 2) × (Fin n → ℤ),
      gaussianWeight (2 * s) (L.pts (splitEquiv n t)) =
        gaussianWeight s ‖L.φ t.2 + (1 / 2 : ℝ) • L.φ (liftBit t.1)‖ := by
    rintro ⟨a, p⟩
    have hv : L.φ p + (1 / 2 : ℝ) • L.φ (liftBit a) =
        (1 / 2 : ℝ) • L.φ (p + p + liftBit a) := by
      simp only [map_add, smul_add]
      rw [← add_smul]; norm_num
    rw [hv, norm_smul, pts, gaussianWeight, gaussianWeight]
    simp only [splitEquiv, Equiv.coe_fn_mk]
    congr 1
    norm_num
    field_simp
  have hTs : Summable (fun t => gaussianWeight (2 * s) (L.pts (splitEquiv n t))) :=
    (splitEquiv n).summable_iff.mpr hsum
  calc rhoSum (2 * s) L.pts
      = ∑' t, gaussianWeight (2 * s) (L.pts (splitEquiv n t)) := by
        rw [rhoSum]
        exact (Equiv.tsum_eq (splitEquiv n) (fun z => gaussianWeight (2 * s) (L.pts z))).symm
    _ = ∑ a, L.mass s ((1 / 2 : ℝ) • L.φ (liftBit a)) := by
        rw [hTs.tsum_prod, tsum_fintype]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mass]; congr 1; funext p; exact hpt (a, p)
    _ ≤ ∑ _a : Fin n → Fin 2, L.mass s 0 :=
        Finset.sum_le_sum fun a _ => L.mass_le_mass_zero hs _
    _ = 2 ^ n * rhoSum s L.pts := by
        rw [Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul, mass_zero_eq]
        push_cast; ring

/-- `MassDoubling` holds for every lattice — the former residue, now a theorem. -/
theorem massDoubling {s : ℝ} (hs : s ≠ 0) : MassDoubling n s L.pts :=
  ⟨by simpa [pts] using L.summable_mass (by positivity : 2 * s ≠ 0) 0, L.rhoSum_two_mul_le hs⟩

/-- **Banaszczyk's lemma for a general lattice (hypothesis-free):**
`ρ_s(L ∖ √n·s·B) ≤ 2⁻ⁿ ρ_s(L)`. -/
theorem banaszczyk {s : ℝ} (hs : 0 < s) :
    tailMass n s L.pts ≤ (1 / 2) ^ n * rhoSum s L.pts :=
  banaszczyk_of_doubling hs (by simpa [pts] using L.summable_mass hs.ne' 0) (L.massDoubling hs.ne')

/-- **Coset variant:** `ρ_s((L + c) ∖ √n·s·B) ≤ 2⁻ⁿ ρ_s(L)`. -/
theorem banaszczyk_coset {s : ℝ} (hs : 0 < s) (c : E) :
    tailMass n s (fun z => ‖L.φ z + c‖) ≤ (1 / 2) ^ n * rhoSum s L.pts := by
  have hsum := L.summable_mass hs.ne' c
  have hsum2 := L.summable_mass (by positivity : 2 * s ≠ 0) c
  have hterm : ∀ z, (farSet n s (fun z => ‖L.φ z + c‖)).indicator
      (fun z => gaussianWeight s ‖L.φ z + c‖) z ≤
      Real.exp (-3 * π / 4) ^ n * gaussianWeight (2 * s) ‖L.φ z + c‖ := by
    intro z
    by_cases hz : z ∈ farSet n s (fun z => ‖L.φ z + c‖)
    · rw [Set.indicator_of_mem hz]; exact gaussianWeight_le_of_far hs hz
    · rw [Set.indicator_of_notMem hz]
      exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (gaussianWeight_pos _ _).le
  calc tailMass n s (fun z => ‖L.φ z + c‖)
      ≤ ∑' z, Real.exp (-3 * π / 4) ^ n * gaussianWeight (2 * s) ‖L.φ z + c‖ :=
        Summable.tsum_le_tsum hterm (hsum.indicator _) (hsum2.mul_left _)
    _ = Real.exp (-3 * π / 4) ^ n * L.mass (2 * s) c := by rw [tsum_mul_left]; rfl
    _ ≤ Real.exp (-3 * π / 4) ^ n * L.mass (2 * s) 0 := by
        gcongr; exact L.mass_le_mass_zero (by positivity) c
    _ ≤ Real.exp (-3 * π / 4) ^ n * (2 ^ n * rhoSum s L.pts) := by
        gcongr; rw [mass_zero_eq]; exact L.rhoSum_two_mul_le hs.ne'
    _ = (2 * Real.exp (-3 * π / 4)) ^ n * rhoSum s L.pts := by rw [mul_pow]; ring
    _ ≤ (1 / 2) ^ n * rhoSum s L.pts := by
        gcongr
        · exact rhoSum_nonneg _ _
        · exact two_mul_exp_neg_three_pi_div_four_le

end GLattice


/-! ## `L = B·ℤⁿ` for an invertible linear map `B` of `ℝⁿ` -/

/-- An integer vector as a point of Euclidean `ℝⁿ`. -/
noncomputable def intVec {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

theorem intVec_add {n : ℕ} (z w : Fin n → ℤ) : intVec (z + w) = intVec z + intVec w := by
  unfold intVec; rw [← WithLp.toLp_add]; congr 1; funext i; simp

theorem intVec_zero {n : ℕ} : intVec (0 : Fin n → ℤ) = 0 := by
  unfold intVec; rw [← WithLp.toLp_zero]; congr 1; funext i; simp

theorem norm_intVec_sq {n : ℕ} (z : Fin n → ℤ) : ‖intVec z‖ ^ 2 = sqNorm z := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [intVec, sqNorm]

namespace GLattice

/-- **Every `L = B·ℤⁿ` (`B` invertible) is a `GLattice`**, with `K = ‖B⁻¹‖² + 1` and
`R = ‖B‖·√n`, both proved. -/
noncomputable def ofEquiv {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    GLattice (EuclideanSpace ℝ (Fin n)) n where
  φ :=
    { toFun := fun z => B (intVec z)
      map_zero' := by rw [intVec_zero, map_zero]
      map_add' := fun z w => by rw [intVec_add, map_add] }
  K := ‖(B.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ 2 + 1
  K_pos := by positivity
  coercive z := by
    set S := ‖(B.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
    have h := (B.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm
      (B (intVec z))
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
    have h2 : ‖intVec z‖ ^ 2 ≤ (S * ‖B (intVec z)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    show sqNorm z ≤ (S ^ 2 + 1) * ‖B (intVec z)‖ ^ 2
    rw [← norm_intVec_sq]
    nlinarith [sq_nonneg ‖B (intVec z)‖]
  R := ‖(B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * √(n : ℝ)
  covering c := by
    set t := B.symm c
    refine ⟨fun i => -⌊t.ofLp i⌋, ?_⟩
    set u := t + intVec (fun i => -⌊t.ofLp i⌋)
    have hcu : c + B (intVec (fun i => -⌊t.ofLp i⌋)) = B u := by
      rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
    show ‖c + B (intVec (fun i => -⌊t.ofLp i⌋))‖ ≤ _
    rw [hcu]
    have hB := (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm u
    simp only [ContinuousLinearEquiv.coe_coe] at hB
    refine hB.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    have hi : ∀ i, ‖u.ofLp i‖ ^ 2 ≤ 1 := by
      intro i
      have hu : u.ofLp i = Int.fract (t.ofLp i) := by
        simp [u, intVec, Int.fract, sub_eq_add_neg]
      rw [hu, Real.norm_eq_abs, sq_abs]
      have h0 := Int.fract_nonneg (t.ofLp i)
      have h1 := Int.fract_lt_one (t.ofLp i)
      nlinarith
    calc ∑ i, ‖u.ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hi i
      _ = n := by simp

end GLattice

/-- **Banaszczyk for `L = B·ℤⁿ`, hypothesis-free:**
`ρ_s(Bℤⁿ ∖ √n·s·B₂) ≤ 2⁻ⁿ ρ_s(Bℤⁿ)` for every invertible `B` and every `s > 0`. -/
theorem banaszczyk_BZn {n : ℕ} (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : ℝ} (hs : 0 < s) :
    tailMass n s (fun z => ‖B (intVec z)‖) ≤ (1 / 2) ^ n * rhoSum s (fun z => ‖B (intVec z)‖) :=
  (GLattice.ofEquiv B).banaszczyk hs

/-- **Shifted-coset bound for `L = B·ℤⁿ`:** `ρ_s(Bℤⁿ + c) ≤ ρ_s(Bℤⁿ)`. -/
theorem mass_coset_le_BZn {n : ℕ} (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : ℝ} (hs : s ≠ 0) (c : EuclideanSpace ℝ (Fin n)) :
    ∑' z, gaussianWeight s ‖B (intVec z) + c‖ ≤ ∑' z, gaussianWeight s ‖B (intVec z)‖ := by
  have h := (GLattice.ofEquiv B).mass_le_mass_zero hs c
  simpa [GLattice.mass, GLattice.ofEquiv] using h

/-- **Mass doubling for `L = B·ℤⁿ`:** `ρ_{2s}(Bℤⁿ) ≤ 2ⁿ ρ_s(Bℤⁿ)`. -/
theorem massDoubling_BZn {n : ℕ} (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : ℝ} (hs : s ≠ 0) : MassDoubling n s (fun z => ‖B (intVec z)‖) :=
  (GLattice.ofEquiv B).massDoubling hs

end QWEEG
