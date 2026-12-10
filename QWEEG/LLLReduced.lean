module

public import Mathlib

/-!
# LLL-reduced bases: Gram–Schmidt facts and the approximation bound

Layer (b) of Item 2 step 2, part 1 (abstract, over any real inner product space `E`).

* `gsMu b j i = ⟪b*_i, b_j⟫ / ‖b*_i‖²` (Mathlib's `gramSchmidt` gives `b*`).
* `gs_expand`: `b_j = b*_j + ∑_{i<j} μ_{ji} b*_i`; `norm_sq_eq_gs`: Pythagoras.
* `gs_le_norm_of_coeff`: a lattice vector whose top nonzero coefficient sits at `k` has norm
  `≥ ‖b*_k‖`.
* `SizeReduced`, `Lovasz` (`δ = 3/4`), `Siegel` (`‖b*_i‖² ≤ 2‖b*_{i+1}‖²`).
* `lll_norm_le`: size-reduced + Siegel ⇒ `‖b_j‖² ≤ 2^k‖b*_k‖²` for `j ≤ k`.
* **`lll_approx`**: for `n` `ℤ`-independent lattice vectors of norm `≤ μ`, every `b_j` with
  `j < n` has `‖b_j‖² ≤ 2^{d−1} μ²`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open InnerProductSpace Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-- Gram–Schmidt vectors `b*`. -/
noncomputable abbrev gso (b : Fin d → E) : Fin d → E := gramSchmidt ℝ b

/-- Gram–Schmidt coefficients `μ_{ji} = ⟪b*_i, b_j⟫ / ‖b*_i‖²`. -/
noncomputable def gsMu (b : Fin d → E) (j i : Fin d) : ℝ :=
  inner ℝ (gso b i) (b j) / ‖gso b i‖ ^ 2

theorem gs_expand (b : Fin d → E) (j : Fin d) :
    b j = gso b j + ∑ i ∈ Iio j, gsMu b j i • gso b i := by
  have := gramSchmidt_def'' ℝ b j
  simpa [gsMu] using this

theorem gso_orth (b : Fin d → E) {i k : Fin d} (h : i ≠ k) : inner ℝ (gso b i) (gso b k) = 0 :=
  gramSchmidt_orthogonal ℝ b h

/-- Pythagoras for a pairwise orthogonal family. -/
theorem norm_sq_sum_orth {ι : Type*} (s : Finset ι) (u : ι → E) (c : ι → ℝ)
    (h : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → inner ℝ (u i) (u k) = 0) :
    ‖∑ i ∈ s, c i • u i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 * ‖u i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum, sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; ring
  · intro k hk hki
    rw [inner_smul_left, inner_smul_right, h i hi k hk (Ne.symm hki)]; simp
  · intro hi'; exact absurd hi hi'

/-- **Pythagoras for `b_j`:** `‖b_j‖² = ‖b*_j‖² + ∑_{i<j} μ_{ji}²‖b*_i‖²`. -/
theorem norm_sq_eq_gs (b : Fin d → E) (j : Fin d) :
    ‖b j‖ ^ 2 = ‖gso b j‖ ^ 2 + ∑ i ∈ Iio j, gsMu b j i ^ 2 * ‖gso b i‖ ^ 2 := by
  classical
  set c : Fin d → ℝ := fun i => if i = j then 1 else gsMu b j i with hc
  have hb : b j = ∑ i ∈ Iic j, c i • gso b i := by
    rw [← insert_Iio, sum_insert (by simp), gs_expand b j]
    simp only [hc, ↓reduceIte, one_smul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp [ne_of_lt (mem_Iio.mp hi)]
  rw [hb, norm_sq_sum_orth _ _ _ (fun i _ k _ h => gso_orth b h), ← insert_Iio,
    sum_insert (by simp)]
  simp only [hc, ↓reduceIte, one_pow, one_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp [ne_of_lt (mem_Iio.mp hi)]

theorem inner_b_gso_lt (b : Fin d → E) {i k : Fin d} (h : i < k) :
    inner ℝ (b i) (gso b k) = 0 := by
  rw [real_inner_comm]; exact gramSchmidt_inv_triangular ℝ b h

theorem inner_b_gso_self (b : Fin d → E) (k : Fin d) :
    inner ℝ (b k) (gso b k) = ‖gso b k‖ ^ 2 := by
  conv_lhs => rw [gs_expand b k]
  rw [inner_add_left, sum_inner, real_inner_self_eq_norm_sq]
  rw [sum_eq_zero, add_zero]
  intro i hi
  rw [inner_smul_left, gso_orth b (ne_of_lt (mem_Iio.mp hi))]; simp

/-- **Lower bound for lattice vectors.** If `x = ∑ cᵢ bᵢ` with integer `c`, `c_k ≠ 0` and
`cᵢ = 0` for `i > k`, then `‖b*_k‖ ≤ ‖x‖`. -/
theorem gs_le_norm_of_coeff (b : Fin d → E) (c : Fin d → ℤ) {k : Fin d} (hk : c k ≠ 0)
    (htop : ∀ i, k < i → c i = 0) : ‖gso b k‖ ≤ ‖∑ i, (c i : ℝ) • b i‖ := by
  set x := ∑ i, (c i : ℝ) • b i
  have hx : inner ℝ x (gso b k) = (c k : ℝ) * ‖gso b k‖ ^ 2 := by
    simp only [x, sum_inner, inner_smul_left]
    rw [sum_eq_single k]
    · rw [inner_b_gso_self]; simp
    · intro i _ hik
      rcases lt_or_gt_of_ne hik with h | h
      · rw [inner_b_gso_lt b h]; simp
      · rw [htop i h]; simp
    · simp
  have hc1 : (1 : ℝ) ≤ |(c k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hcs := abs_real_inner_le_norm x (gso b k)
  rw [hx, abs_mul, abs_of_nonneg (sq_nonneg ‖gso b k‖)] at hcs
  rcases (norm_nonneg (gso b k)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · have : ‖gso b k‖ ^ 2 ≤ ‖x‖ * ‖gso b k‖ := by nlinarith
    nlinarith

/-! ## Reduction conditions -/

/-- Size reduction: `|μ_{ji}| ≤ 1/2` for `i < j`. -/
def SizeReduced (b : Fin d → E) : Prop := ∀ i j : Fin d, i < j → |gsMu b j i| ≤ 1 / 2

/-- Lovász condition with `δ = 3/4`: `¾‖b*_i‖² ≤ ‖b*_{i+1}‖² + μ_{i+1,i}²‖b*_i‖²`. -/
def Lovasz (b : Fin d → E) : Prop :=
  ∀ i j : Fin d, (j : ℕ) = i + 1 → 3 / 4 * ‖gso b i‖ ^ 2 ≤ ‖gso b j‖ ^ 2 + gsMu b j i ^ 2 * ‖gso b i‖ ^ 2

/-- Siegel condition: `‖b*_i‖² ≤ 2‖b*_{i+1}‖²`. -/
def Siegel (b : Fin d → E) : Prop :=
  ∀ i j : Fin d, (j : ℕ) = i + 1 → ‖gso b i‖ ^ 2 ≤ 2 * ‖gso b j‖ ^ 2

/-- An LLL-reduced basis (`δ = 3/4`). -/
def LLLReduced (b : Fin d → E) : Prop := SizeReduced b ∧ Lovasz b

theorem siegel_of_lll {b : Fin d → E} (h : LLLReduced b) : Siegel b := by
  intro i j hij
  have hlt : i < j := by rw [Fin.lt_def]; omega
  have hμ := h.1 i j hlt
  have hμ2 : gsMu b j i ^ 2 ≤ 1 / 4 := by
    have : |gsMu b j i| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμ 2
    rw [sq_abs] at this; linarith
  have hL := h.2 i j hij
  have : gsMu b j i ^ 2 * ‖gso b i‖ ^ 2 ≤ 1 / 4 * ‖gso b i‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hμ2 (sq_nonneg _)
  linarith

theorem siegel_chain {b : Fin d → E} (hS : Siegel b) :
    ∀ t : ℕ, ∀ i k : Fin d, (k : ℕ) = i + t → ‖gso b i‖ ^ 2 ≤ 2 ^ t * ‖gso b k‖ ^ 2 := by
  intro t
  induction t with
  | zero =>
    intro i k h
    have : i = k := Fin.ext (by omega)
    subst this; simp
  | succ t ih =>
    intro i k h
    have hj : (i : ℕ) + 1 < d := by omega
    set j : Fin d := ⟨i + 1, hj⟩
    have h1 := hS i j rfl
    have h2 := ih j k (by simp only [j]; omega)
    calc ‖gso b i‖ ^ 2 ≤ 2 * ‖gso b j‖ ^ 2 := h1
      _ ≤ 2 * (2 ^ t * ‖gso b k‖ ^ 2) := by gcongr
      _ = 2 ^ (t + 1) * ‖gso b k‖ ^ 2 := by ring

theorem sum_two_pow_sub (J : ℕ) : ∑ m ∈ range J, (2 : ℝ) ^ (J - m) = 2 ^ (J + 1) - 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have e : ∑ m ∈ range J, (2 : ℝ) ^ (J + 1 - m) = 2 * ∑ m ∈ range J, (2 : ℝ) ^ (J - m) := by
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have : J + 1 - m = (J - m) + 1 := by have := mem_range.mp hm; omega
      rw [this, pow_succ]; ring
    rw [e, ih, show J + 1 - J = 1 by omega]
    ring

theorem sum_Iio_two_pow (j : Fin d) :
    ∑ i ∈ Iio j, (2 : ℝ) ^ ((j : ℕ) - (i : ℕ)) = 2 ^ ((j : ℕ) + 1) - 2 := by
  have := sum_map (Iio j) Fin.valEmbedding (fun m : ℕ => (2 : ℝ) ^ ((j : ℕ) - m))
  rw [Fin.map_valEmbedding_Iio] at this
  simp only [Fin.valEmbedding_apply] at this
  rw [← this, ← sum_two_pow_sub]
  congr 1
  ext m; simp

/-- **Size-reduced + Siegel ⇒ `‖b_j‖² ≤ 2^j‖b*_j‖²`.** -/
theorem lll_norm_le_self {b : Fin d → E} (hR : SizeReduced b) (hS : Siegel b) (j : Fin d) :
    ‖b j‖ ^ 2 ≤ 2 ^ (j : ℕ) * ‖gso b j‖ ^ 2 := by
  rw [norm_sq_eq_gs]
  have hterm : ∀ i ∈ Iio j, gsMu b j i ^ 2 * ‖gso b i‖ ^ 2 ≤
      1 / 4 * (2 ^ ((j : ℕ) - (i : ℕ)) * ‖gso b j‖ ^ 2) := by
    intro i hi
    have hij := mem_Iio.mp hi
    have hμ := hR i j hij
    have hμ2 : gsMu b j i ^ 2 ≤ 1 / 4 := by
      have : |gsMu b j i| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμ 2
      rw [sq_abs] at this; linarith
    have hc := siegel_chain hS ((j : ℕ) - i) i j (by rw [Fin.lt_def] at hij; omega)
    exact mul_le_mul hμ2 hc (sq_nonneg _) (by norm_num)
  have hsum := sum_le_sum hterm
  rw [← mul_sum, ← sum_mul, sum_Iio_two_pow] at hsum
  have h1 : (1 : ℝ) ≤ 2 ^ (j : ℕ) := one_le_pow₀ (by norm_num)
  have h0 := sq_nonneg ‖gso b j‖
  have : ‖gso b j‖ ^ 2 + 1 / 4 * ((2 ^ ((j : ℕ) + 1) - 2) * ‖gso b j‖ ^ 2) ≤
      2 ^ (j : ℕ) * ‖gso b j‖ ^ 2 := by
    rw [pow_succ (2 : ℝ) (j : ℕ)]; nlinarith [mul_le_mul_of_nonneg_right h1 h0]
  linarith

/-- `‖b_j‖² ≤ 2^k‖b*_k‖²` for `j ≤ k`. -/
theorem lll_norm_le {b : Fin d → E} (hR : SizeReduced b) (hS : Siegel b) {j k : Fin d}
    (hjk : j ≤ k) : ‖b j‖ ^ 2 ≤ 2 ^ (k : ℕ) * ‖gso b k‖ ^ 2 := by
  have h1 := lll_norm_le_self hR hS j
  have h2 := siegel_chain hS ((k : ℕ) - j) j k (by rw [Fin.le_def] at hjk; omega)
  calc ‖b j‖ ^ 2 ≤ 2 ^ (j : ℕ) * ‖gso b j‖ ^ 2 := h1
    _ ≤ 2 ^ (j : ℕ) * (2 ^ ((k : ℕ) - j) * ‖gso b k‖ ^ 2) := by gcongr
    _ = 2 ^ (k : ℕ) * ‖gso b k‖ ^ 2 := by
        rw [← mul_assoc, ← pow_add, show (j : ℕ) + ((k : ℕ) - j) = k by
          rw [Fin.le_def] at hjk; omega]

/-! ## The approximation bound -/

/-- Extension by zero `ℤ^{n'} → ℤ^d` (`n' ≤ d`). -/
def extZero (n' : ℕ) : (Fin n' → ℤ) →ₗ[ℤ] (Fin d → ℤ) where
  toFun y l := if hl : (l : ℕ) < n' then y ⟨l, hl⟩ else 0
  map_add' y y' := by funext l; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c y := by funext l; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- **Rank count:** `n` independent integer vectors are not all supported on the first `n − 1`
coordinates. -/
theorem exists_coeff_high {n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (C : Fin n → Fin d → ℤ)
    (hC : LinearIndependent ℤ C) : ∃ (i : Fin n) (l : Fin d), n - 1 ≤ (l : ℕ) ∧ C i l ≠ 0 := by
  by_contra hne
  push Not at hne
  have hle : n - 1 ≤ d := by omega
  set g : (Fin d → ℤ) →ₗ[ℤ] (Fin (n - 1) → ℤ) := LinearMap.funLeft ℤ ℤ (Fin.castLE hle)
  have hcomp : (extZero (d := d) (n - 1)) ∘ (g ∘ C) = C := by
    funext i l
    simp only [Function.comp_apply, extZero, LinearMap.coe_mk, AddHom.coe_mk, g,
      LinearMap.funLeft_apply]
    split_ifs with hl
    · rfl
    · exact (hne i l (by omega)).symm
  have hind : LinearIndependent ℤ (g ∘ C) := by
    rw [← hcomp] at hC; exact LinearIndependent.of_comp _ hC
  have := hind.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at this
  omega

/-- **LLL approximation bound.** Let `b` be size-reduced and Siegel (e.g. LLL-reduced), and let
`f_i = ∑_l C_{il} b_l` (`i < n`) be lattice vectors with `ℤ`-independent coefficient vectors and
`‖f_i‖ ≤ μ`. Then `‖b_j‖² ≤ 2^{d−1} μ²` for every `j < n`. -/
theorem lll_approx {b : Fin d → E} (hR : SizeReduced b) (hS : Siegel b) {n : ℕ} (hnd : n ≤ d)
    (C : Fin n → Fin d → ℤ) (hC : LinearIndependent ℤ C) (μ : ℝ)
    (hf : ∀ i, ‖∑ l, (C i l : ℝ) • b l‖ ≤ μ) (j : Fin d) (hj : (j : ℕ) < n) :
    ‖b j‖ ^ 2 ≤ 2 ^ (d - 1) * μ ^ 2 := by
  classical
  obtain ⟨i, l, hl, hCl⟩ := exists_coeff_high (by omega) hnd C hC
  set F := univ.filter fun l' => C i l' ≠ 0
  have hF : F.Nonempty := ⟨l, by simp [F, hCl]⟩
  set top := F.max' hF
  have htopmem : C i top ≠ 0 := (mem_filter.mp (F.max'_mem hF)).2
  have htop : ∀ l', top < l' → C i l' = 0 := by
    intro l' hl'
    by_contra hne
    have : l' ≤ top := F.le_max' l' (by simp [F, hne])
    exact absurd hl' (not_lt.mpr this)
  have hltop : l ≤ top := F.le_max' l (by simp [F, hCl])
  have hjtop : j ≤ top := by rw [Fin.le_def] at hltop ⊢; omega
  have hgs := gs_le_norm_of_coeff b (C i) htopmem htop
  have hμ : ‖gso b top‖ ≤ μ := hgs.trans (hf i)
  have hμ2 : ‖gso b top‖ ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ 2
  have h1 := lll_norm_le hR hS hjtop
  have h2 : (2 : ℝ) ^ (top : ℕ) ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc ‖b j‖ ^ 2 ≤ 2 ^ (top : ℕ) * ‖gso b top‖ ^ 2 := h1
    _ ≤ 2 ^ (d - 1) * μ ^ 2 := mul_le_mul h2 hμ2 (sq_nonneg _) (by positivity)

end QWEEG
