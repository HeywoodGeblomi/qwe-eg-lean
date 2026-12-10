module

public import QWEEG.LLLReduced

/-!
# Existence of LLL-reduced bases

Layer (b) of Item 2 step 2, part 2.

* `gso_unique`, `gso_congr`, `gso_tri`: Gram–Schmidt vectors are determined by the prefix spans;
  unimodular triangular changes (size reduction) leave them unchanged.
* `gso_swap_*`: the swap of `b_k, b_{k+1}` changes `b*` only at `k, k+1`, with
  `‖b*'_k‖² = ‖b*_{k+1}‖² + μ²‖b*_k‖²` and `‖b*'_{k+1}‖² ≤ ‖b*_k‖²`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open InnerProductSpace Finset Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-! ## Uniqueness of Gram–Schmidt vectors -/

theorem gso_sub_mem (b : Fin d → E) (j : Fin d) :
    gso b j - b j ∈ span ℝ (b '' Set.Iio j) := by
  rw [← span_gramSchmidt_Iio ℝ b j]
  have h := gs_expand b j
  have : gso b j - b j = -∑ i ∈ Iio j, gsMu b j i • gso b i := by
    rw [h]; abel
  rw [this]
  refine neg_mem (sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, ?_, rfl⟩))
  exact Set.mem_Iio.mpr (mem_Iio.mp hi)

theorem inner_orth_span {b : Fin d → E} {j : Fin d} {u : E} (h : ∀ i, i < j → inner ℝ u (b i) = 0)
    {x : E} (hx : x ∈ span ℝ (b '' Set.Iio j)) : inner ℝ u x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact h i hi
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul r y _ hy => rw [inner_smul_right, hy, mul_zero]

theorem inner_gso_span (b : Fin d → E) (j : Fin d) {x : E} (hx : x ∈ span ℝ (b '' Set.Iio j)) :
    inner ℝ (gso b j) x = 0 :=
  inner_orth_span (fun _ hi => gramSchmidt_inv_triangular ℝ b hi) hx

/-- **Uniqueness:** `u = b*_j` iff `u − b_j ∈ span(b_{<j})` and `u ⟂ b_{<j}`. -/
theorem gso_unique (b : Fin d → E) (j : Fin d) (u : E) (h1 : u - b j ∈ span ℝ (b '' Set.Iio j))
    (h2 : ∀ i, i < j → inner ℝ u (b i) = 0) : u = gso b j := by
  set w := u - gso b j
  have hw : w ∈ span ℝ (b '' Set.Iio j) := by
    have : w = (u - b j) - (gso b j - b j) := by simp only [w]; abel
    rw [this]; exact sub_mem h1 (gso_sub_mem b j)
  have h0 : inner ℝ w w = 0 := by
    simp only [w, inner_sub_left]
    rw [inner_orth_span h2 hw, inner_gso_span b j hw, sub_zero]
  have := inner_self_eq_zero.mp h0
  exact sub_eq_zero.mp this

theorem gso_congr (b b' : Fin d → E) (j : Fin d)
    (hspan : span ℝ (b' '' Set.Iio j) = span ℝ (b '' Set.Iio j))
    (hj : b' j - b j ∈ span ℝ (b '' Set.Iio j)) : gso b' j = gso b j := by
  symm
  apply gso_unique b' j
  · rw [hspan]
    have : gso b j - b' j = (gso b j - b j) - (b' j - b j) := by abel
    rw [this]; exact sub_mem (gso_sub_mem b j) hj
  · intro i hi
    apply inner_gso_span b j
    rw [← hspan]; exact subset_span ⟨i, hi, rfl⟩

theorem span_eq_of_tri (b b' : Fin d → E) (h : ∀ i, b' i - b i ∈ span ℝ (b '' Set.Iio i)) :
    ∀ j, span ℝ (b' '' Set.Iio j) = span ℝ (b '' Set.Iio j) := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i < j := hi
    have e : b' i = b i + (b' i - b i) := by abel
    rw [e]
    refine add_mem (subset_span ⟨i, hi, rfl⟩) ?_
    exact span_mono (Set.image_mono (Set.Iio_subset_Iio hi'.le)) (h i)
  · rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i < j := hi
    have e : b i = b' i - (b' i - b i) := by abel
    rw [e]
    refine sub_mem (subset_span ⟨i, hi, rfl⟩) ?_
    have := h i
    rw [← ih i hi'] at this
    exact span_mono (Set.image_mono (Set.Iio_subset_Iio hi'.le)) this

/-- **Size reduction preserves `b*`.** -/
theorem gso_tri (b b' : Fin d → E) (h : ∀ i, b' i - b i ∈ span ℝ (b '' Set.Iio i)) :
    gso b' = gso b := by
  funext j
  exact gso_congr b b' j (span_eq_of_tri b b' h j) (h j)

/-! ## The swap step -/

section swap

variable (b : Fin d → E) {k k1 : Fin d} (hk : (k1 : ℕ) = k + 1)

include hk

theorem image_swap_Iio_le {i : Fin d} (hi : i ≤ k) :
    (b ∘ Equiv.swap k k1) '' Set.Iio i = b '' Set.Iio i := by
  have hne : ∀ l : Fin d, l < i → l ≠ k ∧ l ≠ k1 := fun l hl => by
    rw [Fin.lt_def] at hl; rw [Fin.le_def] at hi
    exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, by simp [Equiv.swap_apply_of_ne_of_ne (hne l hl).1 (hne l hl).2]⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, by simp [Equiv.swap_apply_of_ne_of_ne (hne l hl).1 (hne l hl).2]⟩

theorem image_swap_Iio_gt {i : Fin d} (hi : k1 < i) :
    (b ∘ Equiv.swap k k1) '' Set.Iio i = b '' Set.Iio i := by
  have hlt : ∀ l : Fin d, l < i → Equiv.swap k k1 l < i := fun l hl => by
    rcases eq_or_ne l k with h | h
    · subst h; rw [Equiv.swap_apply_left]; exact hi
    rcases eq_or_ne l k1 with h' | h'
    · subst h'; rw [Equiv.swap_apply_right]
      rw [Fin.lt_def] at hi ⊢; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hl
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap k k1 l, hlt l hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap k k1 l, hlt l hl, ?_⟩
    simp [Equiv.swap_apply_self]

theorem gso_swap_lt {i : Fin d} (hi : i < k) : gso (b ∘ Equiv.swap k k1) i = gso b i := by
  apply gso_congr b _ i (by rw [image_swap_Iio_le b hk hi.le])
  have h1 : i ≠ k := ne_of_lt hi
  have h2 : i ≠ k1 := by intro h; subst h; rw [Fin.lt_def] at hi; omega
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem gso_swap_gt {i : Fin d} (hi : k1 < i) : gso (b ∘ Equiv.swap k k1) i = gso b i := by
  apply gso_congr b _ i (by rw [image_swap_Iio_gt b hk hi])
  have h1 : i ≠ k := by intro h; subst h; rw [Fin.lt_def] at hi; omega
  have h2 : i ≠ k1 := (ne_of_lt hi).symm
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem Iio_k1_eq : (Iio k1 : Finset (Fin d)) = insert k (Iio k) := by
  ext i; simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff]; omega

theorem inner_gso_b_eq_mu : inner ℝ (gso b k) (b k1) = gsMu b k1 k * ‖gso b k‖ ^ 2 := by
  rcases eq_or_ne ‖gso b k‖ 0 with h | h
  · rw [norm_eq_zero] at h; rw [h]; simp
  · unfold gsMu; field_simp

/-- **Swap, index `k`:** `b*'_k = b*_{k+1} + μ_{k+1,k} b*_k`. -/
theorem gso_swap_k :
    gso (b ∘ Equiv.swap k k1) k = gso b k1 + gsMu b k1 k • gso b k := by
  have hkk1 : k < k1 := by rw [Fin.lt_def]; omega
  symm
  apply gso_unique
  · rw [image_swap_Iio_le b hk le_rfl, ← span_gramSchmidt_Iio ℝ b k]
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    have h := gs_expand b k1
    rw [Iio_k1_eq hk, sum_insert (by simp)] at h
    have : gso b k1 + gsMu b k1 k • gso b k - b k1 = -∑ i ∈ Iio k, gsMu b k1 i • gso b i := by
      rw [h]; abel
    rw [this]
    refine neg_mem (sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, ?_, rfl⟩))
    exact Set.mem_Iio.mpr (mem_Iio.mp hi)
  · intro i hi
    have h1 : i ≠ k := ne_of_lt hi
    have h2 : i ≠ k1 := ne_of_lt (hi.trans hkk1)
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [inner_add_left, inner_smul_left, gramSchmidt_inv_triangular ℝ b (hi.trans hkk1),
      gramSchmidt_inv_triangular ℝ b hi]
    simp

theorem norm_gso_swap_k :
    ‖gso (b ∘ Equiv.swap k k1) k‖ ^ 2 = ‖gso b k1‖ ^ 2 + gsMu b k1 k ^ 2 * ‖gso b k‖ ^ 2 := by
  have hkk1 : k ≠ k1 := by intro h; rw [h] at hk; omega
  rw [gso_swap_k b hk, norm_add_sq_real, inner_smul_right, gso_orth b (Ne.symm hkk1), norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **Swap, index `k+1`:** `‖b*'_{k+1}‖² ≤ ‖b*_k‖²`. -/
theorem norm_gso_swap_k1_le :
    ‖gso (b ∘ Equiv.swap k k1) k1‖ ^ 2 ≤ ‖gso b k‖ ^ 2 := by
  have hkk1 : k < k1 := by rw [Fin.lt_def]; omega
  set b' := b ∘ Equiv.swap k k1 with hb'
  set u := gso b' k with hu
  set α := inner ℝ (gso b k) u / ‖u‖ ^ 2 with hα
  set w := gso b k - α • u with hw
  have hq : inner ℝ (gso b k) u = inner ℝ (gso b k) (b k1) := by
    rw [hu, gso_swap_k b hk, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      gso_orth b (ne_of_lt hkk1), inner_gso_b_eq_mu b hk]; ring
  have hαu : α * ‖u‖ ^ 2 = inner ℝ (gso b k) u := by
    rcases eq_or_ne ‖u‖ 0 with h | h
    · have hu0 : u = 0 := norm_eq_zero.mp h
      rw [hα, hu0]; simp
    · rw [hα]; field_simp
  have hIic : Set.Iic k = Set.Iio k1 := by
    ext i; simp only [Set.mem_Iic, Set.mem_Iio, Fin.le_def, Fin.lt_def]; omega
  have hwgs : w = gso b' k1 := by
    apply gso_unique
    · have e : w - b' k1 = (gso b k - b k) - α • u := by
        simp only [hw, hb', Function.comp_apply, Equiv.swap_apply_right]; abel
      rw [e]
      refine sub_mem ?_ (smul_mem _ _ ?_)
      · have := gso_sub_mem b k
        rw [← image_swap_Iio_le b hk le_rfl] at this
        exact span_mono (Set.image_mono (Set.Iio_subset_Iio hkk1.le)) this
      · have := gramSchmidt_mem_span ℝ b' (le_refl k)
        rwa [hIic] at this
    · intro i hi
      rcases lt_or_eq_of_le (show i ≤ k by rw [Fin.lt_def] at hi; rw [Fin.le_def]; omega) with h | h
      · have h1 : i ≠ k := ne_of_lt h
        have h2 : i ≠ k1 := ne_of_lt (h.trans hkk1)
        have hb'i : b' i = b i := by
          simp only [hb', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hui : inner ℝ u (b' i) = 0 := gramSchmidt_inv_triangular ℝ b' h
        rw [hw, inner_sub_left, inner_smul_left, hui, hb'i, gramSchmidt_inv_triangular ℝ b h]
        simp
      · subst h
        have hb'k : b' i = b k1 := by simp [hb']
        have huk : inner ℝ u (b' i) = ‖u‖ ^ 2 := by
          rw [real_inner_comm]; exact inner_b_gso_self b' i
        rw [hw, inner_sub_left, inner_smul_left, huk]
        rw [hb'k, ← hq]
        simp only [RCLike.conj_to_real]
        linarith
  rw [← hwgs, hw, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← hαu]
  nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg ‖u‖)]

end swap

/-! ## Size reduction of one vector -/

/-- **Row reduction.** For any `x` and `j`, integers `c` supported on `[0, j)` make
`|⟪b*_i, x − ∑ c_l b_l⟫/‖b*_i‖²| ≤ 1/2` for all `i < j` (downward rounding). -/
theorem exists_row_reduce (b : Fin d → E) (j : Fin d) (x : E) :
    ∃ c : Fin d → ℤ, (∀ l, j ≤ l → c l = 0) ∧ ∀ i, i < j →
      |inner ℝ (gso b i) (x - ∑ l, (c l : ℝ) • b l) / ‖gso b i‖ ^ 2| ≤ 1 / 2 := by
  classical
  have key : ∀ s : ℕ, s ≤ (j : ℕ) → ∃ c : Fin d → ℤ,
      (∀ l : Fin d, c l ≠ 0 → (j : ℕ) - s ≤ l ∧ l < j) ∧ ∀ i : Fin d, (j : ℕ) - s ≤ i → i < j →
        |inner ℝ (gso b i) (x - ∑ l, (c l : ℝ) • b l) / ‖gso b i‖ ^ 2| ≤ 1 / 2 := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨0, fun l hl => absurd rfl hl, fun i hi hij => ?_⟩
      rw [Fin.lt_def] at hij; omega
    | succ s ih =>
      intro hs
      obtain ⟨c, hcs, hc⟩ := ih (by omega)
      have htd : (j : ℕ) - (s + 1) < d := by omega
      set tF : Fin d := ⟨(j : ℕ) - (s + 1), htd⟩ with htF
      set y := x - ∑ l, (c l : ℝ) • b l with hy
      set q := inner ℝ (gso b tF) y / ‖gso b tF‖ ^ 2 with hq
      set r := round q with hr
      refine ⟨c + Pi.single tF r, ?_, ?_⟩
      · intro l hl
        by_cases hlt : l = tF
        · subst hlt; refine ⟨le_refl _, ?_⟩; rw [Fin.lt_def]; simp only [tF]; omega
        · have : c l ≠ 0 := by simpa [Pi.single_apply, hlt] using hl
          obtain ⟨h1, h2⟩ := hcs l this
          exact ⟨by omega, h2⟩
      · have hsum : x - ∑ l, (((c + Pi.single tF r : Fin d → ℤ) l : ℤ) : ℝ) • b l = y - (r : ℝ) • b tF := by
          simp only [Pi.add_apply, Int.cast_add, add_smul, sum_add_distrib, hy]
          have : ∑ l, (((Pi.single tF r : Fin d → ℤ) l : ℤ) : ℝ) • b l = (r : ℝ) • b tF := by
            rw [sum_eq_single tF]
            · simp
            · intro l _ hl; simp [hl]
            · simp
          rw [this]; abel
        intro i hi hij
        rw [hsum]
        by_cases hit : i = tF
        · subst hit
          rw [inner_sub_right, inner_smul_right]
          rcases eq_or_ne ‖gso b tF‖ 0 with h0 | h0
          · rw [h0]; simp
          · have hbt : inner ℝ (gso b tF) (b tF) = ‖gso b tF‖ ^ 2 := by
              rw [real_inner_comm]; exact inner_b_gso_self b tF
            rw [hbt, sub_div, mul_div_assoc, div_self (pow_ne_zero 2 h0), mul_one, ← hq]
            exact abs_sub_round q
        · have hti : tF < i := by
            rw [Fin.lt_def]; simp only [tF]
            have : (i : ℕ) ≠ (j : ℕ) - (s + 1) := fun h => hit (Fin.ext h)
            omega
          rw [inner_sub_right, inner_smul_right, gramSchmidt_inv_triangular ℝ b hti, mul_zero,
            sub_zero]
          exact hc i (by
            have : (i : ℕ) ≠ (j : ℕ) - (s + 1) := fun h => hit (Fin.ext h)
            omega) hij
  obtain ⟨c, hcs, hc⟩ := key j le_rfl
  refine ⟨c, fun l hl => ?_, fun i hij => hc i (by omega) hij⟩
  by_contra hne
  exact absurd hl (not_le.mpr (hcs l hne).2)

/-! ## Lattice bases and the unimodular steps -/

section lattice

variable {M : Type*} [AddCommGroup M] (φ : M →ₗ[ℤ] E)

/-- `B` spans the lattice `M` over `ℤ`. -/
def Spans (B : Fin d → M) : Prop := Submodule.span ℤ (Set.range B) = ⊤

theorem spans_swap {B : Fin d → M} (hB : Spans B) (k k1 : Fin d) :
    Spans (B ∘ Equiv.swap k k1) := by
  unfold Spans at hB ⊢
  rw [EquivLike.range_comp]; exact hB

theorem phi_zsum (B : Fin d → M) (c : Fin d → ℤ) :
    φ (∑ l, c l • B l) = ∑ l, (c l : ℝ) • φ (B l) := by
  rw [map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

/-- **Size reduction** (unimodular, triangular): every spanning family has a size-reduced
spanning family with the same Gram–Schmidt vectors. -/
theorem exists_size_reduced (B : Fin d → M) (hB : Spans B) :
    ∃ B' : Fin d → M, Spans B' ∧ gso (φ ∘ B') = gso (φ ∘ B) ∧ SizeReduced (φ ∘ B') := by
  classical
  choose c hc0 hc using fun j => exists_row_reduce (φ ∘ B) j (φ (B j))
  set B' : Fin d → M := fun j => B j - ∑ l, c j l • B l with hB'
  have hφ : ∀ j, φ (B' j) = φ (B j) - ∑ l, (c j l : ℝ) • φ (B l) := fun j => by
    simp only [hB', map_sub, phi_zsum]
  have hgso : gso (φ ∘ B') = gso (φ ∘ B) := by
    apply gso_tri
    intro i
    simp only [Function.comp_apply, hφ]
    rw [show φ (B i) - ∑ l, (c i l : ℝ) • φ (B l) - φ (B i) = -∑ l, (c i l : ℝ) • φ (B l) by abel]
    refine neg_mem (sum_mem fun l _ => ?_)
    by_cases hl : l < i
    · exact smul_mem _ _ (subset_span ⟨l, hl, rfl⟩)
    · rw [hc0 i l (not_lt.mp hl)]; simp
  refine ⟨B', ?_, hgso, ?_⟩
  · unfold Spans at hB ⊢
    rw [eq_top_iff, ← hB, span_le]
    rintro _ ⟨j, rfl⟩
    induction j using WellFoundedLT.induction with
    | _ j ih =>
    have e : B j = B' j + ∑ l, c j l • B l := by simp only [hB']; abel
    rw [e]
    refine add_mem (subset_span ⟨j, rfl⟩) (sum_mem fun l _ => ?_)
    by_cases hl : l < j
    · exact Submodule.smul_mem _ _ (ih l hl)
    · rw [hc0 j l (not_lt.mp hl), zero_smul]; exact zero_mem _
  · intro i j hij
    have := hc j i hij
    unfold gsMu
    rw [hgso]
    simpa [hφ] using this

/-- Size-reduced families have bounded vectors: `‖b_j‖² ≤ R + d·R` when all `‖b*_i‖² ≤ R`. -/
theorem norm_sq_le_of_size_reduced {b : Fin d → E} (hR : SizeReduced b) {R : ℝ}
    (hgs : ∀ i, ‖gso b i‖ ^ 2 ≤ R) (j : Fin d) : ‖b j‖ ^ 2 ≤ R + d * R := by
  have hR0 : 0 ≤ R := le_trans (sq_nonneg _) (hgs j)
  rw [norm_sq_eq_gs]
  have hterm : ∀ i ∈ Iio j, gsMu b j i ^ 2 * ‖gso b i‖ ^ 2 ≤ R := by
    intro i hi
    have hμ := hR i j (mem_Iio.mp hi)
    have hμ2 : gsMu b j i ^ 2 ≤ 1 := by
      have : |gsMu b j i| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμ 2
      rw [sq_abs] at this; linarith
    calc gsMu b j i ^ 2 * ‖gso b i‖ ^ 2 ≤ 1 * R :=
          mul_le_mul hμ2 (hgs i) (sq_nonneg _) zero_le_one
      _ = R := one_mul R
  have hsum := sum_le_card_nsmul _ _ _ hterm
  have hcard : ((Iio j).card : ℝ) ≤ d := by
    have := card_le_univ (Iio j); rw [Fintype.card_fin] at this; exact_mod_cast this
  rw [nsmul_eq_mul] at hsum
  have := hgs j
  nlinarith

/-- **Existence of an LLL-reduced basis (`δ = 3/4`).** If `φ` has finitely many lattice points in
every ball and the lattice has a spanning family, it has an LLL-reduced spanning family.
Proof: lexicographically minimize `(‖b*_0‖², …, ‖b*_{d−1}‖²)` over the finite set of
size-reduced spanning families with `‖b*_i‖² ≤ R₀`. A failing Lovász condition at `k` gives
a swap (then size reduction) that is lexicographically smaller. This is the potential argument
behind termination, with no fuel. -/
theorem exists_lll_reduced (hfin : ∀ R : ℝ, {x : M | ‖φ x‖ ^ 2 ≤ R}.Finite) (B0 : Fin d → M)
    (h0 : Spans B0) : ∃ B : Fin d → M, Spans B ∧ LLLReduced (φ ∘ B) := by
  classical
  obtain ⟨B1, hB1, -, hR1⟩ := exists_size_reduced φ B0 h0
  set R₀ := ∑ i, ‖gso (φ ∘ B1) i‖ ^ 2 with hR₀
  set F : Set (Fin d → M) :=
    {B | Spans B ∧ SizeReduced (φ ∘ B) ∧ ∀ i, ‖gso (φ ∘ B) i‖ ^ 2 ≤ R₀} with hF
  have hB1F : B1 ∈ F := ⟨hB1, hR1, fun i =>
    single_le_sum (f := fun i => ‖gso (φ ∘ B1) i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)⟩
  have hFfin : F.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin d => {x : M | ‖φ x‖ ^ 2 ≤ R₀ + d * R₀})
      (fun _ => hfin _)).subset ?_
    intro B hB
    rw [Set.mem_univ_pi]
    intro j
    exact norm_sq_le_of_size_reduced hB.2.1 hB.2.2 j
  set s : (Fin d → M) → Lex (Fin d → ℝ) := fun B => toLex fun i => ‖gso (φ ∘ B) i‖ ^ 2 with hs
  obtain ⟨Bs, hBsF, hmin⟩ :=
    hFfin.toFinset.exists_min_image s ⟨B1, hFfin.mem_toFinset.mpr hB1F⟩
  have hBs := hFfin.mem_toFinset.mp hBsF
  refine ⟨Bs, hBs.1, hBs.2.1, ?_⟩
  intro k k1 hk
  by_contra hlt
  push Not at hlt
  set b := φ ∘ Bs with hb
  have hkk1 : k < k1 := by rw [Fin.lt_def]; omega
  obtain ⟨B2, hB2, hgso2, hR2⟩ := exists_size_reduced φ (Bs ∘ Equiv.swap k k1)
    (spans_swap hBs.1 k k1)
  have hcomp : φ ∘ (Bs ∘ Equiv.swap k k1) = b ∘ Equiv.swap k k1 := rfl
  rw [hcomp] at hgso2
  have hgk := norm_gso_swap_k b hk
  have hgk1 := norm_gso_swap_k1_le b hk
  have hnn := sq_nonneg ‖gso b k‖
  have hkR : ‖gso b k‖ ^ 2 ≤ R₀ := hBs.2.2 k
  have hstrict : ‖gso (φ ∘ B2) k‖ ^ 2 < ‖gso b k‖ ^ 2 := by
    rw [hgso2, hgk]; linarith
  have hB2F : B2 ∈ F := by
    refine ⟨hB2, hR2, fun i => ?_⟩
    rw [hgso2]
    rcases lt_trichotomy i k with h | h | h
    · rw [gso_swap_lt b hk h]; exact hBs.2.2 i
    · subst h; linarith [hstrict, hgso2 ▸ hstrict]
    · rcases lt_trichotomy i k1 with h' | h' | h'
      · exfalso; rw [Fin.lt_def] at h h'; omega
      · subst h'; linarith
      · rw [gso_swap_gt b hk h']; exact hBs.2.2 i
  have hlex : s B2 < s Bs := by
    refine ⟨k, fun i hi => ?_, hstrict⟩
    show ‖gso (φ ∘ B2) i‖ ^ 2 = ‖gso b i‖ ^ 2
    rw [hgso2, gso_swap_lt b hk hi]
  exact absurd (hmin B2 (hFfin.mem_toFinset.mpr hB2F)) (not_le.mpr hlex)

end lattice

end QWEEG
