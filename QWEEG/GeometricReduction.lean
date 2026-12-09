module

public import QWEEG.NumericDischarge

/-!
# Geometric reduction: from an approximate basis-reduction solver to a margin oracle

Layer (a) of Item 2 step 2 (Regev / Ekerå–Gärtner post-processing, abstract solver).

* Embedding lattice: `EPt n K = ℤⁿ × ℤ^K`, `embSq v T (z, e) = ‖z‖² + T²∑ₖ(⟨z, v_k⟩ + e_k)²`.
* `inner_dualVec_int`: `⟨L, L*⟩ ⊆ ℤ`.
* Non-degeneracy: `Sep B L λ δ₀ w` (every `z ∉ L`, `‖z‖ ≤ λ` is detected at gap `δ₀` by some
  sample class), `Sep.of_classes` (a class property), `sep_of_gen` (classes generating
  `L*/ℤⁿ` ⇒ `Sep` at gap `1/N` when `N·L* ⊆ ℤⁿ`).
* `embSq_canon_le`: `L`-vectors are short in the embedding lattice.
* `short_mem_canon`: **short embedding vectors project to `L`** (with canonical shift).
* `span_of_canon`: a primitive independent family of such vectors projects onto a spanning
  family of `L`.
* `ApproxBasisSolver`: a `γ`-approximation contract (LLL-type), `decodeW`, `ShortBasisLe`.
* `geomOracle : MarginProbReductionOracle` with `S` = `Sep` tuples, `p_red = |S|/|det B|^K`,
  spec proved; `geomOracle_mem_S_of_gen`; `regev_qft_recover_geom(_union)`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real

/-! ## The embedding lattice -/

/-- Integer points `(z, e) ∈ ℤⁿ × ℤ^K` indexing the embedding lattice. -/
abbrev EPt (n K : ℕ) := (Fin n → ℤ) × (Fin K → ℤ)

/-- **Squared norm in the `K`-sample embedding lattice** (Regev / Ekerå–Gärtner):
`‖(z, T·(⟨z, v_k⟩ + e_k))_k‖² = ‖z‖² + T²·∑ₖ (⟨z, v_k⟩ + e_k)²`. -/
noncomputable def embSq {n K : ℕ} (v : Fin K → Euc n) (T : ℝ) (p : EPt n K) : ℝ :=
  ‖intVec p.1‖ ^ 2 + T ^ 2 * ∑ k, (inner ℝ (intVec p.1) (v k) + (p.2 k : ℝ)) ^ 2

theorem norm_sq_le_embSq {n K : ℕ} (v : Fin K → Euc n) (T : ℝ) (p : EPt n K) :
    ‖intVec p.1‖ ^ 2 ≤ embSq v T p := by
  unfold embSq
  have : 0 ≤ T ^ 2 * ∑ k, (inner ℝ (intVec p.1) (v k) + (p.2 k : ℝ)) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

theorem coord_sq_le_embSq {n K : ℕ} (v : Fin K → Euc n) (T : ℝ) (p : EPt n K) (k : Fin K) :
    T ^ 2 * (inner ℝ (intVec p.1) (v k) + (p.2 k : ℝ)) ^ 2 ≤ embSq v T p := by
  unfold embSq
  have h1 : (inner ℝ (intVec p.1) (v k) + (p.2 k : ℝ)) ^ 2 ≤
      ∑ k, (inner ℝ (intVec p.1) (v k) + (p.2 k : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun k => (inner ℝ (intVec p.1) (v k) + (p.2 k : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have := sq_nonneg ‖intVec p.1‖
  have : T ^ 2 * (inner ℝ (intVec p.1) (v k) + (p.2 k : ℝ)) ^ 2 ≤
      T ^ 2 * ∑ k, (inner ℝ (intVec p.1) (v k) + (p.2 k : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  linarith

/-- `z ↦ ⟨z, Y⟩` as an additive hom `ℤⁿ → ℝ`. -/
noncomputable def innerZ {n : ℕ} (Y : Euc n) : (Fin n → ℤ) →+ ℝ :=
  AddMonoidHom.mk' (fun z => inner ℝ (intVec z) Y) (fun z w => by rw [intVec_add, inner_add_left])

theorem innerZ_apply {n : ℕ} (Y : Euc n) (z : Fin n → ℤ) :
    innerZ Y z = inner ℝ (intVec z) Y := rfl

/-! ## Integrality of `⟨L, L*⟩` -/

variable {G : Type*} [CommGroup G] {m : ℕ}

/-- `⟨z, B^{-T}w⟩ ∈ ℤ` for every relation vector `z ∈ L = B·ℤ^{m+2}`. -/
theorem inner_dualVec_int {a : Fin m → G} {x g : G} (R : RelBasis a x g)
    {z : Fin (m + 2) → ℤ} (hz : z ∈ relationLattice a x g) (w : Fin (m + 2) → ℤ) :
    ∃ j : ℤ, inner ℝ (intVec z) (dualVec R.B w) = j := by
  obtain ⟨z', hz'⟩ := R.onto z hz
  refine ⟨∑ i, w i * z' i, ?_⟩
  rw [← hz', real_inner_comm, QFT.inner_dualVec_B, inner_intVec]

/-- `⟨z, B^{-T}w + y⟩ ∈ ℤ` for `z ∈ L` and `y ∈ ℤⁿ`. -/
theorem inner_dualVec_add_int {a : Fin m → G} {x g : G} (R : RelBasis a x g)
    {z : Fin (m + 2) → ℤ} (hz : z ∈ relationLattice a x g) (w y : Fin (m + 2) → ℤ) :
    ∃ j : ℤ, inner ℝ (intVec z) (dualVec R.B w + intVec y) = j := by
  obtain ⟨j, hj⟩ := inner_dualVec_int R hz w
  refine ⟨j + ∑ i, z i * y i, ?_⟩
  rw [inner_add_right, hj, inner_intVec]; push_cast; ring

/-! ## The separation (non-degeneracy) condition -/

/-- **Separation at radius `lam` and gap `δ₀`.** Every integer `z ∉ L` with `‖z‖ ≤ lam` is detected
by some sample class: `⟨z, B^{-T}w_k⟩` is at distance `≥ δ₀` from `ℤ` for some `k`. -/
def Sep {n K : ℕ} (B : Euc n ≃L[ℝ] Euc n) (L : Set (Fin n → ℤ)) (lam δ₀ : ℝ)
    (w : Fin K → Fin n → ℤ) : Prop :=
  ∀ z : Fin n → ℤ, z ∉ L → ‖intVec z‖ ≤ lam →
    ∃ k, ∀ j : ℤ, δ₀ ≤ |inner ℝ (intVec z) (dualVec B (w k)) - j|

/-- **`Sep` is a class property:** it only depends on the classes of `B^{-T}w_k` mod `ℤⁿ`. -/
theorem Sep.of_classes {n K : ℕ} {B : Euc n ≃L[ℝ] Euc n} {L : Set (Fin n → ℤ)} {lam δ₀ : ℝ}
    {w w' : Fin K → Fin n → ℤ}
    (hw : ∀ k, ∃ y, dualVec B (w k) = dualVec B (w' k) + intVec y) (h : Sep B L lam δ₀ w') :
    Sep B L lam δ₀ w := by
  intro z hz hzl
  obtain ⟨k, hk⟩ := h z hz hzl
  refine ⟨k, fun j => ?_⟩
  obtain ⟨y, hy⟩ := hw k
  have := hk (j - ∑ i, z i * y i)
  rw [hy, inner_add_right, inner_intVec]
  push_cast at this ⊢
  convert this using 2; ring

/-- **Rank / non-degeneracy ⇒ separation.** If the sample classes generate `L*/ℤⁿ` in the sense
that `⟨z, B^{-T}w_k⟩ ∈ ℤ` for all `k` forces `z ∈ L`, then `Sep` holds at every radius with gap
`1/N`, provided `N·L* ⊆ ℤⁿ` (`DualDiv B N`; e.g. `N = |det Bᵀ|`, `QFT.dualDiv_of_dvd`). -/
theorem sep_of_gen {n K : ℕ} {B : Euc n ≃L[ℝ] Euc n} {L : Set (Fin n → ℤ)} {N : ℕ} (hN : 0 < N)
    (hD : QFT.DualDiv B N) (w : Fin K → Fin n → ℤ)
    (hgen : ∀ z : Fin n → ℤ, (∀ k, ∃ j : ℤ, inner ℝ (intVec z) (dualVec B (w k)) = j) → z ∈ L)
    (lam : ℝ) : Sep B L lam (1 / N) w := by
  intro z hz _
  by_contra hne
  push Not at hne
  apply hz
  apply hgen
  intro k
  obtain ⟨j, hj⟩ := hne k
  obtain ⟨c, hc⟩ := hD (w k)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set r := inner ℝ (intVec z) (dualVec B (w k)) with hr
  have hint : (N : ℝ) * r = ((∑ i, z i * c i : ℤ) : ℝ) := by
    rw [hr, ← real_inner_smul_right, hc, inner_intVec]
  -- `N r − N j` is an integer of absolute value `< 1`, hence `0`.
  have habs : |((∑ i, z i * c i - N * j : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hint, show (N : ℝ) * r - N * j = N * (r - j) by ring, abs_mul, abs_of_pos hNr]
    calc (N : ℝ) * |r - j| < N * (1 / N) := by gcongr
      _ = 1 := by field_simp
  have h0 : (∑ i, z i * c i - N * j : ℤ) = 0 := by
    rw [← Int.cast_abs] at habs
    have : |(∑ i, z i * c i - N * j : ℤ)| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.mp this
  refine ⟨j, ?_⟩
  have h0' : ((∑ i, z i * c i : ℤ) : ℝ) = N * j := by
    have := congrArg (fun t : ℤ => (t : ℝ)) h0; push_cast at this ⊢; linarith
  have : (N : ℝ) * r = N * j := by rw [hint, h0']
  exact mul_left_cancel₀ hNr.ne' this

/-! ## Short vectors of the embedding lattice -/

/-- The canonical integer shift `e_k(z) = −⌊⟨z, Y_k⟩⌋` (exact when `⟨z, Y_k⟩ ∈ ℤ`). -/
noncomputable def canonE {n K : ℕ} (Y : Fin K → Euc n) (z : Fin n → ℤ) : Fin K → ℤ :=
  fun k => -⌊inner ℝ (intVec z) (Y k)⌋

theorem canonE_spec {n K : ℕ} {Y : Fin K → Euc n} {z : Fin n → ℤ} {k : Fin K}
    (h : ∃ j : ℤ, inner ℝ (intVec z) (Y k) = j) :
    ((canonE Y z k : ℤ) : ℝ) = -inner ℝ (intVec z) (Y k) := by
  obtain ⟨j, hj⟩ := h
  simp [canonE, hj]

/-- **Lattice vectors are short in the embedding lattice.** If `⟨z, Y_k⟩ ∈ ℤ` for all `k`
(e.g. `z ∈ L`, `Y_k ∈ L*`), `‖v_k − Y_k‖ ≤ ρ` and `‖z‖ ≤ λ`, then
`embSq v T (z, canonE Y z) ≤ λ²(1 + T²·K·ρ²)`. -/
theorem embSq_canon_le {n K : ℕ} (v Y : Fin K → Euc n) (T ρ lam : ℝ) (z : Fin n → ℤ)
    (hYz : ∀ k, ∃ j : ℤ, inner ℝ (intVec z) (Y k) = j) (hv : ∀ k, ‖v k - Y k‖ ≤ ρ)
    (hz : ‖intVec z‖ ≤ lam) :
    embSq v T (z, canonE Y z) ≤ lam ^ 2 * (1 + T ^ 2 * K * ρ ^ 2) := by
  have hn0 := norm_nonneg (intVec z)
  have hk : ∀ k, (inner ℝ (intVec z) (v k) + ((canonE Y z k : ℤ) : ℝ)) ^ 2 ≤ lam ^ 2 * ρ ^ 2 := by
    intro k
    rw [canonE_spec (hYz k), ← sub_eq_add_neg, ← inner_sub_right]
    have h1 := abs_real_inner_le_norm (intVec z) (v k - Y k)
    have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hv k)
    have h2 : ‖intVec z‖ * ‖v k - Y k‖ ≤ lam * ρ :=
      mul_le_mul hz (hv k) (norm_nonneg _) (hn0.trans hz)
    have h3 := abs_le.mp (h1.trans h2)
    nlinarith [h3.1, h3.2]
  have hs : ∑ k, (inner ℝ (intVec z) (v k) + ((canonE Y z k : ℤ) : ℝ)) ^ 2 ≤
      K * (lam ^ 2 * ρ ^ 2) := by
    calc _ ≤ ∑ _k : Fin K, lam ^ 2 * ρ ^ 2 := Finset.sum_le_sum fun k _ => hk k
      _ = K * (lam ^ 2 * ρ ^ 2) := by simp
  unfold embSq
  have hz2 : ‖intVec z‖ ^ 2 ≤ lam ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hs (sq_nonneg T)
  simp only at this ⊢
  nlinarith

/-- **Short vectors of the embedding lattice project to `L`** (and carry the canonical shift).
Assume `⟨z, Y_k⟩ ∈ ℤ` for `z ∈ L`, `Y_k ∈ B^{-T}w_k + ℤⁿ`, `‖v_k − Y_k‖ ≤ ρ`, separation
`Sep B L λ δ₀ w`, `T > 0`, `λ·(1/T + ρ) < δ₀ ≤ 1`. Then every `p` with `embSq v T p ≤ λ²`
has `p.1 ∈ L` and `p.2 = canonE`: `p.2 k = −⟨p.1, Y_k⟩`. -/
theorem short_mem_canon {n K : ℕ} {B : Euc n ≃L[ℝ] Euc n} {L : Set (Fin n → ℤ)}
    {w : Fin K → Fin n → ℤ} {v Y : Fin K → Euc n} {T ρ lam δ₀ : ℝ}
    (hYL : ∀ z ∈ L, ∀ k, ∃ j : ℤ, inner ℝ (intVec z) (Y k) = j)
    (hYy : ∀ k, ∃ y, Y k = dualVec B (w k) + intVec y)
    (hsep : Sep B L lam δ₀ w) (hv : ∀ k, ‖v k - Y k‖ ≤ ρ) (hT : 0 < T)
    (hpar : lam * (1 / T + ρ) < δ₀) (hδ : δ₀ ≤ 1) (hlam : 0 ≤ lam)
    {p : EPt n K} (hp : embSq v T p ≤ lam ^ 2) :
    p.1 ∈ L ∧ ∀ k, (p.2 k : ℝ) = -inner ℝ (intVec p.1) (Y k) := by
  obtain ⟨z, e⟩ := p
  simp only at hp ⊢
  have hz : ‖intVec z‖ ≤ lam := by
    have := norm_sq_le_embSq v T (z, e)
    have h0 := norm_nonneg (intVec z)
    nlinarith
  -- per-sample closeness of `⟨z, Y_k⟩ + e_k` to `0`
  have hclose : ∀ k, |inner ℝ (intVec z) (Y k) + (e k : ℝ)| < δ₀ := by
    intro k
    have h1 := coord_sq_le_embSq v T (z, e) k
    simp only at h1
    set u := inner ℝ (intVec z) (v k) + (e k : ℝ) with hu
    have hTu : |T * u| ≤ lam := by
      have : (T * u) ^ 2 ≤ lam ^ 2 := by rw [mul_pow]; linarith
      have := sq_le_sq.mp this
      rwa [abs_of_nonneg hlam] at this
    have hu' : |u| ≤ lam / T := by
      rw [abs_mul, abs_of_pos hT] at hTu
      rw [le_div_iff₀ hT]; linarith
    have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hv k)
    have hc : |inner ℝ (intVec z) (v k - Y k)| ≤ lam * ρ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hz (hv k) (norm_nonneg _) hlam)
    have heq : inner ℝ (intVec z) (Y k) + (e k : ℝ) = u - inner ℝ (intVec z) (v k - Y k) := by
      rw [hu, inner_sub_right]; ring
    rw [heq]
    calc |u - inner ℝ (intVec z) (v k - Y k)|
        ≤ |u| + |inner ℝ (intVec z) (v k - Y k)| := abs_sub _ _
      _ ≤ lam / T + lam * ρ := add_le_add hu' hc
      _ = lam * (1 / T + ρ) := by ring
      _ < δ₀ := hpar
  have hzL : z ∈ L := by
    by_contra hzL
    obtain ⟨k, hk⟩ := hsep z hzL hz
    obtain ⟨y, hy⟩ := hYy k
    have := hk (-e k - ∑ i, z i * y i)
    have hY : inner ℝ (intVec z) (Y k) =
        inner ℝ (intVec z) (dualVec B (w k)) + ((∑ i, z i * y i : ℤ) : ℝ) := by
      rw [hy, inner_add_right, inner_intVec]
    have h2 := hclose k
    rw [hY] at h2
    push_cast at this h2
    have : inner ℝ (intVec z) (dualVec B (w k)) - (-(e k : ℝ) - ∑ i, (z i : ℝ) * (y i : ℝ)) =
        inner ℝ (intVec z) (dualVec B (w k)) + ∑ i, (z i : ℝ) * (y i : ℝ) + (e k : ℝ) := by ring
    linarith [this ▸ (by assumption : δ₀ ≤ |inner ℝ (intVec z) (dualVec B (w k)) -
      (-(e k : ℝ) - ∑ i, (z i : ℝ) * (y i : ℝ))|)]
  refine ⟨hzL, fun k => ?_⟩
  obtain ⟨j, hj⟩ := hYL z hzL k
  have h2 := hclose k
  rw [hj] at h2
  have h3 : |((j + e k : ℤ) : ℝ)| < 1 := by push_cast; linarith
  rw [← Int.cast_abs] at h3
  have h4 : |(j + e k : ℤ)| < 1 := by exact_mod_cast h3
  have h5 : j + e k = 0 := Int.abs_lt_one_iff.mp h4
  rw [hj]
  have : (e k : ℤ) = -j := by omega
  rw [this]; push_cast; ring

/-! ## A primitive independent family of canonical `L`-vectors generates `L` -/

/-- **Generation.** Let `out : Fin n → ℤⁿ × ℤ^K` be linearly independent and primitive
(`d•q ∈ span out`, `d ≠ 0` ⇒ `q ∈ span out`; true for the first `n` vectors of any basis), with
`(out i).1 ∈ L` and canonical shifts `(out i).2 k = −⟨(out i).1, Y_k⟩`. If `⟨z, Y_k⟩ ∈ ℤ` for all
`z ∈ L`, then the projections `(out i).1` span `L`. -/
theorem span_of_canon {n K : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (Y : Fin K → Euc n)
    (hYL : ∀ z ∈ L, ∀ k, ∃ j : ℤ, inner ℝ (intVec z) (Y k) = j)
    (out : Fin n → EPt n K) (hind : LinearIndependent ℤ out)
    (hprim : ∀ (q : EPt n K) (d : ℤ), d ≠ 0 →
      d • q ∈ Submodule.span ℤ (Set.range out) → q ∈ Submodule.span ℤ (Set.range out))
    (hcan : ∀ i k, ((out i).2 k : ℝ) = -inner ℝ (intVec (out i).1) (Y k)) :
    ∀ z ∈ L, z ∈ Submodule.span ℤ (Set.range fun i => (out i).1) := by
  set zs : Fin n → Fin n → ℤ := fun i => (out i).1 with hzs
  -- the second coordinate of a combination is determined by the first
  have hsnd : ∀ (c : Fin n → ℤ) (k : Fin K), (((∑ i, c i • out i).2 k : ℤ) : ℝ) =
      -innerZ (Y k) (∑ i, c i • zs i) := by
    intro c k
    rw [map_sum, Prod.snd_sum, Finset.sum_apply]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [hcan i k, innerZ_apply]; ring
  have hfst : ∀ c : Fin n → ℤ, (∑ i, c i • out i).1 = ∑ i, c i • zs i := by
    intro c; rw [Prod.fst_sum]; rfl
  -- (1) the projections are linearly independent
  have hindz : LinearIndependent ℤ zs := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro c hc
    apply hind c
    refine Prod.ext (by rw [hfst, hc]; rfl) (funext fun k => ?_)
    have := hsnd c k
    rw [hc, map_zero, neg_zero] at this
    exact_mod_cast this
  intro z hz
  -- (2) `z, zs` is dependent in `ℤⁿ` (rank `n`)
  have hdep : ¬ LinearIndependent ℤ (Fin.cons z zs : Fin (n + 1) → Fin n → ℤ) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_fin] at this
    omega
  have hex : ∃ (d : ℤ) (y : Fin n → ℤ), y ∈ Submodule.span ℤ (Set.range zs) ∧
      d • z + y = 0 ∧ d ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hdep (LinearIndependent.finCons' z zs hindz fun d y hy h => by
      by_contra hd; exact hd (hne d y hy h))
  obtain ⟨d, y, hy, hdy, hd⟩ := hex
  have hdz : d • z ∈ Submodule.span ℤ (Set.range zs) := by
    have : d • z = -y := eq_neg_of_add_eq_zero_left hdy
    rw [this]; exact Submodule.neg_mem _ hy
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hdz
  -- (3) lift: `d • (z, canonE Y z) = ∑ c i • out i`
  set q : EPt n K := (z, canonE Y z) with hq
  have hdq : d • q ∈ Submodule.span ℤ (Set.range out) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, Prod.ext (by rw [hfst, hc]; rfl) (funext fun k => ?_)⟩
    have h1 := hsnd c k
    rw [hc, map_zsmul, innerZ_apply] at h1
    have h2 := canonE_spec (Y := Y) (z := z) (k := k) (hYL z hz k)
    have : (((∑ i, c i • out i).2 k : ℤ) : ℝ) = ((d * canonE Y z k : ℤ) : ℝ) := by
      rw [h1]; push_cast; rw [h2, zsmul_eq_mul]; ring
    have := Int.cast_injective this
    rw [this]; rfl
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hprim q d hd hdq)
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨c', by rw [← hfst, hc']⟩

/-! ## The `γ`-approximate basis-reduction solver -/

/-- **A `γ`-approximate basis-reduction solver for the embedding lattice** (hypothesis-free:
nothing is assumed about success on particular inputs). On input `v` it returns `n` integer
points `solve v i ∈ ℤⁿ × ℤ^K`, which are
* linearly independent and primitive (the first `n` vectors of a basis of `ℤ^{n+K}`), and
* `γ`-short: whenever the embedding lattice has `n` linearly independent vectors of
  squared norm `≤ μ²` (`λₙ ≤ μ`), each output has squared norm `≤ γ²μ²`.

LLL on the embedding lattice satisfies this with `γ = 2^{(n+K−1)/2}` (LLL itself is not
formalized here). -/
structure ApproxBasisSolver (n K : ℕ) (T γ : ℝ) where
  /-- The solver output on `K` real inputs. -/
  solve : (Fin K → Euc n) → Fin n → EPt n K
  /-- Linear independence of the output. -/
  indep : ∀ v, LinearIndependent ℤ (solve v)
  /-- Primitivity of the output (it extends to a basis). -/
  primitive : ∀ v (q : EPt n K) (d : ℤ), d ≠ 0 →
    d • q ∈ Submodule.span ℤ (Set.range (solve v)) → q ∈ Submodule.span ℤ (Set.range (solve v))
  /-- **`γ`-approximation contract** relative to `λₙ` of the embedding lattice. -/
  approx : ∀ v (μ : ℝ) (f : Fin n → EPt n K), LinearIndependent ℤ f →
    (∀ i, embSq v T (f i) ≤ μ ^ 2) → ∀ i, embSq v T (solve v i) ≤ γ ^ 2 * μ ^ 2

/-- **Integer linear algebra step** (analysis-only): given vectors `zs` spanning `L`, return a
structured vector `w_k = (0,…,0,1,−k)` in their span. Depends only on `zs`. -/
noncomputable def decodeW (m : ℕ) (zs : Fin (m + 2) → Fin (m + 2) → ℤ) :
    Option (Fin (m + 2) → ℤ) := by
  classical
  exact if h : ∃ k : ℤ, wVec m k ∈ Submodule.span ℤ (Set.range zs) then some (wVec m h.choose)
    else none

theorem decodeW_spec {m : ℕ} {zs : Fin (m + 2) → Fin (m + 2) → ℤ}
    (h : ∃ k : ℤ, wVec m k ∈ Submodule.span ℤ (Set.range zs)) :
    ∃ k : ℤ, decodeW m zs = some (wVec m k) ∧ wVec m k ∈ Submodule.span ℤ (Set.range zs) := by
  classical
  refine ⟨h.choose, ?_, h.choose_spec⟩
  unfold decodeW
  simp [h]

/-- **Short-basis hypothesis** `λ_{m+2}(L) ≤ λ`: the relation lattice has `m+2` linearly
independent vectors of norm `≤ λ`. -/
def ShortBasisLe (a : Fin m → G) (x g : G) (lam : ℝ) : Prop :=
  ∃ b : Fin (m + 2) → Fin (m + 2) → ℤ, (∀ i, b i ∈ relationLattice a x g) ∧
    LinearIndependent ℤ b ∧ ∀ i, ‖intVec (b i)‖ ≤ lam

/-- The embedding-lattice radius `μ = λ·√(1 + T²Kρ²)` of the canonical lifts of a short basis. -/
noncomputable def muE (lam T : ℝ) (K : ℕ) (ρ : ℝ) : ℝ := lam * √(1 + T ^ 2 * K * ρ ^ 2)

theorem muE_sq {lam T ρ : ℝ} {K : ℕ} : muE lam T K ρ ^ 2 = lam ^ 2 * (1 + T ^ 2 * K * ρ ^ 2) := by
  rw [muE, mul_pow, Real.sq_sqrt (by positivity)]

/-! ## The concrete margin oracle -/

section oracle

variable {a : Fin m → G} {x g : G}

open Classical in
/-- **The geometric margin oracle.** Success set: class tuples satisfying
`Sep B L (γ·μ) δ₀`; `p_red = |S|/|det B|^K` (exact density); `reduce v = decodeW (proj ∘ solve v)`. -/
noncomputable def geomOracle (R : RelBasis a x g) {M : DualCosetModel (m + 2)} (hMB : M.B = R.B)
    (hB : IsIntegral M.B) {N : ℕ} (reps : Fin N → (Fin (m + 2) → ℤ)) (hreps : M.IsReps hB reps)
    {K : ℕ} {T γ : ℝ} (Sol : ApproxBasisSolver (m + 2) K T γ) (D : ℕ) (lam δ₀ : ℝ)
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam)
    (hpar : γ * muE lam T K (M.marginRadius D) * (1 / T + M.marginRadius D) < δ₀) :
    MarginProbReductionOracle M hB reps hreps a x g K D where
  S := Finset.univ.filter fun j : Fin K → Fin N =>
    Sep M.B (relationLattice a x g) (γ * muE lam T K (M.marginRadius D)) δ₀ fun k => reps (j k)
  p_red := ((Finset.univ.filter fun j : Fin K → Fin N =>
    Sep M.B (relationLattice a x g) (γ * muE lam T K (M.marginRadius D)) δ₀
      fun k => reps (j k)).card : ℝ) / absDet M.B ^ K
  p_red_nonneg := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (absDet_pos _).le _)
  density := by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (absDet_pos _).ne')]
  reduce v := decodeW m fun i => (Sol.solve v i).1
  spec := by
    intro hsol w v hcl hv
    set ρ := M.marginRadius D
    set μ := muE lam T K ρ
    have hμ : 0 ≤ μ := mul_nonneg hlam (Real.sqrt_nonneg _)
    -- separation for `w` (a class property)
    have hSep : Sep M.B (relationLattice a x g) (γ * μ) δ₀ w := by
      refine Sep.of_classes (w' := fun k => reps (M.classIdx hreps (w k))) (fun k => ?_)
        (Finset.mem_filter.mp hcl).2
      exact (hB.classes_iff _ _).mpr ((M.classIdx_eq_iff hreps (w k) _).mp rfl)
    choose zk hzk using hv
    set Y : Fin K → Euc (m + 2) := fun k => dualVec M.B (w k) + intVec (zk k) with hYdef
    have hYL : ∀ z ∈ relationLattice a x g, ∀ k, ∃ j : ℤ, inner ℝ (intVec z) (Y k) = j := by
      intro z hz k
      have := inner_dualVec_add_int R hz (w k) (zk k)
      rwa [← hMB] at this
    have hYL' : ∀ z ∈ relSub a x g, ∀ k, ∃ j : ℤ, inner ℝ (intVec z) (Y k) = j :=
      fun z hz => hYL z ((mem_relSub z).mp hz)
    have hYy : ∀ k, ∃ y, Y k = dualVec M.B (w k) + intVec y := fun k => ⟨zk k, rfl⟩
    -- canonical lifts of a short basis of `L`
    obtain ⟨b, hbL, hbind, hbn⟩ := hL
    set f : Fin (m + 2) → EPt (m + 2) K := fun i => (b i, canonE Y (b i)) with hf
    have hfind : LinearIndependent ℤ f := by
      apply LinearIndependent.of_comp (LinearMap.fst ℤ (Fin (m + 2) → ℤ) (Fin K → ℤ))
      exact hbind
    have hfs : ∀ i, embSq v T (f i) ≤ μ ^ 2 := by
      intro i
      rw [muE_sq]
      exact embSq_canon_le v Y T ρ lam (b i) (hYL (b i) (hbL i)) hzk (hbn i)
    have hout := Sol.approx v μ f hfind hfs
    have hout' : ∀ i, embSq v T (Sol.solve v i) ≤ (γ * μ) ^ 2 := fun i => by
      rw [mul_pow]; exact hout i
    have hshort := fun i => short_mem_canon hYL hYy hSep hzk hT hpar hδ (mul_nonneg hγ hμ)
      (hout' i)
    -- the projections span `L`
    have hspan := span_of_canon (relSub a x g) Y hYL' (Sol.solve v) (Sol.indep v)
      (Sol.primitive v) (fun i k => (hshort i).2 k)
    obtain ⟨k₀, hk₀⟩ := hsol
    have hw : wVec m k₀ ∈ relSub a x g :=
      (mem_relSub _).mpr ((T5_encoding_soundness a x g k₀).mpr hk₀)
    obtain ⟨k, hdec, hkmem⟩ := decodeW_spec ⟨k₀, hspan _ hw⟩
    refine ⟨k, hdec, ?_⟩
    have hle : Submodule.span ℤ (Set.range fun i => (Sol.solve v i).1) ≤ relSub a x g := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (mem_relSub _).mpr (hshort i).1
    exact (mem_relSub _).mp (hle hkmem)

/-- **Transparency:** the geometric oracle's `reduce` is the solver followed by `decodeW`; it does
not consult `a`, `x`, `g`. -/
theorem geomOracle_reduce (R : RelBasis a x g) {M : DualCosetModel (m + 2)} (hMB : M.B = R.B)
    (hB : IsIntegral M.B) {N : ℕ} (reps : Fin N → (Fin (m + 2) → ℤ)) (hreps : M.IsReps hB reps)
    {K : ℕ} {T γ : ℝ} (Sol : ApproxBasisSolver (m + 2) K T γ) (D : ℕ) (lam δ₀ : ℝ)
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam)
    (hpar : γ * muE lam T K (M.marginRadius D) * (1 / T + M.marginRadius D) < δ₀)
    (v : Fin K → Euc (m + 2)) :
    (geomOracle R hMB hB reps hreps Sol D lam δ₀ hT hγ hlam hδ hL hpar).reduce v =
      decodeW m fun i => (Sol.solve v i).1 := rfl

/-- `Sep` is monotone in the gap. -/
theorem Sep.mono_gap {n K : ℕ} {B : Euc n ≃L[ℝ] Euc n} {L : Set (Fin n → ℤ)} {lam δ₀ δ₁ : ℝ}
    {w : Fin K → Fin n → ℤ} (h : Sep B L lam δ₁ w) (hle : δ₀ ≤ δ₁) : Sep B L lam δ₀ w := by
  intro z hz hzl
  obtain ⟨k, hk⟩ := h z hz hzl
  exact ⟨k, fun j => hle.trans (hk j)⟩

open Classical in
/-- **Non-degenerate class tuples are in `S`.** If `N'·L* ⊆ ℤⁿ` and `δ₀ ≤ 1/N'`, every class
tuple `j` whose representatives satisfy the rank condition (`⟨z, B^{-T}reps(j k)⟩ ∈ ℤ ∀k ⇒ z ∈ L`)
lies in the success set, so `p_red ≥ #{non-degenerate tuples}/|det B|^K`. -/
theorem geomOracle_mem_S_of_gen (R : RelBasis a x g) {M : DualCosetModel (m + 2)}
    (hMB : M.B = R.B) (hB : IsIntegral M.B) {N : ℕ} (reps : Fin N → (Fin (m + 2) → ℤ))
    (hreps : M.IsReps hB reps) {K : ℕ} {T γ : ℝ} (Sol : ApproxBasisSolver (m + 2) K T γ) (D : ℕ)
    (lam δ₀ : ℝ) (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hδ : δ₀ ≤ 1)
    (hL : ShortBasisLe a x g lam)
    (hpar : γ * muE lam T K (M.marginRadius D) * (1 / T + M.marginRadius D) < δ₀)
    {N' : ℕ} (hN' : 0 < N') (hD : QFT.DualDiv M.B N') (hδN : δ₀ ≤ 1 / N')
    (j : Fin K → Fin N)
    (hgen : ∀ z : Fin (m + 2) → ℤ,
      (∀ k, ∃ i : ℤ, inner ℝ (intVec z) (dualVec M.B (reps (j k))) = i) →
        z ∈ relationLattice a x g) :
    j ∈ (geomOracle R hMB hB reps hreps Sol D lam δ₀ hT hγ hlam hδ hL hpar).S := by
  simp only [geomOracle, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (sep_of_gen hN' hD _ hgen _).mono_gap hδN

end oracle

/-! ## Connection to the concrete QFT regime -/

section concreteGeom

open QFT

variable {a : Fin m → G} {x g : G} {K : ℕ}

/-- The general relation basis used on the concrete path. -/
noncomputable abbrev relC (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) : RelBasis a x g :=
  relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg

/-- The concrete model `dlpModel (relC …) (DC m K) …` of step 1. -/
noncomputable abbrev modelC (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) (K : ℕ) : DualCosetModel (m + 2) :=
  dlpModel (relC ha hsol hg) (DC m K) (σC_pos m K) (tC_pos m K)

/-- Its margin radius `ρ = √(m+2)·(1/(√2·tC) + 1/(2·DC))`. -/
noncomputable abbrev rhoC (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) (K : ℕ) : ℝ :=
  (modelC ha hsol hg K).marginRadius (DC m K)

/-- **The geometric oracle on the concrete model.** -/
noncomputable def geomOracleC (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) {T γ : ℝ} (Sol : ApproxBasisSolver (m + 2) K T γ) (lam δ₀ : ℝ)
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam)
    (hpar : γ * muE lam T K (rhoC ha hsol hg K) * (1 / T + rhoC ha hsol hg K) < δ₀) :
    MarginProbReductionOracle (modelC ha hsol hg K) (relC ha hsol hg).isIntegral
      (canonReps (relC ha hsol hg).isIntegral)
      ((modelC ha hsol hg K).canonIsReps (relC ha hsol hg).isIntegral) a x g K (DC m K) :=
  geomOracle (relC ha hsol hg) rfl _ _ _ Sol (DC m K) lam δ₀ hT hγ hlam hδ hL hpar

/-- **End-to-end (union form) with the geometric oracle.** In the step-1 regime, with a
`γ`-approximate solver, `λ_{m+2}(L) ≤ λ` and the parameter relation `γ·μ·(1/T + ρ) < δ₀ ≤ 1`,
the QFT success probability is at least `(49/50)·p_red − (101/100)·K·2^{−(m+2)} − 1/25`,
`p_red = |S_Sep|/|det B|^K`. -/
theorem regev_qft_recover_geom_union (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) {T γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K T γ) (lam δ₀ : ℝ) (hT : 0 < T) (hγ : 0 ≤ γ)
    (hlam : 0 ≤ lam) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam)
    (hpar : γ * muE lam T K (rhoC ha hsol hg K) * (1 / T + rhoC ha hsol hg K) < δ₀) :
    49 / 50 * (geomOracleC ha hsol hg Sol lam δ₀ hT hγ hlam hδ hL hpar).p_red
      - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleC ha hsol hg Sol lam δ₀ hT hγ hlam hδ hL hpar), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tC m K)) (u k) :=
  regev_qft_recover_concrete_union ha hsol hg _

/-- **End-to-end (product form) with the geometric oracle.** -/
theorem regev_qft_recover_geom (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) {T γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K T γ) (lam δ₀ : ℝ) (hT : 0 < T) (hγ : 0 ≤ γ)
    (hlam : 0 ≤ lam) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam)
    (hpar : γ * muE lam T K (rhoC ha hsol hg K) * (1 / T + rhoC ha hsol hg K) < δ₀) :
    49 / 50 * (geomOracleC ha hsol hg Sol lam δ₀ hT hγ hlam hδ hL hpar).p_red
        * (1 - 101 / 100 * (1 / 2) ^ (m + 2)) ^ K - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleC ha hsol hg Sol lam δ₀ hT hγ hlam hδ hL hpar), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tC m K)) (u k) :=
  regev_qft_recover_concrete ha hsol hg _

end concreteGeom

end QWEEG
