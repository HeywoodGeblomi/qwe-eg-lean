module

public import QWEEG.LLLExists
public import QWEEG.LLLGamma

/-!
# A concrete `ApproxBasisSolver` from LLL

Layer (b) of Item 2 step 2, part 3.

* `embMap v T : EPt n K →ₗ[ℤ] ℓ²(Fin n ⊕ Fin K)` with `‖embMap v T p‖² = embSq v T p`.
* `embMap_finite`: finitely many embedding-lattice points in every ball (`T > 0`).
* `lllSolver hT : ApproxBasisSolver n K T (√(2^{n+K−1}))`: the first `n` vectors of an
  LLL-reduced basis of `ℤ^{n+K}` for `embSq`.
* Corollaries with the concrete solver.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open InnerProductSpace Finset

variable {n K : ℕ}

/-! ## The embedding -/

/-- The embedding `(z, e) ↦ (z, T·(⟨z, v_k⟩ + e_k)_k)`. -/
noncomputable def embMap (v : Fin K → Euc n) (T : ℝ) :
    EPt n K →ₗ[ℤ] EuclideanSpace ℝ (Fin n ⊕ Fin K) where
  toFun p := WithLp.toLp 2 (Sum.elim (fun i => (p.1 i : ℝ))
    (fun k => T * (inner ℝ (intVec p.1) (v k) + (p.2 k : ℝ))))
  map_add' p q := by
    rw [← WithLp.toLp_add]; congr 1; funext x
    rcases x with i | k
    · simp
    · simp [intVec_add, inner_add_left]; ring
  map_smul' c p := by
    ext x
    rcases x with i | k
    · simp
    · simp only [Prod.smul_fst, Prod.smul_snd, QFT.intVec_zsmul, inner_smul_left]; simp; ring

theorem embMap_norm_sq (v : Fin K → Euc n) (T : ℝ) (p : EPt n K) :
    ‖embMap v T p‖ ^ 2 = embSq v T p := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, embSq, norm_intVec_sq, sqNorm]
  simp only [embMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr]
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  ring

theorem mem_shortBox_of_abs {m : ℕ} {r : ℝ} {z : Fin m → ℤ} (h : ∀ i, |((z i : ℤ) : ℝ)| ≤ r) :
    z ∈ shortBox m r := by
  rw [shortBox, Fintype.mem_piFinset]
  intro i
  have h2 : (z i).natAbs ≤ ⌊r⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h i
  rw [Finset.mem_Icc]; omega

/-- **Finiteness of balls** in the embedding lattice (`T > 0`). -/
theorem embMap_finite (v : Fin K → Euc n) {T : ℝ} (hT : 0 < T) (R : ℝ) :
    {p : EPt n K | ‖embMap v T p‖ ^ 2 ≤ R}.Finite := by
  set V := ∑ k, ‖v k‖ with hV
  set r1 := √R with hr1
  set r2 := √R / T + √R * V with hr2
  refine ((shortBox n r1 ×ˢ shortBox K r2 : Finset (EPt n K)).finite_toSet).subset ?_
  intro p hp
  simp only [Set.mem_ofPred_eq, embMap_norm_sq] at hp
  have hz : ‖intVec p.1‖ ≤ r1 := by
    rw [hr1]; apply Real.le_sqrt_of_sq_le
    exact (norm_sq_le_embSq v T p).trans hp
  rw [Finset.coe_product, Set.mem_prod]
  refine ⟨mem_shortBox hz, mem_shortBox_of_abs fun k => ?_⟩
  set a := inner ℝ (intVec p.1) (v k)
  have hsum : T ^ 2 * (a + (p.2 k : ℝ)) ^ 2 ≤ R := by
    have h1 : (a + (p.2 k : ℝ)) ^ 2 ≤ ∑ k', (inner ℝ (intVec p.1) (v k') + (p.2 k' : ℝ)) ^ 2 :=
      single_le_sum (f := fun k' => (inner ℝ (intVec p.1) (v k') + (p.2 k' : ℝ)) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ k)
    have h2 : 0 ≤ ‖intVec p.1‖ ^ 2 := sq_nonneg _
    unfold embSq at hp
    nlinarith [sq_nonneg T]
  have hae : |a + (p.2 k : ℝ)| ≤ √R / T := by
    rw [le_div_iff₀ hT]
    have : (|a + (p.2 k : ℝ)| * T) ^ 2 ≤ R := by
      rw [mul_pow, sq_abs]; nlinarith
    have hR : 0 ≤ R := le_trans (by positivity) this
    calc |a + (p.2 k : ℝ)| * T = √((|a + (p.2 k : ℝ)| * T) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ √R := Real.sqrt_le_sqrt this
  have ha : |a| ≤ √R * V := by
    have h1 := abs_real_inner_le_norm (intVec p.1) (v k)
    have h2 : ‖v k‖ ≤ V := single_le_sum (f := fun k => ‖v k‖) (fun _ _ => norm_nonneg _)
      (mem_univ k)
    calc |a| ≤ ‖intVec p.1‖ * ‖v k‖ := h1
      _ ≤ √R * V := mul_le_mul hz h2 (norm_nonneg _) (Real.sqrt_nonneg _)
  have : (p.2 k : ℝ) = (a + (p.2 k : ℝ)) - a := by ring
  rw [this]
  calc |(a + (p.2 k : ℝ)) - a| ≤ |a + (p.2 k : ℝ)| + |a| := abs_sub _ _
    _ ≤ r2 := by rw [hr2]; linarith

/-! ## Bases of `ℤ^{n+K}` -/

/-- The standard basis of `EPt n K = ℤⁿ × ℤ^K`, indexed by `Fin (n+K)`. -/
noncomputable def stdBasis (n K : ℕ) : Module.Basis (Fin (n + K)) ℤ (EPt n K) :=
  ((Pi.basisFun ℤ (Fin n)).prod (Pi.basisFun ℤ (Fin K))).reindex finSumFinEquiv

theorem spans_stdBasis : Spans (d := n + K) (stdBasis n K) := by
  unfold Spans; exact (stdBasis n K).span_eq

/-- A spanning family of `d` vectors in a free `ℤ`-module of rank `d` is independent. -/
theorem linInd_of_spans {M : Type*} [AddCommGroup M] {d : ℕ} (b0 : Module.Basis (Fin d) ℤ M)
    {B : Fin d → M} (h : Spans B) : LinearIndependent ℤ B := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  set f := Fintype.linearCombination ℤ B
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; exact h
  set g := b0.equivFun.toLinearMap ∘ₗ f
  have hg : Function.Surjective g := b0.equivFun.surjective.comp hsurj
  have hginj := OrzechProperty.injective_of_surjective_endomorphism g hg
  intro x y hxy
  apply hginj
  simp [g, hxy]

/-- `B` as a basis. -/
noncomputable def basisOfSpans {M : Type*} [AddCommGroup M] {d : ℕ} (b0 : Module.Basis (Fin d) ℤ M)
    {B : Fin d → M} (h : Spans B) : Module.Basis (Fin d) ℤ M :=
  Module.Basis.mk (linInd_of_spans b0 h) (by unfold Spans at h; rw [h])

theorem coe_basisOfSpans {M : Type*} [AddCommGroup M] {d : ℕ} (b0 : Module.Basis (Fin d) ℤ M)
    {B : Fin d → M} (h : Spans B) : ⇑(basisOfSpans b0 h) = B :=
  Module.Basis.coe_mk _ _

/-- **Primitivity of the first `n` vectors of a basis of `ℤ^{n+K}`.** -/
theorem primitive_castAdd {M : Type*} [AddCommGroup M] (b : Module.Basis (Fin (n + K)) ℤ M) (q : M)
    (dd : ℤ) (hd : dd ≠ 0) (hmem : dd • q ∈ Submodule.span ℤ (Set.range (fun i : Fin n => b (Fin.castAdd K i)))) :
    q ∈ Submodule.span ℤ (Set.range (fun i : Fin n => b (Fin.castAdd K i))) := by
  classical
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  set c := b.equivFun q
  have hc : ∀ k : Fin K, c (Fin.natAdd n k) = 0 := by
    intro k
    have h1 := congrArg (fun x => b.equivFun x (Fin.natAdd n k)) ha
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Module.Basis.equivFun_self,
      smul_eq_mul] at h1
    have h0 : ∑ i : Fin n, a i * (if Fin.castAdd K i = Fin.natAdd n k then (1 : ℤ) else 0) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have hne : Fin.castAdd K i ≠ Fin.natAdd n k := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    rw [h0] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hd
  have hq := b.sum_equivFun q
  rw [Fin.sum_univ_add] at hq
  have hz : ∑ k : Fin K, c (Fin.natAdd n k) • b (Fin.natAdd n k) = 0 :=
    sum_eq_zero fun k _ => by rw [hc k, zero_smul]
  rw [← hq, hz, add_zero]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-! ## The solver -/

/-- The full LLL-reduced basis of `ℤ^{n+K}` under `embSq v T` (classical choice). -/
noncomputable def lllBasis (v : Fin K → Euc n) {T : ℝ} (hT : 0 < T) : Fin (n + K) → EPt n K :=
  (exists_lll_reduced (embMap v T) (embMap_finite v hT) (stdBasis n K) spans_stdBasis).choose

theorem lllBasis_spec (v : Fin K → Euc n) {T : ℝ} (hT : 0 < T) :
    Spans (lllBasis v hT) ∧ LLLReduced (embMap v T ∘ lllBasis v hT) :=
  (exists_lll_reduced (embMap v T) (embMap_finite v hT) (stdBasis n K) spans_stdBasis).choose_spec

/-- **The LLL solver**: the first `n` vectors of an LLL-reduced basis of the embedding lattice,
with `γ = √(2^{n+K−1})`, i.e. `γ² = 2^{n+K−1}`. -/
noncomputable def lllSolver {T : ℝ} (hT : 0 < T) : ApproxBasisSolver n K T (√(2 ^ (n + K - 1))) where
  solve v i := lllBasis v hT (Fin.castAdd K i)
  indep v := (linInd_of_spans (stdBasis n K) (lllBasis_spec v hT).1).comp _ (Fin.castAdd_injective n K)
  primitive v q dd hd hmem := by
    have h := primitive_castAdd (basisOfSpans (stdBasis n K) (lllBasis_spec v hT).1) q dd hd
    simp only [coe_basisOfSpans] at h
    exact h hmem
  approx v μ f hf hμ i := by
    obtain ⟨hS, hL⟩ := lllBasis_spec v hT
    set bB := basisOfSpans (stdBasis n K) hS
    set C : Fin n → Fin (n + K) → ℤ := fun i => bB.equivFun (f i)
    have hC : LinearIndependent ℤ C :=
      hf.map' bB.equivFun.toLinearMap (LinearEquiv.ker _)
    have hbd : ∀ i, ‖∑ l, (C i l : ℝ) • (embMap v T ∘ lllBasis v hT) l‖ ≤ |μ| := by
      intro i
      have he : ∑ l, (C i l : ℝ) • (embMap v T ∘ lllBasis v hT) l = embMap v T (f i) := by
        simp only [Function.comp_apply]
        rw [← phi_zsum]
        congr 1
        have := bB.sum_equivFun (f i)
        rw [coe_basisOfSpans] at this
        exact this
      rw [he]
      have h2 : ‖embMap v T (f i)‖ ^ 2 ≤ |μ| ^ 2 := by
        rw [embMap_norm_sq, sq_abs]; exact hμ i
      simpa using (sq_le_sq.mp h2)
    have := lll_approx hL.1 (siegel_of_lll hL) (by omega) C hC |μ| hbd (Fin.castAdd K i)
      (by simp)
    simp only [Function.comp_apply, embMap_norm_sq, sq_abs] at this
    rw [Real.sq_sqrt (by positivity)]
    exact this

theorem lllSolver_gamma_sq (n K : ℕ) : (√(2 ^ (n + K - 1)) : ℝ) ^ 2 = 2 ^ (n + K - 1) :=
  Real.sq_sqrt (by positivity)

theorem one_le_lllGamma (n K : ℕ) : (1 : ℝ) ≤ √(2 ^ (n + K - 1)) := by
  rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)

/-! ## Corollaries with the concrete solver -/

section recovery

attribute [local irreducible] DS kS tS

open QFT

variable {G : Type*} [CommGroup G] {m K Ms : ℕ} {a : Fin m → G} {x g : G}

/-- The concrete solver at the scaled-regime `T = TS m K Ms`. -/
noncomputable abbrev lllSolS (m K Ms : ℕ) (hK : 1 ≤ K) :
    ApproxBasisSolver (m + 2) K (TS m K Ms) (√(2 ^ (m + 2 + K - 1))) :=
  lllSolver (TS_pos (m := m) Ms hK)

/-- **`regev_qft_recover_lll` with the LLL solver** (`γ = √(2^{m+2+K−1})`): no solver hypothesis. -/
theorem regev_qft_recover_lllC (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms)
    (lam δ₀ : ℝ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam)
    (hM : √(2 ^ (m + 2 + K - 1)) * lam ≤ δ₀ * Ms)
    {dmin : ℕ} (hdmin0 : 0 < dmin) (hdmin : dmin ≤ Nat.minFac (imCard a x g)) {q ε : ℝ} (hε : 0 ≤ ε)
    (hbq : 2 ^ (m + 2) * (2 * δ₀ + 1 / (dmin : ℝ)) ^ 2 ≤ q ^ 2)
    (hKε : (2 * √2 * lam + 1) ^ (2 * (m + 2)) * 2 ^ ((m + 2) * (m + 2 - 1)) * (q ^ 2) ^ K ≤ ε ^ 2) :
    49 / 50 * (1 - ε) - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg hK hMs (lllSolS m K Ms hK) lam δ₀
          (Real.sqrt_nonneg _) hlam hδ0 hδ hL hM), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) :=
  regev_qft_recover_lll (γ := √(2 ^ (m + 2 + K - 1))) ha hsol hg hK hMs (lllSolS m K Ms hK) lam δ₀
    (Real.sqrt_nonneg _) hlam hδ0 hδ hL hM hdmin0 hdmin (one_le_lllGamma (m + 2) K)
    (lllSolver_gamma_sq (m + 2) K).le hε hbq hKε

theorem lllGamma16_sq : (√(2 ^ (14 + 2 + 160 - 1)) : ℝ) ^ 2 ≤ 2 ^ 175 :=
  (lllSolver_gamma_sq _ _).le.trans (le_of_eq (by norm_num))

/-- **`regev_qft_recover_lll16` with the LLL solver** (`γ = √(2^{175})`): the only remaining
hypotheses are the short-basis bound `λ ≤ 16` and `d_min ≥ 2^{11}`. -/
theorem regev_qft_recover_lll16C {a : Fin 14 → G} (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hL : ShortBasisLe a x g 16)
    (hdmin : 2 ^ 11 ≤ Nat.minFac (imCard a x g)) :
    (937 : ℝ) / 1000 ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg (by norm_num) (by norm_num)
        (lllSolS 14 160 (2 ^ 103) (by norm_num)) 16
        (1 / 2 ^ 11) (Real.sqrt_nonneg _) (by norm_num) (by norm_num) (by norm_num) hL
        (hM_lll16 lllGamma16_sq)), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS 14 160 (2 ^ 103))) (u k) :=
  regev_qft_recover_lll16 ha hsol hg _ (Real.sqrt_nonneg _) lllGamma16_sq hL hdmin

end recovery

end QWEEG
