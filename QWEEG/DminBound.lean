module

public import QWEEG.PredBound

/-!
# Bad fraction from the minimal prime factor `d_min`

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real QFT

/-! ## Counting near-integers on a rotated grid -/

open Classical in
/-- **Grid count.** For `0 ≤ δ₀`, `0 < d` and `p` coprime to `d`, at most `2δ₀d + 1` of the
`d` points `x + k·p/d` (`k < d`) lie within (open) distance `δ₀` of `ℤ`. -/
theorem card_near_le (x δ₀ : ℝ) (hδ : 0 ≤ δ₀) {d : ℕ} (hd : 0 < d) {p : ℤ}
    (hp : IsCoprime (d : ℤ) p) :
    (((Finset.range d).filter fun k : ℕ =>
        ∃ j : ℤ, |x + (k : ℝ) * p / d - j| < δ₀).card : ℝ) ≤ 2 * δ₀ * d + 1 := by
  classical
  set F := (Finset.range d).filter fun k : ℕ => ∃ j : ℤ, |x + (k : ℝ) * p / d - j| < δ₀
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  -- choose the nearby integer
  have hex : ∀ k ∈ F, ∃ j : ℤ, |x + (k : ℝ) * p / d - j| < δ₀ := fun k hk =>
    (Finset.mem_filter.mp hk).2
  choose! jf hjf using hex
  set A : ℝ := -(d * (x + δ₀)) with hA
  set s : ℕ → ℤ := fun k => (k : ℤ) * p - d * jf k with hs
  have hbound : ∀ k ∈ F, A < s k ∧ (s k : ℝ) < A + 2 * δ₀ * d := by
    intro k hk
    have h := hjf k hk
    have e : (s k : ℝ) = d * ((x + (k : ℝ) * p / d - jf k) - x) := by
      simp only [hs]; push_cast; field_simp; ring
    rw [abs_lt] at h
    constructor
    · rw [e, hA]; nlinarith
    · rw [e, hA]; nlinarith
  have hinj : Set.InjOn s F := by
    intro k hk k' hk' hkk
    simp only [hs] at hkk
    have hdvd : (d : ℤ) ∣ ((k : ℤ) - k') * p := ⟨jf k - jf k', by linear_combination hkk⟩
    have hdvd' := hp.dvd_of_dvd_mul_right hdvd
    have hk1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hk2 := Finset.mem_range.mp (Finset.mem_filter.mp hk').1
    have := Int.eq_zero_of_abs_lt_dvd hdvd' (by rw [abs_lt]; constructor <;> omega)
    omega
  have hsub : F.image s ⊆ Finset.Ioo ⌊A⌋ ⌈A + 2 * δ₀ * d⌉ := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, h2⟩ := hbound k hk
    rw [Finset.mem_Ioo]
    constructor
    · exact Int.cast_lt.mp (lt_of_le_of_lt (Int.floor_le A) h1)
    · exact Int.cast_lt.mp (lt_of_lt_of_le h2 (Int.le_ceil _))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Int.card_Ioo] at hc
  have hfl := Int.floor_le A
  have hce : (⌈A + 2 * δ₀ * d⌉ : ℝ) < A + 2 * δ₀ * d + 1 := Int.ceil_lt_add_one _
  have hfl' : A - 1 < (⌊A⌋ : ℝ) := Int.sub_one_lt_floor A
  by_cases hX : (0 : ℤ) ≤ ⌈A + 2 * δ₀ * d⌉ - ⌊A⌋ - 1
  swap
  · have : F.card = 0 := by omega
    rw [this, Nat.cast_zero]; positivity
  have h3 : (F.card : ℤ) ≤ ⌈A + 2 * δ₀ * d⌉ - ⌊A⌋ - 1 := by omega
  have h4 : ((F.card : ℤ) : ℝ) ≤ ((⌈A + 2 * δ₀ * d⌉ - ⌊A⌋ - 1 : ℤ) : ℝ) := by exact_mod_cast h3
  push_cast at h4
  linarith

/-! ## An element of exact denominator `d ≥ d_min` -/

variable {G : Type*} [CommGroup G] {m : ℕ}

/-- **Exact denominator.** For `z ∉ L`, some `w` has `⟨z, B^{-T}w⟩ = p/d` with `gcd(p, d) = 1`
and `minFac N ≤ d` (`N = |L*/ℤⁿ|`): the image of `c ↦ ⟨z, c⟩ mod 1` contains an element of
order `d > 1`, `d ∣ N`. -/
theorem exists_exact_denom {a : Fin m → G} {x g : G} (R : RelBasis a x g)
    {M : DualCosetModel (m + 2)} (hMB : M.B = R.B) (hB : IsIntegral M.B) {N : ℕ}
    {reps : Fin N → (Fin (m + 2) → ℤ)} (hreps : M.IsReps hB reps) {z : Fin (m + 2) → ℤ}
    (hz : z ∉ relationLattice a x g) :
    ∃ w : Fin (m + 2) → ℤ, ∃ d : ℕ, ∃ p : ℤ, Nat.minFac N ≤ d ∧ 0 < d ∧
      IsCoprime (d : ℤ) p ∧ inner ℝ (intVec z) (dualVec M.B w) = p / d := by
  have hN := card_reps_eq_det hB hreps
  have hdet : Int.natAbs (LinearMap.det hB.dualIdx) = N := by
    have := natAbs_det_eq_absDet hB; rw [← hN] at this; exact_mod_cast this
  have hD : DualDiv M.B N := dualDiv_of_dvd hB (by rw [hdet])
  have hN0 : 0 < N := by
    have := absDet_pos M.B; rw [← hN] at this; exact_mod_cast this
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  -- a class with non-integral pairing
  obtain ⟨w, hw⟩ : ∃ w, ∀ j : ℤ, inner ℝ (intVec z) (dualVec M.B w) ≠ j := by
    by_contra hne
    push Not at hne
    exact hz (mem_of_inner_int R z (by rw [← hMB]; exact hne))
  obtain ⟨u, hu⟩ := hD w
  set A : ℤ := ∑ i, z i * u i with hA
  have hfA : inner ℝ (intVec z) (dualVec M.B w) = A / N := by
    have := congrArg (fun v => inner ℝ (intVec z) v) hu
    simp only [inner_smul_right, inner_intVec] at this
    rw [eq_div_iff hNR.ne', mul_comm, this]
  have hndvd : ¬ (N : ℤ) ∣ A := by
    rintro ⟨q, hq⟩
    apply hw q
    rw [hfA, hq]; push_cast; field_simp
  set g0 := Int.gcd A N with hg0
  have hg0pos : 0 < g0 := Int.gcd_pos_of_ne_zero_right A (by exact_mod_cast hN0.ne')
  have hgN : (g0 : ℤ) ∣ (N : ℤ) := Int.gcd_dvd_right A N
  have hgA : (g0 : ℤ) ∣ A := Int.gcd_dvd_left A N
  have hgN' : g0 ∣ N := by exact_mod_cast hgN
  set d := N / g0 with hd
  set p := A / g0 with hp
  have hNd : N = d * g0 := (Nat.div_mul_cancel hgN').symm
  have hAp : A = p * g0 := (Int.ediv_mul_cancel hgA).symm
  have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hN0 hgN') hg0pos
  have hd1 : d ≠ 1 := by
    intro h1
    apply hndvd
    rw [hNd, h1, one_mul, hAp]; exact dvd_mul_left _ _
  have hd2 : 2 ≤ d := by omega
  have hdZ : ((d : ℕ) : ℤ) = (N : ℤ) / (g0 : ℤ) := by rw [hd]; push_cast; rfl
  refine ⟨w, d, p, Nat.minFac_le_of_dvd hd2 ⟨g0, hNd⟩, hd0,
    ?_, ?_⟩
  · rw [hdZ, hp]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg0pos)).symm
  · rw [hfA, hAp, hNd]
    have : (0 : ℝ) < g0 := by exact_mod_cast hg0pos
    push_cast
    field_simp

/-! ## Double counting over the cyclic orbit -/

section count

variable {n : ℕ} (M : DualCosetModel n) {hB : IsIntegral M.B} {N : ℕ}
  {reps : Fin N → (Fin n → ℤ)} (hreps : M.IsReps hB reps)

include hreps

/-- Translation by `h` on classes is injective. -/
theorem classIdx_add_injective (h : Fin n → ℤ) :
    Function.Injective fun c => M.classIdx hreps (reps c + h) := by
  intro c c' hcc
  obtain ⟨y1, h1⟩ := dualVec_classIdx M hreps (reps c + h)
  obtain ⟨y2, h2⟩ := dualVec_classIdx M hreps (reps c' + h)
  simp only at hcc
  rw [hcc, dualVec_add] at h1
  rw [dualVec_add] at h2
  have : dualVec M.B (reps c) = dualVec M.B (reps c') + intVec (y1 - y2) := by
    have ha : dualVec M.B (reps c) = dualVec M.B (reps (M.classIdx hreps (reps c' + h))) +
        intVec y1 - dualVec M.B h := by rw [← h1]; abel
    have ht : dualVec M.B (reps (M.classIdx hreps (reps c' + h))) =
        dualVec M.B (reps c') + dualVec M.B h - intVec y2 := by rw [h2]; abel
    rw [ha, ht, intVec_sub]; abel
  have hmem := (hB.classes_iff _ _).mp ⟨_, this⟩
  have := (M.classIdx_eq_iff hreps (reps c) c').mpr hmem
  rwa [classIdx_reps] at this

open Classical in
/-- **Bad fraction from an exact denominator.** If `⟨z, B^{-T}w⟩ = p/d` with `gcd(p,d) = 1`,
then `d·|bad z| ≤ N·(2δ₀d + 1)`: average over the orbit `c ↦ c + k·w`, `k < d`. -/
theorem card_badSet_le_of_denom {z w : Fin n → ℤ} {d : ℕ} {p : ℤ} (hd : 0 < d)
    (hp : IsCoprime (d : ℤ) p) (hw : inner ℝ (intVec z) (dualVec M.B w) = p / d)
    {δ₀ : ℝ} (hδ : 0 ≤ δ₀) :
    (d : ℝ) * (badSet M.B reps z δ₀).card ≤ N * (2 * δ₀ * d + 1) := by
  set bad := badSet M.B reps z δ₀
  set τ : ℕ → Fin N → Fin N := fun k c => M.classIdx hreps (reps c + (k : ℤ) • w) with hτ
  have hinj : ∀ k, Function.Injective (τ k) := fun k => classIdx_add_injective M hreps _
  have hP : ∀ k, (Finset.univ.filter fun c => τ k c ∈ bad).card = bad.card := by
    intro k
    rw [← Finset.card_image_of_injective _ (hinj k)]
    congr 1
    ext c'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hc'
      obtain ⟨c, rfl⟩ := (Finite.injective_iff_surjective.mp (hinj k)) c'
      exact ⟨c, hc', rfl⟩
  -- the orbit value
  have hval : ∀ k c, ∃ I : ℤ, inner ℝ (intVec z) (dualVec M.B (reps (τ k c))) =
      inner ℝ (intVec z) (dualVec M.B (reps c)) + (k : ℝ) * p / d - I := by
    intro k c
    obtain ⟨y, hy⟩ := dualVec_classIdx M hreps (reps c + (k : ℤ) • w)
    refine ⟨∑ i, z i * y i, ?_⟩
    have := congrArg (fun v => inner ℝ (intVec z) v) hy
    simp only [dualVec_add, dualVec_zsmul, inner_add_right, inner_smul_right, inner_intVec, hw]
      at this
    simp only [hτ]
    push_cast at this ⊢
    rw [mul_div_assoc]
    linarith
  have hQ : ∀ c, (((Finset.range d).filter fun k => τ k c ∈ bad).card : ℝ) ≤ 2 * δ₀ * d + 1 := by
    intro c
    refine le_trans ?_ (card_near_le (inner ℝ (intVec z) (dualVec M.B (reps c))) δ₀ hδ hd hp)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : ℤ, |inner ℝ (intVec z) (dualVec M.B (reps (τ k c))) - j| < δ₀ := by
      have := hk.2
      simp only [bad, badSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    obtain ⟨I, hI⟩ := hval k c
    refine ⟨j + I, ?_⟩
    rw [hI] at hj
    push_cast
    convert hj using 2; ring
  have hsum : ((d : ℝ) * bad.card) =
      ∑ c : Fin N, (((Finset.range d).filter fun k => τ k c ∈ bad).card : ℝ) := by
    have e1 : ((d : ℝ) * bad.card) = ∑ k ∈ Finset.range d,
        ((Finset.univ.filter fun c => τ k c ∈ bad).card : ℝ) := by
      simp only [hP, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e1]
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  rw [hsum]
  calc ∑ c : Fin N, (((Finset.range d).filter fun k => τ k c ∈ bad).card : ℝ)
      ≤ ∑ _c : Fin N, (2 * δ₀ * d + 1) := Finset.sum_le_sum fun c _ => hQ c
    _ = N * (2 * δ₀ * d + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end count

/-! ## `|bad z| ≤ (2δ₀ + 1/d_min)·N` and the `p_red` bound -/

/-- **Bad-fraction bound from `d_min = minFac N`.** For every `z ∉ L` and `0 ≤ δ₀`,
`|bad z| ≤ (2δ₀ + 1/minFac N)·N`. -/
theorem card_badSet_le_dmin {a : Fin m → G} {x g : G} (R : RelBasis a x g)
    {M : DualCosetModel (m + 2)} (hMB : M.B = R.B) (hB : IsIntegral M.B) {N : ℕ}
    {reps : Fin N → (Fin (m + 2) → ℤ)} (hreps : M.IsReps hB reps) {δ₀ : ℝ} (hδ : 0 ≤ δ₀)
    {z : Fin (m + 2) → ℤ} (hz : z ∉ relationLattice a x g) :
    ((badSet M.B reps z δ₀).card : ℝ) ≤ (2 * δ₀ + 1 / (Nat.minFac N : ℝ)) * N := by
  obtain ⟨w, d, p, hdm, hd, hp, hw⟩ := exists_exact_denom R hMB hB hreps hz
  have h := card_badSet_le_of_denom M hreps hd hp hw hδ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (0 : ℝ) < Nat.minFac N := by exact_mod_cast Nat.minFac_pos N
  have hdmR : (Nat.minFac N : ℝ) ≤ d := by exact_mod_cast hdm
  have h1 : ((badSet M.B reps z δ₀).card : ℝ) ≤ (2 * δ₀ + 1 / d) * N := by
    rw [← mul_le_mul_iff_of_pos_left hdR]
    calc (d : ℝ) * _ ≤ N * (2 * δ₀ * d + 1) := h
      _ = d * ((2 * δ₀ + 1 / d) * N) := by field_simp
  refine h1.trans ?_
  gcongr

section oracle

variable {a : Fin m → G} {x g : G}

/-- **`p_red` lower bound from `d_min`.** With `b = 2δ₀ + 1/minFac N`,
`p_red ≥ 1 − (2⌊γμ⌋+1)^{m+2}·b^K`. No upper bound on `δ₀` beyond `δ₀ ≤ 1`. -/
theorem geomOracle_p_red_ge_dmin (R : RelBasis a x g) {M : DualCosetModel (m + 2)}
    (hMB : M.B = R.B) (hB : IsIntegral M.B) {N : ℕ} (reps : Fin N → (Fin (m + 2) → ℤ))
    (hreps : M.IsReps hB reps) {K : ℕ} {T γ : ℝ} (Sol : ApproxBasisSolver (m + 2) K T γ) (D : ℕ)
    (lam δ₀ : ℝ) (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hδ : δ₀ ≤ 1)
    (hL : ShortBasisLe a x g lam)
    (hpar : γ * muE lam T K (M.marginRadius D) * (1 / T + M.marginRadius D) < δ₀)
    (hδ0 : 0 ≤ δ₀) :
    1 - ((2 * ⌊γ * muE lam T K (M.marginRadius D)⌋₊ + 1) ^ (m + 2) : ℕ) *
        (2 * δ₀ + 1 / (Nat.minFac N : ℝ)) ^ K ≤
      (geomOracle R hMB hB reps hreps Sol D lam δ₀ hT hγ hlam hδ hL hpar).p_red := by
  set b := 2 * δ₀ + 1 / (Nat.minFac N : ℝ) with hb
  have hmR : (0 : ℝ) < Nat.minFac N := by exact_mod_cast Nat.minFac_pos N
  have hb0 : 0 < b := by positivity
  have h := geomOracle_p_red_ge_of R hMB hB reps hreps Sol D lam δ₀ hT hγ hlam hδ hL hpar
    (1 / b) (by positivity) fun z hz _ => by
      have := card_badSet_le_dmin R hMB hB hreps hδ0 hz
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb0]
      linarith
  have e : ∀ X : ℝ, X / (1 / b) ^ K = X * b ^ K := fun X => by
    rw [one_div_pow, div_div_eq_mul_div, div_one]
  rw [e] at h
  exact h

end oracle

/-! ## The rescaled regime with `d_min` -/

section recovery

variable {m K Ms : ℕ} {a : Fin m → G} {x g : G}

attribute [local irreducible] DS kS tS

theorem canonN_relC (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) : canonN (relC ha hsol hg).isIntegral = imCard a x g := by
  have := canonN_relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg
  exact_mod_cast this

/-- `p_red` of the rescaled oracle with `d_min ≤ minFac |im φ|`:
`p_red ≥ 1 − (2⌊√2γλ⌋+1)^{m+2}·(2δ₀ + 1/d_min)^K`. -/
theorem geomOracleS_p_red_ge_dmin (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K (TS m K Ms) γ) (lam δ₀ : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam) (hM : γ * lam ≤ δ₀ * Ms)
    {dmin : ℕ} (hdmin0 : 0 < dmin) (hdmin : dmin ≤ Nat.minFac (imCard a x g)) :
    1 - ((2 * ⌊γ * (lam * √2)⌋₊ + 1) ^ (m + 2) : ℕ) * (2 * δ₀ + 1 / (dmin : ℝ)) ^ K ≤
      (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM).p_red := by
  have h := geomOracle_p_red_ge_dmin (relC ha hsol hg) (M := modelS ha hsol hg K Ms) rfl
    (relC ha hsol hg).isIntegral (canonReps (relC ha hsol hg).isIntegral)
    ((modelS ha hsol hg K Ms).canonIsReps (relC ha hsol hg).isIntegral) Sol (DS m K Ms) lam δ₀
    (TS_pos Ms hK) hγ hlam hδ hL (hpar_modelS ha hsol hg hK hMs hδ0 hM) hδ0.le
  rw [marginRadius_dlpModelS, muE_TS hK] at h
  refine le_trans ?_ h
  have hd0 : (0 : ℝ) < dmin := by exact_mod_cast hdmin0
  have hdm : (dmin : ℝ) ≤ Nat.minFac (canonN (relC ha hsol hg).isIntegral) := by
    rw [canonN_relC]; exact_mod_cast hdmin
  have hb : 2 * δ₀ + 1 / (Nat.minFac (canonN (relC ha hsol hg).isIntegral) : ℝ) ≤
      2 * δ₀ + 1 / (dmin : ℝ) := by
    gcongr
  gcongr

/-- **End to end with `d_min`.** Hypotheses: `ShortBasisLe`, the solver's `γ` contract,
`γλ ≤ δ₀·M_s`, `0 < δ₀ ≤ 1`, `0 < d_min ≤ minFac |im φ|`. -/
theorem regev_qft_recover_dmin (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K (TS m K Ms) γ) (lam δ₀ : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam) (hM : γ * lam ≤ δ₀ * Ms)
    {dmin : ℕ} (hdmin0 : 0 < dmin) (hdmin : dmin ≤ Nat.minFac (imCard a x g)) :
    49 / 50 * (1 - ((2 * ⌊γ * (lam * √2)⌋₊ + 1) ^ (m + 2) : ℕ) * (2 * δ₀ + 1 / (dmin : ℝ)) ^ K)
      - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) := by
  have h1 := regev_qft_recover_geom_scaled_union ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM
  have h2 := geomOracleS_p_red_ge_dmin ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM
    hdmin0 hdmin
  linarith

/-- **Prime-order specialization:** if `|im φ|` is prime, `d_min = |im φ|`. -/
theorem regev_qft_recover_prime (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K (TS m K Ms) γ) (lam δ₀ : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam) (hM : γ * lam ≤ δ₀ * Ms)
    (hprime : (imCard a x g).Prime) :
    49 / 50 * (1 - ((2 * ⌊γ * (lam * √2)⌋₊ + 1) ^ (m + 2) : ℕ) *
        (2 * δ₀ + 1 / (imCard a x g : ℝ)) ^ K)
      - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) :=
  regev_qft_recover_dmin ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM hprime.pos
    (le_of_eq hprime.minFac_eq.symm)

end recovery

end QWEEG
