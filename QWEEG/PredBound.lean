module

public import QWEEG.ScaledRegime

/-!
# A lower bound on `p_red` (Regev-style union bound)

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real QFT

/-! ## A far multiple -/

theorem far_of_fract {φ : ℝ} (h1 : 1 / 4 ≤ Int.fract φ) (h2 : Int.fract φ ≤ 3 / 4) :
    ∀ j : ℤ, 1 / 4 ≤ |φ - j| := by
  intro j
  have hφ : φ = ⌊φ⌋ + Int.fract φ := (Int.floor_add_fract φ).symm
  set i : ℤ := j - ⌊φ⌋
  have : φ - j = Int.fract φ - i := by simp only [i]; push_cast; linarith
  rw [this]
  rcases le_or_gt i 0 with hi | hi
  · have : (i : ℝ) ≤ 0 := by exact_mod_cast hi
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    rw [abs_of_nonpos (by linarith)]; linarith

/-- If `0 < fract θ < 1/4`, some positive multiple `kθ` has fractional part in `[1/4, 1/2)`. -/
theorem exists_far_nat_multiple {θ : ℝ} (h0 : 0 < Int.fract θ) (h1 : Int.fract θ < 1 / 4) :
    ∃ k : ℕ, ∀ j : ℤ, 1 / 4 ≤ |(k : ℝ) * θ - j| := by
  set f := Int.fract θ with hf
  refine ⟨⌈1 / (4 * f)⌉₊, ?_⟩
  set k := ⌈1 / (4 * f)⌉₊ with hk
  have hk1 : 1 / (4 * f) ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < 1 / (4 * f) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkf1 : 1 / 4 ≤ k * f := by
    rw [div_le_iff₀ (by positivity)] at hk1; linarith
  have hkf2 : k * f < 1 / 2 := by
    have : (k : ℝ) * f < (1 / (4 * f) + 1) * f := by gcongr
    have e : (1 / (4 * f) + 1) * f = 1 / 4 + f := by field_simp
    linarith
  have hθ : θ = ⌊θ⌋ + f := (Int.floor_add_fract θ).symm
  have hfr : Int.fract ((k : ℝ) * θ) = k * f := by
    rw [hθ, mul_add, show (k : ℝ) * (⌊θ⌋ : ℝ) = ((k * ⌊θ⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.fract_intCast_add]
    rw [Int.fract_eq_self]; constructor <;> linarith
  exact far_of_fract (by rw [hfr]; exact hkf1) (by rw [hfr]; linarith)

/-- **A far multiple:** if `θ ∉ ℤ`, some integer multiple `kθ` is at distance `≥ 1/4` from `ℤ`. -/
theorem exists_far_multiple {θ : ℝ} (hθ : ∀ j : ℤ, θ ≠ j) :
    ∃ k : ℤ, ∀ j : ℤ, 1 / 4 ≤ |(k : ℝ) * θ - j| := by
  have hf0 : 0 < Int.fract θ := by
    rcases (Int.fract_nonneg θ).lt_or_eq with h | h
    · exact h
    · have h2 := Int.floor_add_fract θ
      rw [← h, add_zero] at h2
      exact absurd h2.symm (hθ ⌊θ⌋)
  have hf1 := Int.fract_lt_one θ
  by_cases hA : Int.fract θ < 1 / 4
  · obtain ⟨k, hk⟩ := exists_far_nat_multiple hf0 hA
    exact ⟨k, by exact_mod_cast hk⟩
  by_cases hB : Int.fract θ ≤ 3 / 4
  · exact ⟨1, by simpa using far_of_fract (le_of_not_gt hA) hB⟩
  · -- use `−θ`, whose fractional part is `1 − fract θ < 1/4`
    push Not at hB
    have hneg : Int.fract (-θ) = 1 - Int.fract θ := by
      exact Int.fract_neg hf0.ne'
    obtain ⟨k, hk⟩ := exists_far_nat_multiple (θ := -θ) (by rw [hneg]; linarith)
      (by rw [hneg]; linarith)
    refine ⟨-(k : ℤ), fun j => ?_⟩
    have := hk j
    push_cast
    convert this using 3; ring

/-! ## Duality `L = (L*)*` and a far class for every `z ∉ L` -/

variable {G : Type*} [CommGroup G] {m : ℕ}

/-- **`L = (L*)*`:** if `⟨z, B^{-T}w⟩ ∈ ℤ` for every `w`, then `z ∈ L`. -/
theorem mem_of_inner_int {a : Fin m → G} {x g : G} (R : RelBasis a x g) (z : Fin (m + 2) → ℤ)
    (h : ∀ w, ∃ j : ℤ, inner ℝ (intVec z) (dualVec R.B w) = j) : z ∈ relationLattice a x g := by
  choose c hc using fun i : Fin (m + 2) => h (Pi.single i 1)
  set u := R.B.symm (intVec z) with hu
  have hcoord : ∀ i, inner ℝ (intVec z) (dualVec R.B (Pi.single i 1)) =
      inner ℝ u (intVec (Pi.single i 1)) := by
    intro i
    rw [dualVec, dualMap, ContinuousLinearMap.adjoint_inner_right]; rfl
  have hu' : u = intVec c := by
    ext i
    rw [intVec_apply, coord_eq_inner, ← hcoord i, hc i]
  obtain ⟨w, hw, hBw⟩ := R.maps c
  have : intVec z = intVec w := by
    rw [← hBw, ← hu', hu, ContinuousLinearEquiv.apply_symm_apply]
  rwa [intVec_injective this]

theorem dualVec_zsmul {n : ℕ} (B : Euc n ≃L[ℝ] Euc n) (k : ℤ) (w : Fin n → ℤ) :
    dualVec B (k • w) = (k : ℝ) • dualVec B w := by
  rw [dualVec, intVec_zsmul, map_smul]; rfl

/-- **A far class:** for `z ∉ L` some `h` has `dist(⟨z, B^{-T}h⟩, ℤ) ≥ 1/4`. -/
theorem exists_far_class {a : Fin m → G} {x g : G} (R : RelBasis a x g) {z : Fin (m + 2) → ℤ}
    (hz : z ∉ relationLattice a x g) :
    ∃ h : Fin (m + 2) → ℤ, ∀ j : ℤ, 1 / 4 ≤ |inner ℝ (intVec z) (dualVec R.B h) - j| := by
  have : ∃ w, ∀ j : ℤ, inner ℝ (intVec z) (dualVec R.B w) ≠ j := by
    by_contra hne
    push Not at hne
    exact hz (mem_of_inner_int R z hne)
  obtain ⟨w, hw⟩ := this
  obtain ⟨k, hk⟩ := exists_far_multiple hw
  refine ⟨k • w, fun j => ?_⟩
  rw [dualVec_zsmul, inner_smul_right]
  exact hk j

/-! ## The bad fraction is at most `1/2` (for `δ₀ ≤ 1/8`) -/

open Classical in
/-- Classes `c` with `dist(⟨z, B^{-T}reps c⟩, ℤ) < δ₀`. -/
noncomputable def badSet {n N : ℕ} (B : Euc n ≃L[ℝ] Euc n) (reps : Fin N → (Fin n → ℤ))
    (z : Fin n → ℤ) (δ₀ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun c => ∃ j : ℤ, |inner ℝ (intVec z) (dualVec B (reps c)) - j| < δ₀

section count

variable {n : ℕ} (M : DualCosetModel n) {hB : IsIntegral M.B} {N : ℕ}
  {reps : Fin N → (Fin n → ℤ)} (hreps : M.IsReps hB reps)

include hreps

theorem dualVec_classIdx (w : Fin n → ℤ) :
    ∃ y, dualVec M.B w = dualVec M.B (reps (M.classIdx hreps w)) + intVec y :=
  (hB.classes_iff _ _).mpr ((M.classIdx_eq_iff hreps w _).mp rfl)

theorem classIdx_reps (c : Fin N) : M.classIdx hreps (reps c) = c :=
  (M.classIdx_eq_iff hreps _ _).mpr (by rw [sub_self]; exact Submodule.zero_mem _)

/-- **Bad fraction `≤ 1/2`:** if some class `h` is at distance `≥ 1/4` and `δ₀ ≤ 1/8`, then
translation by `h` maps bad classes to good ones, so `2·|bad| ≤ N`. -/
theorem two_mul_card_badSet_le {z h : Fin n → ℤ}
    (hh : ∀ j : ℤ, 1 / 4 ≤ |inner ℝ (intVec z) (dualVec M.B h) - j|) {δ₀ : ℝ} (hδ : δ₀ ≤ 1 / 8) :
    2 * (badSet M.B reps z δ₀).card ≤ N := by
  classical
  set τ : Fin N → Fin N := fun c => M.classIdx hreps (reps c + h) with hτ
  have hrep : ∀ c, ∃ y, dualVec M.B (reps c) + dualVec M.B h =
      dualVec M.B (reps (τ c)) + intVec y := by
    intro c
    obtain ⟨y, hy⟩ := dualVec_classIdx M hreps (reps c + h)
    exact ⟨y, by rw [← dualVec_add]; exact hy⟩
  have hinj : Function.Injective τ := by
    intro c c' hcc
    obtain ⟨y1, h1⟩ := hrep c
    obtain ⟨y2, h2⟩ := hrep c'
    rw [hcc] at h1
    have : dualVec M.B (reps c) = dualVec M.B (reps c') + intVec (y1 - y2) := by
      have ha : dualVec M.B (reps c) = dualVec M.B (reps (τ c')) + intVec y1 - dualVec M.B h := by
        rw [← h1]; abel
      have ht : dualVec M.B (reps (τ c')) = dualVec M.B (reps c') + dualVec M.B h - intVec y2 := by
        rw [h2]; abel
      rw [ha, ht, intVec_sub]; abel
    have hmem := (hB.classes_iff _ _).mp ⟨_, this⟩
    have := (M.classIdx_eq_iff hreps (reps c) c').mpr hmem
    rwa [classIdx_reps] at this
  have hdisj : Disjoint (badSet M.B reps z δ₀) ((badSet M.B reps z δ₀).image τ) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hc'
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc hc0
    obtain ⟨j1, hj1⟩ := hc0
    obtain ⟨j2, hj2⟩ := hc
    obtain ⟨y, hy⟩ := hrep c0
    have e : inner ℝ (intVec z) (dualVec M.B h) =
        inner ℝ (intVec z) (dualVec M.B (reps (τ c0))) - inner ℝ (intVec z) (dualVec M.B (reps c0))
          + ((∑ i, z i * y i : ℤ) : ℝ) := by
      have := congrArg (fun v => inner ℝ (intVec z) v) hy
      simp only [inner_add_right, inner_intVec] at this
      linarith
    have hfar := hh (j2 - j1 + ∑ i, z i * y i)
    rw [e] at hfar
    push_cast at hfar
    have : |inner ℝ (intVec z) (dualVec M.B (reps (τ c0))) -
        inner ℝ (intVec z) (dualVec M.B (reps c0)) + ∑ i, (z i : ℝ) * (y i : ℝ) -
          ((j2 : ℝ) - j1 + ∑ i, (z i : ℝ) * (y i : ℝ))| < 1 / 4 := by
      have := abs_sub (inner ℝ (intVec z) (dualVec M.B (reps (τ c0))) - j2)
        (inner ℝ (intVec z) (dualVec M.B (reps c0)) - j1)
      calc _ = |(inner ℝ (intVec z) (dualVec M.B (reps (τ c0))) - j2) -
            (inner ℝ (intVec z) (dualVec M.B (reps c0)) - j1)| := by congr 1; ring
        _ < 1 / 4 := by linarith
    linarith
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [Finset.card_image_of_injective _ hinj] at hcard
  have : (badSet M.B reps z δ₀ ∪ (badSet M.B reps z δ₀).image τ).card ≤ N := by
    simpa using Finset.card_le_univ (badSet M.B reps z δ₀ ∪ (badSet M.B reps z δ₀).image τ)
  omega

end count

/-! ## The box of short integer vectors -/

/-- Integer vectors with all coordinates in `[-⌊r⌋, ⌊r⌋]`. -/
noncomputable def shortBox (n : ℕ) (r : ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊

theorem card_shortBox (n : ℕ) (r : ℝ) : (shortBox n r).card = (2 * ⌊r⌋₊ + 1) ^ n := by
  rw [shortBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1; omega

theorem mem_shortBox {n : ℕ} {r : ℝ} {z : Fin n → ℤ} (hz : ‖intVec z‖ ≤ r) : z ∈ shortBox n r := by
  rw [shortBox, Fintype.mem_piFinset]
  intro i
  have h1 : |((z i : ℤ) : ℝ)| ≤ r := by
    have := PiLp.norm_apply_le (intVec z) i
    rw [intVec_apply, Real.norm_eq_abs] at this
    linarith
  have h2 : (z i).natAbs ≤ ⌊r⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h1
  rw [Finset.mem_Icc]; omega

/-! ## The union bound -/

open Classical in
/-- **Union bound (generic).** Let `S` be the class tuples satisfying `Sep B L r δ₀`. If every
short `z ∉ L` (`‖z‖ ≤ r`) has `c·|bad z| ≤ N`, then `c^K·|Sᶜ| ≤ (2⌊r⌋+1)^n·N^K`. -/
theorem card_compl_sep_le {n N K : ℕ} (B : Euc n ≃L[ℝ] Euc n) (L : Set (Fin n → ℤ))
    (reps : Fin N → (Fin n → ℤ)) (r δ₀ c : ℝ) (hc : 0 ≤ c)
    (hbad : ∀ z : Fin n → ℤ, z ∉ L → ‖intVec z‖ ≤ r → c * (badSet B reps z δ₀).card ≤ N) :
    c ^ K * ((Finset.univ.filter fun j : Fin K → Fin N =>
        Sep B L r δ₀ fun k => reps (j k))ᶜ.card : ℝ) ≤ ((2 * ⌊r⌋₊ + 1) ^ n : ℕ) * (N : ℝ) ^ K := by
  set T := (shortBox n r).filter fun z => z ∉ L ∧ ‖intVec z‖ ≤ r
  have hsub : (Finset.univ.filter fun j : Fin K → Fin N => Sep B L r δ₀ fun k => reps (j k))ᶜ ⊆
      T.biUnion fun z => Fintype.piFinset fun _ => badSet B reps z δ₀ := by
    intro j hj
    rw [Finset.mem_compl, Finset.mem_filter] at hj
    have hj' : ¬ Sep B L r δ₀ fun k => reps (j k) := fun h => hj ⟨Finset.mem_univ _, h⟩
    unfold Sep at hj'
    push Not at hj'
    obtain ⟨z, hzL, hzr, hk⟩ := hj'
    rw [Finset.mem_biUnion]
    refine ⟨z, Finset.mem_filter.mpr ⟨mem_shortBox hzr, hzL, hzr⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro k
    obtain ⟨i, hi⟩ := hk k
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcardR : ((Finset.univ.filter fun j : Fin K → Fin N =>
      Sep B L r δ₀ fun k => reps (j k))ᶜ.card : ℝ) ≤ ∑ z ∈ T, ((badSet B reps z δ₀).card : ℝ) ^ K := by
    have := (Nat.cast_le (α := ℝ)).mpr hcard
    refine this.trans (le_of_eq ?_)
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; push_cast; rfl
  calc c ^ K * _ ≤ c ^ K * ∑ z ∈ T, ((badSet B reps z δ₀).card : ℝ) ^ K := by gcongr
    _ = ∑ z ∈ T, (c * (badSet B reps z δ₀).card) ^ K := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; rw [mul_pow]
    _ ≤ ∑ _z ∈ T, (N : ℝ) ^ K := by
        refine Finset.sum_le_sum fun z hz => ?_
        obtain ⟨-, hzL, hzr⟩ := Finset.mem_filter.mp hz
        exact pow_le_pow_left₀ (by positivity) (hbad z hzL hzr) K
    _ = T.card * (N : ℝ) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * ⌊r⌋₊ + 1) ^ n : ℕ) * (N : ℝ) ^ K := by
        gcongr
        rw [← card_shortBox]; exact_mod_cast Finset.card_filter_le _ _

open Classical in
/-- **Density form.** `|S|/N^K ≥ 1 − (2⌊r⌋+1)^n / c^K`. -/
theorem density_sep_ge {n N K : ℕ} (hN : 0 < N) (B : Euc n ≃L[ℝ] Euc n) (L : Set (Fin n → ℤ))
    (reps : Fin N → (Fin n → ℤ)) (r δ₀ c : ℝ) (hc : 0 < c)
    (hbad : ∀ z : Fin n → ℤ, z ∉ L → ‖intVec z‖ ≤ r → c * (badSet B reps z δ₀).card ≤ N) :
    1 - ((2 * ⌊r⌋₊ + 1) ^ n : ℕ) / c ^ K ≤ ((Finset.univ.filter fun j : Fin K → Fin N =>
        Sep B L r δ₀ fun k => reps (j k)).card : ℝ) / (N : ℝ) ^ K := by
  have h := card_compl_sep_le (K := K) B L reps r δ₀ c hc.le hbad
  set S := Finset.univ.filter fun j : Fin K → Fin N => Sep B L r δ₀ fun k => reps (j k)
  have hS : (Sᶜ.card : ℝ) = (N : ℝ) ^ K - S.card := by
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_univ S)]
    push_cast; ring
  rw [hS] at h
  have hNK : 0 < (N : ℝ) ^ K := by positivity
  have hcK : 0 < c ^ K := by positivity
  rw [sub_le_iff_le_add, div_add_div _ _ hNK.ne' hcK.ne', le_div_iff₀ (by positivity)]
  nlinarith

/-! ## Wiring into `geomOracle` -/

section oracle

variable {a : Fin m → G} {x g : G}

open Classical in
/-- **`p_red` lower bound, named-hypothesis form.** If every short `z ∉ L`
(`‖z‖ ≤ γμ`) has bad fraction `≤ 1/c` (`c·|bad z| ≤ N`), then
`p_red ≥ 1 − (2⌊γμ⌋+1)^{m+2}/c^K`. -/
theorem geomOracle_p_red_ge_of (R : RelBasis a x g) {M : DualCosetModel (m + 2)} (hMB : M.B = R.B)
    (hB : IsIntegral M.B) {N : ℕ} (reps : Fin N → (Fin (m + 2) → ℤ)) (hreps : M.IsReps hB reps)
    {K : ℕ} {T γ : ℝ} (Sol : ApproxBasisSolver (m + 2) K T γ) (D : ℕ) (lam δ₀ : ℝ)
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam)
    (hpar : γ * muE lam T K (M.marginRadius D) * (1 / T + M.marginRadius D) < δ₀)
    (c : ℝ) (hc : 0 < c)
    (hbad : ∀ z : Fin (m + 2) → ℤ, z ∉ relationLattice a x g →
      ‖intVec z‖ ≤ γ * muE lam T K (M.marginRadius D) → c * (badSet M.B reps z δ₀).card ≤ N) :
    1 - ((2 * ⌊γ * muE lam T K (M.marginRadius D)⌋₊ + 1) ^ (m + 2) : ℕ) / c ^ K ≤
      (geomOracle R hMB hB reps hreps Sol D lam δ₀ hT hγ hlam hδ hL hpar).p_red := by
  have hN := card_reps_eq_det hB hreps
  have hN0 : 0 < N := by
    have := absDet_pos M.B; rw [← hN] at this; exact_mod_cast this
  show _ ≤ ((Finset.univ.filter fun j : Fin K → Fin N => Sep M.B (relationLattice a x g)
    (γ * muE lam T K (M.marginRadius D)) δ₀ fun k => reps (j k)).card : ℝ) / absDet M.B ^ K
  rw [← hN]
  exact density_sep_ge hN0 _ _ _ _ _ _ hc hbad

/-- **Unconditional bad-fraction bound `1/2`** for `δ₀ ≤ 1/8`. -/
theorem badSet_half (R : RelBasis a x g) {M : DualCosetModel (m + 2)} (hMB : M.B = R.B)
    (hB : IsIntegral M.B) {N : ℕ} {reps : Fin N → (Fin (m + 2) → ℤ)} (hreps : M.IsReps hB reps)
    {δ₀ : ℝ} (hδ8 : δ₀ ≤ 1 / 8) (z : Fin (m + 2) → ℤ) (hz : z ∉ relationLattice a x g) :
    (2 : ℝ) * (badSet M.B reps z δ₀).card ≤ N := by
  obtain ⟨h, hh⟩ := exists_far_class R hz
  rw [← hMB] at hh
  exact_mod_cast two_mul_card_badSet_le M hreps hh hδ8

/-- **`p_red ≥ 1 − (2⌊γμ⌋+1)^{m+2}/2^K`** for `δ₀ ≤ 1/8` (no extra hypothesis). -/
theorem geomOracle_p_red_ge (R : RelBasis a x g) {M : DualCosetModel (m + 2)} (hMB : M.B = R.B)
    (hB : IsIntegral M.B) {N : ℕ} (reps : Fin N → (Fin (m + 2) → ℤ)) (hreps : M.IsReps hB reps)
    {K : ℕ} {T γ : ℝ} (Sol : ApproxBasisSolver (m + 2) K T γ) (D : ℕ) (lam δ₀ : ℝ)
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam)
    (hpar : γ * muE lam T K (M.marginRadius D) * (1 / T + M.marginRadius D) < δ₀)
    (hδ8 : δ₀ ≤ 1 / 8) :
    1 - ((2 * ⌊γ * muE lam T K (M.marginRadius D)⌋₊ + 1) ^ (m + 2) : ℕ) / (2 : ℝ) ^ K ≤
      (geomOracle R hMB hB reps hreps Sol D lam δ₀ hT hγ hlam hδ hL hpar).p_red :=
  geomOracle_p_red_ge_of R hMB hB reps hreps Sol D lam δ₀ hT hγ hlam hδ hL hpar 2 two_pos
    fun z hz _ => badSet_half R hMB hB hreps hδ8 z hz

end oracle

/-! ## The rescaled regime with a constant `δ₀` -/

theorem muE_TS {m K Ms : ℕ} (hK : 1 ≤ K) (lam : ℝ) :
    muE lam (TS m K Ms) K (rhoS m K Ms) = lam * √2 := by
  have hρ0 : 0 < rhoS m K Ms := rhoS_pos m K Ms
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hr2 : √(K : ℝ) ^ 2 = K := Real.sq_sqrt (by linarith)
  have hr0 : 0 < √(K : ℝ) := Real.sqrt_pos.mpr (by linarith)
  rw [muE, TS]; congr 2
  field_simp
  rw [hr2]; ring

section recovery

variable {m K Ms : ℕ} {a : Fin m → G} {x g : G}

attribute [local irreducible] DS kS tS

/-- `p_red` of the rescaled geometric oracle, for `δ₀ ≤ 1/8`. -/
theorem geomOracleS_p_red_ge (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K (TS m K Ms) γ) (lam δ₀ : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam) (hM : γ * lam ≤ δ₀ * Ms)
    (hδ8 : δ₀ ≤ 1 / 8) :
    1 - ((2 * ⌊γ * (lam * √2)⌋₊ + 1) ^ (m + 2) : ℕ) / (2 : ℝ) ^ K ≤
      (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM).p_red := by
  have h := geomOracle_p_red_ge (relC ha hsol hg) (M := modelS ha hsol hg K Ms) rfl
    (relC ha hsol hg).isIntegral (canonReps (relC ha hsol hg).isIntegral)
    ((modelS ha hsol hg K Ms).canonIsReps (relC ha hsol hg).isIntegral) Sol (DS m K Ms) lam δ₀ (TS_pos Ms hK)
    hγ hlam hδ hL (hpar_modelS ha hsol hg hK hMs hδ0 hM) hδ8
  rw [marginRadius_dlpModelS, muE_TS hK] at h
  exact h

/-- **Final corollary (constant `δ₀ ≤ 1/8`).** Remaining hypotheses: `ShortBasisLe`
(`λ_{m+2}(L) ≤ λ`), the solver's `γ`-contract and `γλ ≤ δ₀·M_s`. No `Sep`/rank hypothesis. -/
theorem regev_qft_recover_final (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K (TS m K Ms) γ) (lam δ₀ : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ8 : δ₀ ≤ 1 / 8) (hL : ShortBasisLe a x g lam) (hM : γ * lam ≤ δ₀ * Ms) :
    49 / 50 * (1 - ((2 * ⌊γ * (lam * √2)⌋₊ + 1) ^ (m + 2) : ℕ) / (2 : ℝ) ^ K)
      - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0
          (by linarith) hL hM), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) := by
  have h1 := regev_qft_recover_geom_scaled_union ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0
    (by linarith) hL hM
  have h2 := geomOracleS_p_red_ge ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 (by linarith) hL hM hδ8
  linarith

end recovery

end QWEEG
