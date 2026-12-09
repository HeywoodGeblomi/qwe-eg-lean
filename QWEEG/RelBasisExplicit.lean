module

public import QWEEG.MismatchTight

/-!
# QWEEG.RelBasisExplicit — an explicit `RelBasis` for a DLP instance

Coordinates as in `Basic.lean`: `base a x g = (a₀,…,a_{m−1}, x, g)`. Assume `aᵢ = g^{αᵢ}`,
`x = g^β` and `r = ord(g) > 0`; put `E = expVec α β = (α, β, 1)`, so
`eval (base a x g) z = g^{E·z}` (`eval_base_eq`) and `z ∈ L ↔ r ∣ E·z`
(`mem_relationLattice_iff`).

* `shearEquiv E r`: `(Bv)ᵢ = vᵢ` (`i ≠ last`), `(Bv)_last = (r+1)v_last − E·v`; its columns are
  `eᵢ − αᵢe_g` (`i < m`), `e_x − βe_g` (`= wVec m β`), `r·e_g`. Inverse `(Cu)_last = (E·u)/r`.
  `det_shearEquiv : det B = r` (lower-triangular matrix `shearMat`).
* `relBasisOfExp α β ha hx hg : RelBasis a x g` (`maps` via `E·(Bz) = r z_last`, `onto` by
  solving for the last coordinate), `absDet_relBasisOfExp : absDet B = ord(g)`.
* `relBasisOfZpowers ha hsol hg`: the same with the exponents chosen from `aᵢ ∈ ⟨g⟩`, `hsol`.
  `canonN_relBasisOfZpowers`: exactly `ord(g)` classes of `L*/ℤ^{m+2}`.
* `dlpModel R D hσ ht` (grid `gridP D = D⁻¹·id`, center `0`, `s = dualWidthRho t`), and the
  recovery corollaries `regev_qft_recover_margin'_rel` / `_union'_rel` (any `R`) and
  `regev_qft_recover_margin'_explicit` / `_union'_explicit` (constructed basis; no `RelBasis`,
  `hP`, `hc`, `hs` hypotheses).

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real QFT

variable {m : ℕ}

/-! ## The shear map `B_E` on `ℝ^{m+2}` -/

/-- `dotE E v = ∑ⱼ Eⱼ vⱼ`. -/
noncomputable def dotE (E : Fin (m + 2) → ℤ) (v : Fin (m + 2) → ℝ) : ℝ := ∑ j, (E j : ℝ) * v j

/-- If `w` agrees with `v` off the last coordinate and `E_last = 1`, then
`E·w = E·v + (w_last − v_last)`. -/
theorem dotE_update (E : Fin (m + 2) → ℤ) (hE : E (Fin.last _) = 1) (v w : Fin (m + 2) → ℝ)
    (h : ∀ i, i ≠ Fin.last _ → w i = v i) :
    dotE E w = dotE E v + (w (Fin.last _) - v (Fin.last _)) := by
  have hsub : dotE E w - dotE E v = (E (Fin.last _) : ℝ) * (w (Fin.last _) - v (Fin.last _)) := by
    unfold dotE
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Fin.last _)]
    · ring
    · intro j _ hj; rw [h j hj]; ring
    · intro hl; exact absurd (Finset.mem_univ _) hl
  rw [hE, Int.cast_one, one_mul] at hsub
  linarith

/-- The shear `(B v)ᵢ = vᵢ` (`i ≠ last`), `(B v)_last = (r+1)·v_last − E·v`. -/
noncomputable def shearFun (E : Fin (m + 2) → ℤ) (r : ℝ) (v : Fin (m + 2) → ℝ) :
    Fin (m + 2) → ℝ :=
  fun i => if i = Fin.last _ then (r + 1) * v (Fin.last _) - dotE E v else v i

/-- Its inverse `(C u)ᵢ = uᵢ` (`i ≠ last`), `(C u)_last = (E·u)/r`. -/
noncomputable def shearInvFun (E : Fin (m + 2) → ℤ) (r : ℝ) (u : Fin (m + 2) → ℝ) :
    Fin (m + 2) → ℝ :=
  fun i => if i = Fin.last _ then dotE E u / r else u i

theorem dotE_shearFun (E : Fin (m + 2) → ℤ) (hE : E (Fin.last _) = 1) (r : ℝ)
    (v : Fin (m + 2) → ℝ) : dotE E (shearFun E r v) = r * v (Fin.last _) := by
  rw [dotE_update E hE v (shearFun E r v) (fun i hi => by simp [shearFun, hi])]
  simp only [shearFun, ↓reduceIte]; ring

theorem shearInv_shear (E : Fin (m + 2) → ℤ) (hE : E (Fin.last _) = 1) {r : ℝ} (hr : r ≠ 0)
    (v : Fin (m + 2) → ℝ) : shearInvFun E r (shearFun E r v) = v := by
  funext i
  by_cases hi : i = Fin.last _
  · subst hi; simp only [shearInvFun, ↓reduceIte, dotE_shearFun E hE]; field_simp
  · simp [shearInvFun, shearFun, hi]

theorem shear_shearInv (E : Fin (m + 2) → ℤ) (hE : E (Fin.last _) = 1) {r : ℝ} (hr : r ≠ 0)
    (u : Fin (m + 2) → ℝ) : shearFun E r (shearInvFun E r u) = u := by
  funext i
  by_cases hi : i = Fin.last _
  · subst hi
    have hd := dotE_update E hE u (shearInvFun E r u) (fun i hi => by simp [shearInvFun, hi])
    simp only [shearFun, ↓reduceIte]
    rw [hd]
    simp only [shearInvFun, ↓reduceIte]
    field_simp
    ring
  · simp [shearInvFun, shearFun, hi]

theorem shearFun_add (E : Fin (m + 2) → ℤ) (r : ℝ) (v w : Fin (m + 2) → ℝ) :
    shearFun E r (v + w) = shearFun E r v + shearFun E r w := by
  funext i
  simp only [shearFun, dotE, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  split_ifs <;> ring

theorem shearFun_smul (E : Fin (m + 2) → ℤ) (r c : ℝ) (v : Fin (m + 2) → ℝ) :
    shearFun E r (c • v) = c • shearFun E r v := by
  funext i
  simp only [shearFun, dotE, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl (fun j _ => by ring)
  · rfl

theorem shearInvFun_add (E : Fin (m + 2) → ℤ) (r : ℝ) (v w : Fin (m + 2) → ℝ) :
    shearInvFun E r (v + w) = shearInvFun E r v + shearInvFun E r w := by
  funext i
  simp only [shearInvFun, dotE, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  split_ifs <;> ring

theorem shearInvFun_smul (E : Fin (m + 2) → ℤ) (r c : ℝ) (v : Fin (m + 2) → ℝ) :
    shearInvFun E r (c • v) = c • shearInvFun E r v := by
  funext i
  simp only [shearInvFun, dotE, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  · rfl

/-- The shear as a linear map of `Euc (m+2)`. -/
noncomputable def shearLin (E : Fin (m + 2) → ℤ) (r : ℝ) : Euc (m + 2) →ₗ[ℝ] Euc (m + 2) where
  toFun v := WithLp.toLp 2 (shearFun E r v.ofLp)
  map_add' v w := by rw [WithLp.ofLp_add, shearFun_add, WithLp.toLp_add]
  map_smul' c v := by rw [WithLp.ofLp_smul, shearFun_smul, WithLp.toLp_smul]; rfl

noncomputable def shearInvLin (E : Fin (m + 2) → ℤ) (r : ℝ) : Euc (m + 2) →ₗ[ℝ] Euc (m + 2) where
  toFun u := WithLp.toLp 2 (shearInvFun E r u.ofLp)
  map_add' v w := by rw [WithLp.ofLp_add, shearInvFun_add, WithLp.toLp_add]
  map_smul' c v := by rw [WithLp.ofLp_smul, shearInvFun_smul, WithLp.toLp_smul]; rfl

/-- **The shear basis `B_E` as a continuous linear equivalence** (`r ≠ 0`, `E_last = 1`). -/
noncomputable def shearEquiv (E : Fin (m + 2) → ℤ) (hE : E (Fin.last _) = 1) {r : ℝ} (hr : r ≠ 0) :
    Euc (m + 2) ≃L[ℝ] Euc (m + 2) :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofLinearMap (shearLin E r) (shearInvLin E r)
      (by ext u i; simp [shearLin, shearInvLin, shear_shearInv E hE hr])
      (by ext v i; simp [shearLin, shearInvLin, shearInv_shear E hE hr]))

theorem shearEquiv_apply (E : Fin (m + 2) → ℤ) (hE : E (Fin.last _) = 1) {r : ℝ} (hr : r ≠ 0)
    (v : Euc (m + 2)) : shearEquiv E hE hr v = WithLp.toLp 2 (shearFun E r v.ofLp) := rfl

/-- The (lower-triangular) matrix of the shear. -/
noncomputable def shearMat (E : Fin (m + 2) → ℤ) (r : ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j => if i = Fin.last _ then (if j = Fin.last _ then r + 1 else 0) - (E j : ℝ)
    else if i = j then 1 else 0

theorem det_shearEquiv (E : Fin (m + 2) → ℤ) (hE : E (Fin.last _) = 1) {r : ℝ} (hr : r ≠ 0) :
    LinearMap.det ((shearEquiv E hE hr : Euc (m + 2) →L[ℝ] Euc (m + 2)) :
      Euc (m + 2) →ₗ[ℝ] Euc (m + 2)) = r := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin (m + 2)) ℝ).toBasis]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (m + 2)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (m + 2)) ℝ).toBasis
      ((shearEquiv E hE hr : Euc (m + 2) →L[ℝ] Euc (m + 2)) : Euc (m + 2) →ₗ[ℝ] Euc (m + 2)) =
      shearMat E r := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe, shearEquiv_apply, shearMat, Matrix.of_apply, shearFun, dotE,
      PiLp.ofLp_single]
    by_cases hi : i = Fin.last _
    · subst hi
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ j) h)]
      by_cases hj : j = Fin.last _
      · subst hj; simp
      · simp [Ne.symm hj, hj]
    · simp only [hi, ↓reduceIte, Pi.single_apply]
  have htri : (shearMat E r).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    have hi : i ≠ Fin.last _ := fun h => by
      subst h; exact absurd hij' (not_lt.mpr (Fin.le_last j))
    simp [shearMat, hi, hij'.ne]
  rw [hM, Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_castSucc]
  have h1 : ∀ i : Fin (m + 1), shearMat E r i.castSucc i.castSucc = 1 := fun i => by
    simp [shearMat, Fin.castSucc_ne_last]
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_const_one, one_mul]
  simp only [shearMat, Matrix.of_apply, ↓reduceIte, hE]
  push_cast; ring

/-! ## Integer side -/

/-- The shear on `ℤ^{m+2}`. -/
def intShear (E : Fin (m + 2) → ℤ) (r : ℤ) (z : Fin (m + 2) → ℤ) : Fin (m + 2) → ℤ :=
  fun i => if i = Fin.last _ then (r + 1) * z (Fin.last _) - ∑ j, E j * z j else z i

theorem shearEquiv_intVec (E : Fin (m + 2) → ℤ) (hE : E (Fin.last _) = 1) {r : ℤ}
    (hr : (r : ℝ) ≠ 0) (z : Fin (m + 2) → ℤ) :
    shearEquiv E hE hr (intVec z) = intVec (intShear E r z) := by
  rw [shearEquiv_apply]
  unfold intVec
  congr 1
  funext i
  simp only [shearFun, intShear, dotE]
  split_ifs <;> push_cast <;> rfl

/-- `E·(shear z) = r·z_last` over `ℤ`. -/
theorem dot_intShear (E : Fin (m + 2) → ℤ) (hE : E (Fin.last _) = 1) (r : ℤ)
    (z : Fin (m + 2) → ℤ) : ∑ j, E j * intShear E r z j = r * z (Fin.last _) := by
  have hsub : ∑ j, E j * intShear E r z j - ∑ j, E j * z j =
      E (Fin.last _) * (intShear E r z (Fin.last _) - z (Fin.last _)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Fin.last _)]
    · ring
    · intro j _ hj; simp only [intShear, hj, ↓reduceIte]; ring
    · intro hl; exact absurd (Finset.mem_univ _) hl
  rw [hE, one_mul] at hsub
  have hl : intShear E r z (Fin.last _) = (r + 1) * z (Fin.last _) - ∑ j, E j * z j := by
    simp [intShear]
  rw [hl] at hsub
  linarith

/-! ## The DLP instance: exponents over `⟨g⟩` -/

variable {G : Type*} [CommGroup G]

theorem prod_zpow_eq_zpow_sum {ι : Type*} (g : G) (f : ι → ℤ) (s : Finset ι) :
    ∏ i ∈ s, g ^ f i = g ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

/-- The exponent vector `E = (α, β, 1)` of the base `(a, x, g)` over `g`. -/
def expVec (α : Fin m → ℤ) (β : ℤ) : Fin (m + 2) → ℤ := Fin.append α ![β, 1]

theorem expVec_last (α : Fin m → ℤ) (β : ℤ) : expVec α β (Fin.last _) = 1 := by
  have : (Fin.last (m + 1) : Fin (m + 2)) = Fin.natAdd m (1 : Fin 2) := by ext; simp
  rw [expVec, this, Fin.append_right]; rfl

theorem base_eq_zpow {a : Fin m → G} {x g : G} {α : Fin m → ℤ} {β : ℤ}
    (ha : ∀ i, a i = g ^ α i) (hx : x = g ^ β) (j : Fin (m + 2)) :
    base a x g j = g ^ expVec α β j := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [base, expVec, Fin.append_left, ha]
  · simp only [base, expVec, Fin.append_right]
    fin_cases k
    · simp [hx]
    · simp

theorem eval_base_eq {a : Fin m → G} {x g : G} {α : Fin m → ℤ} {β : ℤ}
    (ha : ∀ i, a i = g ^ α i) (hx : x = g ^ β) (z : Fin (m + 2) → ℤ) :
    eval (base a x g) z = g ^ (∑ j, expVec α β j * z j) := by
  unfold eval
  simp_rw [base_eq_zpow ha hx, ← zpow_mul]
  exact prod_zpow_eq_zpow_sum g _ _

/-- **Membership in the relation lattice:** `z ∈ L ↔ ord(g) ∣ E·z`. -/
theorem mem_relationLattice_iff {a : Fin m → G} {x g : G} {α : Fin m → ℤ} {β : ℤ}
    (ha : ∀ i, a i = g ^ α i) (hx : x = g ^ β) (z : Fin (m + 2) → ℤ) :
    z ∈ relationLattice a x g ↔ (orderOf g : ℤ) ∣ ∑ j, expVec α β j * z j := by
  rw [orderOf_dvd_iff_zpow_eq_one, ← eval_base_eq ha hx]; rfl

/-- **Explicit relation-lattice basis.** With `aᵢ = g^{αᵢ}`, `x = g^β` and `g` of finite order
`r = ord(g)`, the columns `eᵢ − αᵢ e_g` (`i < m`), `e_x − β e_g` (`= w_β`) and `r·e_g` form a basis
of `relationLattice a x g`; `B = shearEquiv (α, β, 1) r`. -/
noncomputable def relBasisOfExp {a : Fin m → G} {x g : G} (α : Fin m → ℤ) (β : ℤ)
    (ha : ∀ i, a i = g ^ α i) (hx : x = g ^ β) (hg : IsOfFinOrder g) : RelBasis a x g where
  B := shearEquiv (expVec α β) (expVec_last α β)
    (r := (orderOf g : ℤ)) (by exact_mod_cast (orderOf_pos_iff.mpr hg).ne')
  maps z := ⟨intShear (expVec α β) (orderOf g) z, by
      rw [mem_relationLattice_iff ha hx, dot_intShear _ (expVec_last α β)]
      exact dvd_mul_right _ _,
    shearEquiv_intVec _ _ _ z⟩
  onto w hw := by
    rw [mem_relationLattice_iff ha hx] at hw
    obtain ⟨q, hq⟩ := hw
    set z : Fin (m + 2) → ℤ := fun i => if i = Fin.last _ then q else w i with hz
    refine ⟨z, ?_⟩
    rw [shearEquiv_intVec]
    congr 1
    funext i
    by_cases hi : i = Fin.last _
    · subst hi
      have hsub : ∑ j, expVec α β j * z j - ∑ j, expVec α β j * w j =
          expVec α β (Fin.last _) * (z (Fin.last _) - w (Fin.last _)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Fin.last _)]
        · ring
        · intro j _ hj; simp only [hz, hj, ↓reduceIte]; ring
        · intro hl; exact absurd (Finset.mem_univ _) hl
      rw [expVec_last, one_mul] at hsub
      simp only [intShear, ↓reduceIte]
      simp only [hz, ↓reduceIte] at hsub ⊢
      linarith
    · simp [intShear, hz, hi]

theorem relBasisOfExp_B {a : Fin m → G} {x g : G} (α : Fin m → ℤ) (β : ℤ)
    (ha : ∀ i, a i = g ^ α i) (hx : x = g ^ β) (hg : IsOfFinOrder g) (z : Fin (m + 2) → ℤ) :
    (relBasisOfExp α β ha hx hg).B (intVec z) = intVec (intShear (expVec α β) (orderOf g) z) :=
  shearEquiv_intVec (expVec α β) (expVec_last α β)
    (by exact_mod_cast (orderOf_pos_iff.mpr hg).ne') z

/-- **`|det B| = ord(g)`** for the explicit relation-lattice basis. -/
theorem absDet_relBasisOfExp {a : Fin m → G} {x g : G} (α : Fin m → ℤ) (β : ℤ)
    (ha : ∀ i, a i = g ^ α i) (hx : x = g ^ β) (hg : IsOfFinOrder g) :
    absDet (relBasisOfExp α β ha hx hg).B = orderOf g := by
  rw [absDet]
  change |LinearMap.det ((shearEquiv (expVec α β) (expVec_last α β)
    (r := (orderOf g : ℤ)) (by exact_mod_cast (orderOf_pos_iff.mpr hg).ne') :
    Euc (m + 2) →L[ℝ] Euc (m + 2)) : Euc (m + 2) →ₗ[ℝ] Euc (m + 2))| = _
  rw [det_shearEquiv]
  push_cast
  exact abs_of_nonneg (Nat.cast_nonneg _)

/-- **Explicit basis from membership in `⟨g⟩`:** with every `aᵢ ∈ ⟨g⟩`, `x ∈ ⟨g⟩` (`hsol`) and
`g` of finite order, `relBasisOfExp` with chosen exponents. (Noncomputable: the exponents, in
particular the discrete log `β` of `x`, are chosen, not computed.) -/
noncomputable def relBasisOfZpowers {a : Fin m → G} {x g : G}
    (ha : ∀ i, a i ∈ Subgroup.zpowers g) (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) :
    RelBasis a x g :=
  relBasisOfExp (fun i => (Subgroup.mem_zpowers_iff.mp (ha i)).choose) hsol.choose
    (fun i => (Subgroup.mem_zpowers_iff.mp (ha i)).choose_spec.symm) hsol.choose_spec hg

theorem absDet_relBasisOfZpowers {a : Fin m → G} {x g : G}
    (ha : ∀ i, a i ∈ Subgroup.zpowers g) (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) :
    absDet (relBasisOfZpowers ha hsol hg).B = orderOf g :=
  absDet_relBasisOfExp _ _ _ _ hg

/-! ## The DLP model and the recovery theorems on the constructed basis -/

/-- The grid map `P = D⁻¹·id`. -/
noncomputable def gridP (D : ℕ) [NeZero D] : Euc (m + 2) ≃L[ℝ] Euc (m + 2) :=
  diagEquiv (fun _ => (D : ℝ)⁻¹)
    (fun _ => inv_ne_zero (by exact_mod_cast (NeZero.ne D)))

theorem gridP_apply (D : ℕ) [NeZero D] (v : Euc (m + 2)) :
    gridP (m := m) D v = (D : ℝ)⁻¹ • v := by
  rw [gridP, diagEquiv_apply]; rfl

theorem dualWidthRho_pos {t : ℝ} (ht : 0 < t) : 0 < dualWidthRho t := by
  unfold dualWidthRho; positivity

/-- **The DLP dual-coset model on a relation basis `R`:** primal lattice `R.B·ℤ^{m+2} =
relationLattice a x g`, grid `D⁻¹ℤ^{m+2}`, center `0`, width `s = dualWidthRho t`. -/
noncomputable def dlpModel {a : Fin m → G} {x g : G} (R : RelBasis a x g) (D : ℕ) [NeZero D]
    {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) : DualCosetModel (m + 2) :=
  R.model σ hσ (gridP D) 0 (dualWidthRho t) (dualWidthRho_pos ht)

/-- With the explicit basis there are exactly `ord(g)` classes of `L*/ℤ^{m+2}`. -/
theorem canonN_relBasisOfZpowers {a : Fin m → G} {x g : G}
    (ha : ∀ i, a i ∈ Subgroup.zpowers g) (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) :
    (canonN (relBasisOfZpowers ha hsol hg).isIntegral : ℝ) = orderOf g := by
  rw [canonN_eq_absDet, absDet_relBasisOfZpowers]

variable {D : ℕ} [NeZero D] {K : ℕ}

/-- **Tightened recovery on a relation basis, product form.** `regev_qft_recover_margin'` with
`M = dlpModel R D hσ ht`; `hP`, `hc`, `hs` discharged by construction. -/
theorem regev_qft_recover_margin'_rel {a : Fin m → G} {x g : G} (R : RelBasis a x g)
    {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t)
    (O : MarginProbReductionOracle (dlpModel R D hσ ht) R.isIntegral (canonReps R.isIntegral)
      ((dlpModel R D hσ ht).canonIsReps R.isIntegral) a x g K D)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε σ)
    (hε' : gridEps (m + 2) D t < 1)
    (hp : (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)) ≤ 1) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red *
        (1 - (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t))) ^ K
        - K * deltaMargin' (m + 2) D t ε
      ≤ ∑ u ∈ qftEventM O, ∏ k, measAvgL R.B (psiTrunc t) (u k) :=
  regev_qft_recover_margin' (M := dlpModel R D hσ ht) (hB := R.isIntegral) O hsol hε hsm ht hε'
    hp (gridP_apply D) rfl rfl

/-- **Tightened recovery on a relation basis, union-bound form.** -/
theorem regev_qft_recover_margin_union'_rel {a : Fin m → G} {x g : G} (R : RelBasis a x g)
    {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t)
    (O : MarginProbReductionOracle (dlpModel R D hσ ht) R.isIntegral (canonReps R.isIntegral)
      ((dlpModel R D hσ ht).canonIsReps R.isIntegral) a x g K D)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε σ)
    (hε' : gridEps (m + 2) D t < 1) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red
        - K * ((1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)))
        - K * deltaMargin' (m + 2) D t ε
      ≤ ∑ u ∈ qftEventM O, ∏ k, measAvgL R.B (psiTrunc t) (u k) :=
  regev_qft_recover_margin_union' (M := dlpModel R D hσ ht) (hB := R.isIntegral) O hsol hε hsm ht
    hε' (gridP_apply D) rfl rfl

/-- **Tightened recovery on the explicit DLP basis, product form.** The basis is *constructed*
(`relBasisOfZpowers`): no `RelBasis` hypothesis; assumptions `aᵢ ∈ ⟨g⟩`, `x ∈ ⟨g⟩`,
`IsOfFinOrder g`. -/
theorem regev_qft_recover_margin'_explicit {a : Fin m → G} {x g : G}
    (ha : ∀ i, a i ∈ Subgroup.zpowers g) (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g)
    {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t)
    (O : MarginProbReductionOracle (dlpModel (relBasisOfZpowers ha hsol hg) D hσ ht)
      (relBasisOfZpowers ha hsol hg).isIntegral
      (canonReps (relBasisOfZpowers ha hsol hg).isIntegral)
      ((dlpModel (relBasisOfZpowers ha hsol hg) D hσ ht).canonIsReps
        (relBasisOfZpowers ha hsol hg).isIntegral) a x g K D)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε σ)
    (hε' : gridEps (m + 2) D t < 1)
    (hp : (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)) ≤ 1) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red *
        (1 - (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t))) ^ K
        - K * deltaMargin' (m + 2) D t ε
      ≤ ∑ u ∈ qftEventM O, ∏ k, measAvgL (relBasisOfZpowers ha hsol hg).B (psiTrunc t) (u k) :=
  regev_qft_recover_margin'_rel _ hσ ht O hsol hε hsm hε' hp

/-- **Tightened recovery on the explicit DLP basis, union-bound form.** -/
theorem regev_qft_recover_margin_union'_explicit {a : Fin m → G} {x g : G}
    (ha : ∀ i, a i ∈ Subgroup.zpowers g) (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g)
    {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t)
    (O : MarginProbReductionOracle (dlpModel (relBasisOfZpowers ha hsol hg) D hσ ht)
      (relBasisOfZpowers ha hsol hg).isIntegral
      (canonReps (relBasisOfZpowers ha hsol hg).isIntegral)
      ((dlpModel (relBasisOfZpowers ha hsol hg) D hσ ht).canonIsReps
        (relBasisOfZpowers ha hsol hg).isIntegral) a x g K D)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε σ)
    (hε' : gridEps (m + 2) D t < 1) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red
        - K * ((1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)))
        - K * deltaMargin' (m + 2) D t ε
      ≤ ∑ u ∈ qftEventM O, ∏ k, measAvgL (relBasisOfZpowers ha hsol hg).B (psiTrunc t) (u k) :=
  regev_qft_recover_margin_union'_rel _ hσ ht O hsol hε hsm hε'

end QWEEG
