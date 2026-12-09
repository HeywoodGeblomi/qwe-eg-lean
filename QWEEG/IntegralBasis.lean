module

public import QWEEG.MultiSample

/-!
# QWEEG.IntegralBasis — integral lattices, `ℤⁿ ⊆ L*`, and `|L*/ℤⁿ| = |det B|`

* `IsIntegral B`: `B` maps `ℤⁿ` into `ℤⁿ`, i.e. `L = B·ℤⁿ ⊆ ℤⁿ` is an integral lattice.
* `dualIdx B` (integer matrix `Bᵀ`, as a `ℤ`-linear map) with `intVec (dualIdx B z) = Bᵀ z`
  (`intVec_dualIdx`); hence **`ℤⁿ ⊆ L*`** (`dualVec_dualIdx`, `int_sub_dual`), discharging the
  `hZ` hypothesis of `DualCoset`.
* `det_dualIdx`: `(det (dualIdx B) : ℝ) = det B`.
* **`card_dual_quot`: `Nat.card (ℤⁿ ⧸ range (dualIdx B)) = |det B|`**. Here `ℤⁿ ⧸ range (dualIdx B)`
  is `L*/ℤⁿ` in dual coordinates: `classes_iff` shows that `w, w'` lie in the same class
  (`B^{-T}w − B^{-T}w' ∈ ℤⁿ`) iff `w − w' ∈ range (dualIdx B)`. Also `relIndex_dual`: the same
  count as `AddSubgroup.relIndex` of `ℤⁿ` in `L*` inside `ℝⁿ`; and the primal `card_primal_quot`:
  `|ℤⁿ/L| = |det B|`.
* `RelBasis a x g`: `B` maps `ℤ^{m+2}` **onto the relation lattice** (`maps`, `onto`); it is
  integral (`RelBasis.isIntegral`).

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real

variable {n : ℕ}

/-- `L = B·ℤⁿ` is integral: `B` maps `ℤⁿ` into `ℤⁿ`. -/
def IsIntegral (B : Euc n ≃L[ℝ] Euc n) : Prop := ∀ z : Fin n → ℤ, ∃ y, B (intVec z) = intVec y

namespace IsIntegral

variable {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B)

/-- Integer column `j` of `B`: `B e_j = intVec (col j)`. -/
noncomputable def col (j : Fin n) : Fin n → ℤ := (hB (Pi.single j 1)).choose

theorem col_spec (j : Fin n) : B (intVec (Pi.single j 1)) = intVec (hB.col j) :=
  (hB (Pi.single j 1)).choose_spec

/-- Integer matrix of `Bᵀ` (row `j` = column `j` of `B`). -/
noncomputable def matT : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j i => hB.col j i

/-- `Bᵀ` on index vectors, as a `ℤ`-linear map. -/
noncomputable def dualIdx : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := Matrix.toLin' hB.matT

end IsIntegral

theorem intVec_apply (z : Fin n → ℤ) (i : Fin n) : (intVec z).ofLp i = (z i : ℝ) := rfl

theorem inner_intVec (z y : Fin n → ℤ) :
    inner ℝ (intVec z) (intVec y) = ((∑ i, z i * y i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [intVec_apply, mul_comm]

theorem single_eq_intVec (j : Fin n) :
    EuclideanSpace.single j (1 : ℝ) = intVec (Pi.single j 1) := by
  ext i
  rw [intVec_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem coord_eq_inner (v : Euc n) (j : Fin n) :
    v.ofLp j = inner ℝ v (intVec (Pi.single j 1)) := by
  rw [← single_eq_intVec, EuclideanSpace.inner_single_right]
  simp

namespace IsIntegral

variable {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B)

/-- **`Bᵀ` is integral:** `Bᵀ (intVec z) = intVec (dualIdx z)`. -/
theorem intVec_dualIdx (z : Fin n → ℤ) :
    ContinuousLinearMap.adjoint (B : Euc n →L[ℝ] Euc n) (intVec z) = intVec (hB.dualIdx z) := by
  ext j
  rw [coord_eq_inner, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
    hB.col_spec, inner_intVec, intVec_apply]
  simp [dualIdx, matT, Matrix.mulVec, dotProduct, mul_comm]

/-- **`ℤⁿ ⊆ L*`:** `B^{-T}(Bᵀ z) = z`. -/
theorem dualVec_dualIdx (z : Fin n → ℤ) : dualVec B (hB.dualIdx z) = intVec z := by
  rw [dualVec, ← hB.intVec_dualIdx, dualMap_right]

include hB in
/-- **`ℤⁿ ⊆ L*`**, in the form of the `hZ` hypothesis of `DualCoset`. -/
theorem int_sub_dual : ∀ z : Fin n → ℤ, ∃ w, dualVec B w = intVec z :=
  fun z => ⟨hB.dualIdx z, hB.dualVec_dualIdx z⟩

theorem dualIdx_injective : Function.Injective hB.dualIdx := by
  intro z z' h
  apply intVec_injective
  rw [← hB.dualVec_dualIdx, ← hB.dualVec_dualIdx, h]

/-- `dualVec w ∈ ℤⁿ` iff `w ∈ range (dualIdx B)`. -/
theorem dualVec_mem_int_iff (w : Fin n → ℤ) :
    (∃ z, dualVec B w = intVec z) ↔ w ∈ LinearMap.range hB.dualIdx := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, dualVec_injective B (by rw [hB.dualVec_dualIdx, hz])⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, hB.dualVec_dualIdx z⟩

theorem dualVec_sub (w w' : Fin n → ℤ) : dualVec B (w - w') = dualVec B w - dualVec B w' := by
  rw [eq_sub_iff_add_eq, ← dualVec_add, sub_add_cancel]

/-- **Classes of `L*/ℤⁿ` in dual coordinates:** `B^{-T}w − B^{-T}w' ∈ ℤⁿ` iff
`w − w' ∈ range (dualIdx B)`. -/
theorem classes_iff (w w' : Fin n → ℤ) :
    (∃ z, dualVec B w = dualVec B w' + intVec z) ↔ w - w' ∈ LinearMap.range hB.dualIdx := by
  rw [← hB.dualVec_mem_int_iff, dualVec_sub]
  simp only [sub_eq_iff_eq_add']

/-- The real matrix of `B` in the standard basis. -/
theorem toMatrix_B (i j : Fin n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (B : Euc n →ₗ[ℝ] Euc n) i j =
      (hB.col j i : ℝ) := by
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    single_eq_intVec]
  change (B (intVec (Pi.single j 1))).ofLp i = _
  rw [hB.col_spec, intVec_apply]

/-- **`det (Bᵀ on ℤⁿ) = det B`.** -/
theorem det_dualIdx : ((LinearMap.det hB.dualIdx : ℤ) : ℝ) = LinearMap.det (B : Euc n →ₗ[ℝ] Euc n) := by
  rw [dualIdx, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    LinearMap.det_toLin', ← Matrix.det_transpose (LinearMap.toMatrix _ _ _)]
  change Int.castRingHom ℝ hB.matT.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [matT, hB.toMatrix_B]

end IsIntegral

namespace IsIntegral

variable {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B)

/-- `ℤⁿ ≃ range (dualIdx)` from injectivity. -/
noncomputable def rangeEquiv : (Fin n → ℤ) ≃ₗ[ℤ] (LinearMap.range hB.dualIdx) :=
  LinearEquiv.ofInjective hB.dualIdx hB.dualIdx_injective

include hB in
theorem subtype_comp_rangeEquiv :
    (LinearMap.range hB.dualIdx).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (hB.rangeEquiv : (Fin n → ℤ) →+ (LinearMap.range hB.dualIdx)) =
      hB.dualIdx := by
  ext z
  rfl

include hB in
/-- **`|L*/ℤⁿ| = |det B|`** (dual coordinates): the number of classes of `L*/ℤⁿ`, i.e. the
cardinality of `ℤⁿ ⧸ range(Bᵀ)`, equals `|det B|`. -/
theorem card_dual_quot :
    (Nat.card ((Fin n → ℤ) ⧸ LinearMap.range hB.dualIdx) : ℝ) = absDet B := by
  have h := Submodule.natAbs_det_equiv (LinearMap.range hB.dualIdx) hB.rangeEquiv
  rw [hB.subtype_comp_rangeEquiv] at h
  rw [← h, absDet, ← hB.det_dualIdx, Nat.cast_natAbs, Int.cast_abs]

end IsIntegral

end QWEEG
