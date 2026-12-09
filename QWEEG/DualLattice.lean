module

public import Mathlib

/-!
# QWEEG.DualLattice — M5 (part 1): dual-lattice API

The reachable algebraic core of the dual lattice `L*`, built on mathlib's
`LinearMap.BilinForm.dualSubmodule` (`Mathlib/LinearAlgebra/BilinearForm/DualLattice.lean`).

**Proved (real, mathlib-backed):**
* `dualLattice B N = B.dualSubmodule N` wrapper;
* antitonicity `N₁ ≤ N₂ → L*(N₂) ≤ L*(N₁)`;
* the `⊆` direction of double-dual, `N ≤ B.flip.dualSubmodule (L* N)`, and the symmetric form
  `N ≤ (L*)* N` under `B.flip = B`;
* the **full** `(L*)* = L` for a lattice spanned by a basis with a nondegenerate symmetric form
  (`dualLattice_dualLattice_of_basis`, re-exposing mathlib's `dualSubmodule_dualSubmodule_of_basis`);
* the coset structure `L*/—` as the module quotient `M ⧸ L*`, with a surjective `mk`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open LinearMap (BilinForm)
open Module

variable {R S M : Type*} [CommRing R] [Field S] [AddCommGroup M]
variable [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]

/-- The **dual lattice** `L*` of a submodule `N` with respect to a bilinear form `B`
(`{ x | ∀ y ∈ N, B x y ∈ 1 }`). Thin wrapper over mathlib's `BilinForm.dualSubmodule`. -/
def dualLattice (B : BilinForm S M) (N : Submodule R M) : Submodule R M :=
  B.dualSubmodule N

theorem mem_dualLattice {B : BilinForm S M} {N : Submodule R M} {x : M} :
    x ∈ dualLattice B N ↔ ∀ y ∈ N, B x y ∈ (1 : Submodule R S) :=
  Iff.rfl

/-- The dual lattice is antitone in the submodule. -/
theorem dualLattice_antitone (B : BilinForm S M) {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    dualLattice B N₂ ≤ dualLattice B N₁ := by
  intro x hx
  rw [dualLattice, LinearMap.BilinForm.mem_dualSubmodule] at hx ⊢
  exact fun y hy => hx y (h hy)

/-- `⊆` half of double-dual: `N ≤ B.flip.dualSubmodule (L* N)` (always holds). -/
theorem self_le_flip_dualLattice_dualLattice (B : BilinForm S M) (N : Submodule R M) :
    N ≤ B.flip.dualSubmodule (dualLattice B N) :=
  (LinearMap.BilinForm.le_flip_dualSubmodule B).mpr le_rfl

/-- `⊆` half of double-dual for a symmetric form: `N ≤ (L*)* N` when `B.flip = B`. -/
theorem self_le_dualLattice_dualLattice_of_flip (B : BilinForm S M) (N : Submodule R M)
    (hflip : B.flip = B) :
    N ≤ dualLattice B (dualLattice B N) := by
  have h := self_le_flip_dualLattice_dualLattice B N
  rw [hflip] at h
  exact h

/-- **Full double-dual** `(L*)* = L` for a lattice spanned by a basis, with `B` nondegenerate and
symmetric. Re-exposes mathlib's `dualSubmodule_dualSubmodule_of_basis`. -/
theorem dualLattice_dualLattice_of_basis {ι : Type*} [Finite ι] (B : BilinForm S M)
    (hB : B.Nondegenerate) (hB' : B.IsSymm) (b : Basis ι S M) :
    dualLattice B (dualLattice B (Submodule.span R (Set.range b)))
      = Submodule.span R (Set.range b) :=
  B.dualSubmodule_dualSubmodule_of_basis hB hB' b

/-- Cosets of the dual lattice: the quotient module `M ⧸ L*`. -/
abbrev dualQuotient (B : BilinForm S M) (N : Submodule R M) : Type _ :=
  M ⧸ dualLattice B N

/-- The quotient map onto `M ⧸ L*`. -/
def dualQuotientMk (B : BilinForm S M) (N : Submodule R M) (x : M) : dualQuotient B N :=
  Submodule.Quotient.mk x

theorem dualQuotientMk_surjective (B : BilinForm S M) (N : Submodule R M) :
    Function.Surjective (dualQuotientMk B N) :=
  Submodule.Quotient.mk_surjective _

end QWEEG
