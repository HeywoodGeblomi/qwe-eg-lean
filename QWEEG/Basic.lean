module

public import Mathlib

/-!
# QWEEG.Basic — core definitions for the Ekerå–Gärtner / Regev verification track

This is the M0 scaffold for formalizing the **classical** lattice post-processing
of the Regev (arXiv:2308.06572) / Ekerå–Gärtner (arXiv:2311.05545) quantum DLP as
a Lean 4 *verification* track, alongside `qwe-lean`. It defines:

* the DLP **relation lattice** `L ⊆ ℤ^{n+2}` (last two coordinates in order `(x, g)`);
* the exponent vector `w_k = (0, …, 0, 1, -k)`;
* the quantum output model (`GoodSample`) as an **explicit structure field**, never
  an `axiom` — the single quantum↔classical seam;
* the LLL/BKZ reduction oracle as a `structure` carrying its approximation
  **guarantee as a field** (the general theorems are stated relative to it).

No `axiom` declarations anywhere; no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open scoped BigOperators

variable {G : Type*} [CommGroup G]

/-- Base family on `Fin (n+2)`: the `n` "small" group generators `a 0, …, a (n-1)`,
then the target `x` at position `n`, then the generator `g` at position `n+1`.
The last two coordinates are therefore in order `(x, g)`, matching the patched
SCOPING.md coordinate convention. With `n = d-1` this is the `ℤ^{d+1}` ambient of
Regev/Ekerå–Gärtner. -/
def base {n : ℕ} (a : Fin n → G) (x g : G) : Fin (n + 2) → G :=
  Fin.append a ![x, g]

/-- The exponent vector `w_k = (0, …, 0, 1, -k)`: zero on the `a`-part, `1` on the
`x`-coordinate, `-k` on the `g`-coordinate. -/
def wVec (n : ℕ) (k : ℤ) : Fin (n + 2) → ℤ :=
  Fin.append (0 : Fin n → ℤ) ![1, -k]

/-- Evaluation of an integer exponent vector against a base family:
`eval b z = ∏ i, (b i) ^ (z i)` (with `zpow`). -/
def eval {m : ℕ} (b : Fin m → G) (z : Fin m → ℤ) : G :=
  ∏ i, (b i) ^ (z i)

/-- The DLP **relation lattice** `L ⊆ ℤ^{n+2}` (Regev / Ekerå–Gärtner, last two
coords in order `(x, g)`):
`L = { z | (∏ i, a_i ^ z_i) · x ^ z_x · g ^ z_g = 1 }`. -/
def relationLattice {n : ℕ} (a : Fin n → G) (x g : G) : Set (Fin (n + 2) → ℤ) :=
  { z | eval (base a x g) z = 1 }

/-- Abstract model of the quantum sampling stage — the ONLY quantum↔classical seam.
`GoodSample` is an **explicit predicate field**, never an `axiom`: a downstream
theorem takes a `QuantumOutputModel` as a hypothesis rather than assuming anything
globally. `δ` records the per-sample error radius for the budget bookkeeping. -/
structure QuantumOutputModel (V : Type*) where
  /-- The sample is within `δ` of a dual-lattice coset (abstract here). -/
  GoodSample : V → Prop
  /-- Per-sample error radius (resource/error-budget bookkeeping). -/
  δ : ℝ

/-- Abstract LLL/BKZ lattice-reduction oracle. The reduction itself is treated as a
black box (generated externally, as in `qwe-lean`'s Farkas-certificate pattern);
its approximation **guarantee is carried as a field**, so the general recovery
theorems are stated *relative to* this hypothesis. `Measure` is an abstract size
functional on bases (e.g. the norm of the shortest basis vector). -/
structure LatticeReductionOracle (Basis : Type*) (Measure : Basis → ℝ) where
  /-- The (externally computed) reduced basis. -/
  reduce : Basis → Basis
  /-- Proven approximation factor of the oracle. -/
  approxFactor : ℝ
  /-- The oracle guarantee, as a hypothesis field. -/
  guarantee : ∀ b, Measure (reduce b) ≤ approxFactor * Measure b

end QWEEG
