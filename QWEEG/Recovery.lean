module

public import QWEEG.EncodingSoundness
public import QWEEG.ResourceBudget
public import QWEEG.Examples.Witness

/-!
# QWEEG.Recovery — M3 / T1: post-processing recovery correctness (relative to the oracle)

We prove that the classical post-processing **recovers a valid discrete log**, *conditional
on* two explicit hypotheses (never `axiom`s):

1. the **LLL/BKZ oracle guarantee** — carried as a `structure` field of `RecoveryInstance`:
   when a structured solution exists and there are enough good samples, the oracle returns
   a structured lattice vector `w_{k₀} = (0,…,0,1,-k₀) ∈ L`;
2. the **`GoodSample` output model** (M0's `QuantumOutputModel`), via a cardinality hypothesis
   `goodCount ≥ ⌈√n⌉ + 4`.

`recover` reads the oracle's candidate vector, checks it is structured (`x`-exponent `= 1`),
and returns the negated `g`-exponent. **Theorem T1** then uses **T5** (`T5_encoding_soundness`)
to certify that the returned integer is a genuine discrete log of `x` base `g`.

### What "returns `k`" means w.r.t. the mod-`r` ambiguity
The discrete log is only defined modulo `r = orderOf g`: if `x = g ^ k` then `x = g ^ k'` for
every `k' ≡ k (mod r)`, and each `w_{k'} ∈ L`. We are therefore honest: `recover` returns
**some** valid exponent `k₀` with `x = g ^ k₀` (`T1_recovery_sound`), and for any target
exponent `k` we get `g ^ k₀ = g ^ k`, i.e. `k₀ ≡ k (mod orderOf g)`
(`T1_recovers_discrete_log`). We do not claim `k₀ = k` on the nose.

### Explicit weakening (the oracle guarantee is assumed, not derived)
`RecoveryInstance.guarantee` *assumes* the LLL/BKZ reduction surfaces the structured vector
`w_{k₀}`. This is the standard Ekerå–Gärtner post-processing guarantee (the reduced basis
contains `(0,…,1,-e)`); we do **not** prove that LLL/BKZ achieves it. T1 is a conditional
("relative to the oracle") theorem, exactly as scoped.
-/

@[expose] public section

namespace QWEEG

open scoped BigOperators
open Finset

variable {G : Type*} [CommGroup G]

/-- Index of the `x`-exponent coordinate (second to last). -/
def xIdx (n : ℕ) : Fin (n + 2) := Fin.natAdd n 0

/-- Index of the `g`-exponent coordinate (last). -/
def gIdx (n : ℕ) : Fin (n + 2) := Fin.natAdd n 1

theorem wVec_xIdx (n : ℕ) (k : ℤ) : wVec n k (xIdx n) = 1 := by
  simp [wVec, xIdx, Fin.append_right]

theorem wVec_gIdx (n : ℕ) (k : ℤ) : wVec n k (gIdx n) = -k := by
  simp [wVec, gIdx, Fin.append_right]

/-- Decode a candidate vector: if it is structured (`x`-exponent `= 1`) return the negated
`g`-exponent, else fail. On `w_k` this returns `some k`. -/
def recoverVec (n : ℕ) (v : Fin (n + 2) → ℤ) : Option ℤ :=
  if v (xIdx n) = 1 then some (- v (gIdx n)) else none

theorem recoverVec_wVec (n : ℕ) (k : ℤ) : recoverVec n (wVec n k) = some k := by
  unfold recoverVec
  rw [wVec_xIdx, wVec_gIdx]
  simp

open Classical in
/-- Number of good samples (the M0 `GoodSample` output model, counted). -/
noncomputable def goodCount {V : Type*} {m : ℕ} (model : QuantumOutputModel V)
    (samples : Fin m → V) : ℕ :=
  (univ.filter fun i => model.GoodSample (samples i)).card

/-- A concrete DLP recovery instance: the problem `(a, x, g)`, its `m` samples, the quantum
output model, the oracle's candidate output vector, and — as an explicit field — the
**oracle guarantee**. The guarantee is the only place the LLL/BKZ black box enters. -/
structure RecoveryInstance (G : Type*) [CommGroup G] (n m : ℕ) where
  /-- Fixed "small" generators. -/
  a : Fin n → G
  /-- Target element. -/
  x : G
  /-- Group generator. -/
  g : G
  /-- Quantum output model (carries `GoodSample`). -/
  model : QuantumOutputModel (Fin (n + 2) → ℤ)
  /-- The `m` sampled vectors. -/
  samples : Fin m → (Fin (n + 2) → ℤ)
  /-- The structured vector the LLL/BKZ oracle returns for this instance. -/
  candidate : Fin (n + 2) → ℤ
  /-- **Oracle guarantee (hypothesis field, never an `axiom`).** If a structured solution
  exists in `L` and there are at least `⌈√n⌉ + 4` good samples, the oracle's candidate is a
  structured lattice vector `w_{k₀} ∈ L`. -/
  guarantee :
    (∃ k : ℤ, wVec n k ∈ relationLattice a x g) →
    sqrtCeil n + 4 ≤ goodCount model samples →
    ∃ k₀ : ℤ, candidate = wVec n k₀ ∧ wVec n k₀ ∈ relationLattice a x g

/-- The post-processing recovery map: decode the oracle's candidate vector. -/
def recover {n m : ℕ} (I : RecoveryInstance G n m) : Option ℤ :=
  recoverVec n I.candidate

/-- **T1 (recovery correctness, DLP) — relative to the oracle.** If the instance admits a
discrete log (`∃ k, x = g ^ k`) and has enough good samples, then `recover` returns **some**
valid discrete log `k₀` (`x = g ^ k₀`). Soundness of the decode step is `T5`. -/
theorem T1_recovery_sound {n m : ℕ} (I : RecoveryInstance G n m)
    (hsol : ∃ k : ℤ, I.x = I.g ^ k)
    (hgood : sqrtCeil n + 4 ≤ goodCount I.model I.samples) :
    ∃ k₀ : ℤ, recover I = some k₀ ∧ I.x = I.g ^ k₀ := by
  obtain ⟨k, hk⟩ := hsol
  have hmemk : wVec n k ∈ relationLattice I.a I.x I.g :=
    (T5_encoding_soundness I.a I.x I.g k).mpr hk
  obtain ⟨k₀, hcand, hmem0⟩ := I.guarantee ⟨k, hmemk⟩ hgood
  refine ⟨k₀, ?_, (T5_encoding_soundness I.a I.x I.g k₀).mp hmem0⟩
  unfold recover
  rw [hcand, recoverVec_wVec]

/-- **T1, mod-`r` form.** For any target exponent `k` with `x = g ^ k`, `recover` returns some
`k₀` with `g ^ k₀ = g ^ k`, i.e. `k₀ ≡ k (mod orderOf g)`. -/
theorem T1_recovers_discrete_log {n m : ℕ} (I : RecoveryInstance G n m)
    (k : ℤ) (hk : I.x = I.g ^ k)
    (hgood : sqrtCeil n + 4 ≤ goodCount I.model I.samples) :
    ∃ k₀ : ℤ, recover I = some k₀ ∧ I.g ^ k₀ = I.g ^ k := by
  obtain ⟨k₀, hrec, hx0⟩ := T1_recovery_sound I ⟨k, hk⟩ hgood
  exact ⟨k₀, hrec, by rw [← hx0, hk]⟩

/-! ## Toy smoke test: reuse M1's `Multiplicative (ZMod 5)` instance -/

namespace RecoveryWitness

open QWEEG.Witness

/-- Trivial output model: every sample is good (`δ = 0`). -/
def toyModel : QuantumOutputModel (Fin (0 + 2) → ℤ) where
  GoodSample := fun _ => True
  δ := 0

/-- Five samples, all equal to the structured solution `w_3` (all good). -/
def toySamples : Fin 5 → (Fin (0 + 2) → ℤ) := fun _ => wVec 0 3

/-- A concrete recovery instance for `x = g ^ 3` in `Multiplicative (ZMod 5)`; the oracle
returns `w_3`, and its guarantee is discharged by M1's `wVec3_mem`. -/
def toyInstance : RecoveryInstance G5 0 5 where
  a := a0
  x := x5
  g := g5
  model := toyModel
  samples := toySamples
  candidate := wVec 0 3
  guarantee := fun _ _ => ⟨3, rfl, wVec3_mem⟩

theorem toy_goodCount : goodCount toyModel toySamples = 5 := by
  classical
  unfold goodCount toyModel
  simp

theorem toy_sqrtCeil : sqrtCeil 0 = 0 := by
  simp [sqrtCeil]

/-- **Smoke test.** On the concrete good-sample set, `recover` returns an exponent `k₀` that
is a genuine discrete log of `x5` base `g5` (`g5 ^ k₀ = g5 ^ 3`). -/
theorem recover_toy :
    ∃ k₀ : ℤ, recover toyInstance = some k₀ ∧ g5 ^ k₀ = g5 ^ (3 : ℤ) := by
  refine T1_recovers_discrete_log toyInstance 3 x5_eq ?_
  have h1 : goodCount toyInstance.model toyInstance.samples = 5 := toy_goodCount
  rw [h1]
  simp [toy_sqrtCeil]

/-- The recovered exponent is literally `some 3` here (the oracle returns `w_3`). -/
theorem recover_toy_eq : recover toyInstance = some 3 := by
  unfold recover toyInstance
  exact recoverVec_wVec 0 3

end RecoveryWitness

end QWEEG
