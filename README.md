# QWEEG — Ekerå–Gärtner / Regev lattice-assisted quantum DLP (Lean 4 verification track)

A Lean 4 + Mathlib scaffold that formalizes the **classical** half of the
Regev / Ekerå–Gärtner quantum discrete-logarithm pipeline as a *verification*
track, alongside [`qwe-lean`](https://github.com/HeywoodGeblomi/qwe-lean). Current
state: **M0 scaffold + M1 (T5, encoding soundness) + M2 (T4, resource & error-budget
inequalities) + M3 (T1, recovery
correctness relative to the oracle) + M4 (T2 success
probability + T3 robustness) + M5 (dual-lattice
API + discrete-Gaussian discharge of GoodSample) proved**.

## Stack (mirrors qwe-lean exactly)

- Lean toolchain: `leanprover/lean4:v4.36.0-rc2`
- mathlib (inherited transitively, same rev as qwe-lean): `527b85abc1b6f08038d22339005d98d5233dc7e8`
- `autoImplicit = false`, `relaxedAutoImplicit = false`
- `QEC` (QECLean) is required only to pin the identical mathlib/toolchain the way
  qwe-lean does; **qwe-eg-lean does not import QECLean**. No second conflicting
  mathlib require is added.

## Reproducible check

```bash
lake exe cache get   # mathlib oleans (from the shared on-box cache)
lake build           # expected: zero `sorry`, no errors
lake env lean scripts/Axioms.lean   # #print axioms for the key results
```

## What is proved

- **T5 (encoding soundness, `QWEEG.T5_encoding_soundness`)**: for the explicit DLP
  relation lattice `L` (last two coordinates in order `(x, g)`), the structured
  vector `w_k = (0, …, 0, 1, -k)` satisfies `w_k ∈ L ↔ x = g ^ k`, for all `k : ℤ`
  (`k` unique only modulo `r = orderOf g`). Supporting: `QWEEG.eval_wVec`.
- **Toy witness (`QWEEG.Witness.*`)**: a `decide`-checked instance in
  `Multiplicative (ZMod 5)` (`x = g ^ 3`), lifted through T5 to certify
  `w_3 ∈ L`. Code412-style smoke test of the encoding.

All of the above have `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`,
**zero `sorry`**, **no `native_decide`**, **no `axiom` declarations**.

- **M2 / T4 (`QWEEG/ResourceBudget.lean`)**, pure `ℕ`/`ℝ` arithmetic + a finite-probability union bound:
  - (i) run count: `sqrtCeil n = ⌈√n⌉₊` (sandwiched by `Nat.sqrt`), `runCount n = sqrtCeil n + 4`;
    `run_count_suffices` (`m ≥ d+4+t`, ≤ `t` bad ⇒ ≥ `d+4` good), `run_count_suffices_four`.
  - (ii) error budget: `error_budget_iff` (`(1-η)^(1/m) ≤ p ↔ 1-η ≤ p^m`); union-bound tail
    `tail_le_choose_mul`, robust relaxation `robust_success_ge`
    (`P(≤ t failures) ≥ 1 − C(m,t+1)q^(t+1)`), and the i.i.d. Bernoulli instance
    `bernoulliProd` whose independence hypothesis is *proved* (`bernoulliProd_prob_all`),
    giving `iid_error_budget` and `iid_robust_success_ge`.
  - (iii) gate/qubit bookkeeping: `gateBound`, `regevQubitBound`, `rvQubitBound`,
    `totalGateBound` as **stated** asymptotic bounds with finite arithmetic facts
    (monotonicity, `runCount n ≤ 2√n` for `n ≥ 25`, total gates `≤ 2·n²·log n`).
    **These are stated bounds, not a physical-realization claim**; a `CircuitCostModel`
    carries any assumed `O(·)` bound as a structure field, never an `axiom`.

- **M3 / T1 (`QWEEG/Recovery.lean`)**: `recover` decodes the LLL/BKZ oracle's candidate
  vector (`recoverVec`: check `x`-exponent `= 1`, return negated `g`-exponent). `T1_recovery_sound`
  (conditional on the oracle `guarantee` field of `RecoveryInstance` and on `goodCount ≥ ⌈√n⌉+4`)
  shows `recover` returns **some** valid discrete log `k₀` with `x = g^k₀`; `T1_recovers_discrete_log`
  gives `g^k₀ = g^k` (i.e. `k₀ ≡ k mod orderOf g`). Uses **T5** for the decode soundness. A
  `Multiplicative (ZMod 5)` toy instance (`recover_toy`, `recover_toy_eq`) is the smoke test.
  **Weakening (explicit):** the oracle `guarantee` *assumes* LLL/BKZ surfaces the structured vector
  `w_{k₀}` — the standard Ekerå–Gärtner post-processing hypothesis — it is not derived; and "returns
  `k`" means up to the mod-`r` ambiguity (`r = orderOf g`), never `k₀ = k` on the nose.

- **M4 / T2 + T3 (`QWEEG/SuccessProbability.lean`)**: over the run-outcome space `bernoulliProd m p`,
  with per-outcome instance `instanceOf S ω` (samples, good count and oracle candidate all depend on
  `ω`; `goodCount_eq`, `recover_eq_of_count`, `count_bridge`):
  - `T2_recover_prob_nonrobust`: `p^m ≤ P(recover = some k)` (all runs good, Regev).
  - `T2_recover_prob_robust`: `1 − C(m,t+1)(1−p)^(t+1) ≤ P(recover = some k)` (tolerates `t` bad, EG/RV).
  - `T3_robust_filtering`: `≥ ⌈√n⌉+4` good (others adversarial) ⇒ `recover = some k` (deterministic);
    `T3_robust_recovers_dlog` ties it to a genuine discrete log.
  **Wiring:** the probability is literally over run outcomes; recovery success is *driven by* the
  good-count event (`candidateOf` surfaces `w_k` only when `≥ d+4` good), not hard-wired.
  **Weakenings:** oracle guarantee stays assumed (M3); `GoodSample` is the proxy `v (xIdx n) = 1`;
  EG's `p/4` factor (conditioning on a short augmented-lattice basis) is left as a separate
  hypothesis, not proved — our robust bound is the clean `1 − C(m,t+1)(1−p)^(t+1)`.

- **M5 / dual-lattice + sampling (`QWEEG/DualLattice.lean`, `QWEEG/Sampling.lean`)**:
  - Dual lattice on mathlib's `BilinForm.dualSubmodule`: `dualLattice`, `mem_dualLattice`,
    `dualLattice_antitone`, the `⊆` double-dual (`self_le_flip_dualLattice_dualLattice`,
    `self_le_dualLattice_dualLattice_of_flip`), the **full** `(L*)*=L` for basis lattices
    (`dualLattice_dualLattice_of_basis`), and the coset quotient `M ⧸ L*` (`dualQuotient`,
    `dualQuotientMk_surjective`). All mathlib-backed, proved.
  - Faithful `GoodSample` = closeness to a dual coset (`CloseToCoset`, `closeToCoset_of_mem/_mono`);
    `gaussianWeight` with proved `pos`/`≤ 1`.
  - **Analytic frontier as typed hypotheses** (never `axiom`): `DiscreteGaussianModel` (ρ_s(L),
    η_ε(L), smoothing bound) and `SamplingModel` (Banaszczyk-type `close` field).
  - **Discharge theorem** `SamplingModel.goodSample_of_sampling`: the `close` field ⇒ the
    `QuantumOutputModel.GoodSample` predicate; `proxy_of_sampling` bridges to M4's `modelOf`
    proxy under an explicit named `hdecode` (rounding) hypothesis.
  **Status update:** `hdecode` is now discharged (`QWEEG/Rounding.lean`) and the Banaszczyk tail is
  proved for `ℤⁿ` (`QWEEG/Poisson.lean`, `QWEEG/Banaszczyk.lean`); see "Closing the analytic gap"
  below for exactly what was proved and what remains for general lattices.

## Core definitions (M0)

- `QWEEG.base`, `QWEEG.wVec`, `QWEEG.eval`, `QWEEG.relationLattice` — the lattice `L`.
- `QWEEG.QuantumOutputModel` — the quantum sampling stage as a `structure` whose
  `GoodSample : V → Prop` is an **explicit field, never an `axiom`**. This is the
  single quantum↔classical seam.
- `QWEEG.LatticeReductionOracle` — the LLL/BKZ oracle as a `structure` carrying its
  approximation **guarantee as a field**; the general theorems are stated relative
  to this hypothesis (certificate-checked, not re-implemented — the `qwe-lean`
  Farkas pattern).

## Non-claims

> This is a standalone formalization of the *classical post-processing and
> resource-budget* statements of the Regev / Ekerå–Gärtner quantum DLP. It is NOT
> a classical DLP/factoring solver, and it does NOT formalize quantum circuit
> execution. The quantum circuit's physical/gate-level execution is out of scope;
> only its abstract output distribution / success model enters Lean, as an explicit
> hypothesis (`QuantumOutputModel.GoodSample`), never as an `axiom`. LLL/BKZ/CVP are
> treated as certificate-checked black boxes, not formalized algorithms. Nothing
> here establishes any complexity-theoretic lower bound, nor that the asymptotic
> `Õ(n^{3/2})` quantum gate bound is physically realized.

See `../qwe-eg-lean-scope/SCOPING.md` for the full decomposition, theorem targets
(T1–T5), mathlib gaps, and the staged plan.

## Literature anchors

- Regev (2023), *An Efficient Quantum Factoring Algorithm*, arXiv:2308.06572 (J. ACM 2025).
- Ekerå & Gärtner (2024), *Extending Regev's factoring algorithm to compute discrete
  logarithms*, arXiv:2311.05545 (PQCrypto 2024, LNCS 14772, 211–242).
- Ragavan & Vaikuntanathan (2024), *Space-Efficient and Noise-Robust Quantum
  Factoring*, arXiv:2310.00899 (CRYPTO 2024).
- Ekerå & Håstad (2017), arXiv:1702.00249; Ekerå (2019), arXiv:1905.09084.

## Frontier: real discrete Gaussian (`QWEEG/DiscreteGaussian.lean`)

The M5 `GoodSample` discharge was gated by three named hypotheses. Status after the frontier step:

| Item | Before (M5) | After (frontier) |
|---|---|---|
| (1) `ρ_s(L)`, `η_ε(L)`, smoothing | opaque reals `rho`, `eta` with assumed `rho_pos`, `eta_nonneg`, `smoothing : eta ≤ s` | `rho := rhoSum s pts = ∑' i, exp(-π‖xᵢ‖²/s²)` and `eta := smoothingParam pts ε = sInf {s > 0 \| ρ_{1/s}(pts) ≤ 1+ε}` are **definitions**; `rho_pos` and `eta_nonneg` are **theorems**. Remaining hypothesis: `summable` (proved outright for finite index sets via `rhoSum_summable_of_fintype`; assumed for an infinite lattice). The `smoothing : eta ≤ s` field was dropped because nothing downstream used it. |
| (2) `SamplingModel.close` (Banaszczyk-type tail) | named field | **unchanged**, still a named field (mathlib has no discrete-Gaussian tail bounds or Banaszczyk transference) |
| (3) `hdecode` (rounding) in `proxy_of_sampling` | named hypothesis | **unchanged**, still a named hypothesis |

Proved: `gaussianWeight_pos`, `gaussianWeight_le_one`, `gaussianWeight_zero`, `rhoSum_nonneg`,
`term_le_rhoSum`, `rhoSum_pos`, `rhoSum_summable_of_fintype`, `smoothingParam_nonneg`,
`smoothingSet_subset`, `smoothingParam_antitone`, `DiscreteGaussianModel.rho_pos`,
`DiscreteGaussianModel.eta_nonneg`. All depend only on `propext, Classical.choice, Quot.sound`.

Non-claims: `pts` is a family of *norms* of lattice points (we don't prove it enumerates a
`ZLattice`). `smoothingParam` uses `ρ_{1/s}` over the given points, the primal-side stand-in for
Micciancio–Regev's dual-lattice `ρ_{1/s}(L*∖{0}) ≤ ε`; it is not tied to `dualLattice`. Nothing
proves `η_ε` is finite or that the set is nonempty for a real lattice. Items (2) and (3) were open after this step; see the next section.

## Closing the analytic gap: rounding + Banaszczyk (`Rounding.lean`, `Poisson.lean`, `Banaszczyk.lean`)

| Item | Before | After |
|---|---|---|
| (3) `hdecode` (rounding) in `proxy_of_sampling` | named hypothesis | **discharged.** `hdecode_of_structured` proves it from (i) every coset representative is structured (`c (xIdx n) = 1`) and (ii) `δ < 1` (the packing bound for `ℤ`: distinct integers are at distance `≥ 1`). `proxy_of_sampling_structured` is `proxy_of_sampling` with no `hdecode`. Also proved: nearest-integer rounding `round_eq_of_abs_sub_lt_half`, vector rounding `roundVec_eq_of_norm_sub_lt_half` (sup-distance `< 1/2` ⇒ rounds to exactly `c`), decoding uniqueness under `2δ`-separation `closeToCoset_unique`, and the real-sample bridge `goodSample_roundVec`. (i)/(ii) are explicit preconditions: without them the statement is false. |
| (2) `SamplingModel.close` (Banaszczyk tail) | named field | **proved for `ℤⁿ`**, and (next section) the tail bound is **proved for every lattice `L = B·ℤⁿ`**. See below. |
| (1') full-lattice `summable` | assumed for infinite index | **proved for `ℤⁿ`** (`rhoSum_eucl_summable`; `zLatticeModel` has no assumed field). Still a field for an abstract `pts`. |

**Poisson summation (`Poisson.lean`).** From mathlib's 1-D Gaussian Poisson summation
`Real.tsum_exp_neg_mul_int_sq` (Fourier self-duality of the Gaussian): `θ(a/4) ≤ 2θ(a)`
(`theta1_quarter_le`); the `n`-dimensional Euclidean theta sum over `ℤⁿ` is summable and equals
`θ(a)ⁿ` (`thetaN_spec`, induction over `Fin.consEquiv`); hence **`ρ_{2s}(ℤⁿ) ≤ 2ⁿ ρ_s(ℤⁿ)`**
(`rhoSum_two_mul_le`).

**Banaszczyk (`Banaszczyk.lean`).** With `farSet n s pts = {x : n·s² < ‖x‖²}` and
`tailMass n s pts = ρ_s(L \ √n·s·B)`:
- `tailMass_le_of_doubling` / `banaszczyk_of_doubling`: for **any** family of lattice-point norms
  satisfying `MassDoubling n s pts` (`ρ_{2s}(L) ≤ 2ⁿ ρ_s(L)` + summability at `2s`),
  `ρ_s(L \ √n·s·B) ≤ (2e^{-3π/4})ⁿ ρ_s(L) ≤ 2⁻ⁿ ρ_s(L)` (scaling trick with `t = 1/4`).
- `banaszczyk_Zn`: **`ρ_s(ℤⁿ \ √n·s·B) ≤ 2⁻ⁿ ρ_s(ℤⁿ)` for every `s > 0`, fully proved.**
- `gaussProb_not_far_ge`: `Pr_{e∼D_{ℤⁿ,s}}[‖e‖₂ ≤ √n·s] ≥ 1 − 2⁻ⁿ`.
- `GaussianSamplingModel` (sample = `center + e`, `e ∼ D_{ℤⁿ,s}`, no analytic field):
  `goodProb_ge` (`Pr[CloseToCoset D (√n·s) sample] ≥ 1 − 2⁻ⁿ`), `toSamplingModel` (a
  `SamplingModel` whose `close` field is **proved**: `sampled` is the typical set `‖e‖₂ ≤ √n·s`),
  `sampled_prob_ge` (that set has probability `≥ 1 − 2⁻ⁿ`), and `proxy_prob_ge` (end-to-end with
  the rounding discharge: structured representatives and `√(n+2)·s < 1` ⇒ the M4 `GoodSample`
  proxy holds with probability `≥ 1 − 2^{-(n+2)}`). **Superseded** by the real-valued
  decoder (`RealDecoder.lean`, `recover_prob_ge` / `recover_prob_ge_int`); kept unchanged under
  its old name.

**Honest scope / what remains.**
- The original `close` field said *every* sample is close. For a Gaussian error that is false
  (unbounded support), so it is not literally provable. It is replaced by the probabilistic
  theorem, and `close` holds as a theorem on the typical set, which has probability `≥ 1 − 2⁻ⁿ`.
  The generic `SamplingModel` structure keeps its field for backward compatibility.
- At this step, the fully proved case was `ℤⁿ` and general lattices reduced to `MassDoubling`.
  **Both are now closed for every `L = B·ℤⁿ`**, along with the shifted-coset bound and the coset
  tail (see the next section). In the toy proxy, `√(n+2)·s < 1` makes the integer error almost always `0`. That
  condition is what the integer rounding needs; it does not describe Regev's real-valued regime.
  (Since replaced: see "Real-valued decoding" below.)

## General lattices: coset bound, mass doubling, Banaszczyk (`LatticeGaussian.lean`, `PoissonZn.lean`)

A lattice is `GLattice E n`: an additive map `φ : ℤⁿ →+ E` into a real inner-product space with
coercivity `‖z‖₂² ≤ K‖φ z‖²` and covering radius `R` (`∀ c, ∃ y, ‖c + φ y‖ ≤ R`).
`GLattice.ofEquiv B` builds one for **every invertible `B : ℝⁿ ≃L[ℝ] ℝⁿ`** (`L = B·ℤⁿ`, with
`K = ‖B⁻¹‖² + 1` and `R = ‖B‖·√n` proved), so the theorems below hold for every full-rank lattice
in `ℝⁿ` with **no analytic hypotheses**.

| Statement | Status |
|---|---|
| summability of `ρ_s(L + c)` for every `s ≠ 0`, `c` (`GLattice.summable_mass`) | **proved** |
| shifted-coset bound `ρ_s(L + c) ≤ ρ_s(L)` (`GLattice.mass_le_mass_zero`, `mass_coset_le_BZn`) | **proved** |
| `MassDoubling`: `ρ_{2s}(L) ≤ 2ⁿ ρ_s(L)` (`GLattice.rhoSum_two_mul_le`, `GLattice.massDoubling`, `massDoubling_BZn`) | **proved (former residue discharged)** |
| Banaszczyk `ρ_s(L ∖ √n·s·B) ≤ 2⁻ⁿ ρ_s(L)` (`GLattice.banaszczyk`, `banaszczyk_BZn`), via `banaszczyk_of_doubling` | **proved, hypothesis-free** |
| coset tail `ρ_s((L + c) ∖ √n·s·B) ≤ 2⁻ⁿ ρ_s(L)` (`GLattice.banaszczyk_coset`) | **proved** |
| shifted Poisson identity on `ℤⁿ`: `∑_z exp(-π‖z+c‖²/s²) = sⁿ ∑_w e^{2πi⟨w,c⟩} exp(-π s²‖w‖²)` (`poisson_shift_Zn`) | **proved** |
| shifted Poisson identity for general `L`: `ρ_s(L+c) = sⁿ/det(L) ∑_{w∈L*} e^{2πi⟨w,c⟩} ρ_{1/s}(w)` | **proved** for `L = B·ℤⁿ`, every invertible `B` (`poissonFor_general`, `PoissonGeneral.lean`; not needed for the rows above) |

**How the coset bound is proved (no Fourier analysis on `L`).** We use an elementary route instead
of `n`-D Poisson over `L`:
1. **Parallelogram identity** (`mass_mul_mass`). Reindex `ℤⁿ × ℤⁿ ≃ {0,1}ⁿ × ℤⁿ × ℤⁿ` by
   `(x, y) = (p + q + a, p − q)` (`pairEquiv`) and apply `‖X‖² + ‖Y‖² = ½‖X+Y‖² + ½‖X−Y‖²`. This gives
   `ρ_s(L+c)·ρ_s(L+c') = ∑_{a∈{0,1}ⁿ} A_a(c+c')·A_a(c−c')`, where the `A_a` are half-lattice
   coset sums at width `√2·s`.
2. **Cauchy–Schwarz** over `a` gives `ρ_s(L+c)⁴ ≤ ρ_s(L+2c)·ρ_s(L)³` (`mass_pow_four_le`).
3. **Sup argument.** `L`-periodicity and the covering radius bound all `ρ_s(L+c)` uniformly
   (`mass_le_uniform`). If `M = sup_c ρ_s(L+c) > ρ_s(L)`, step 2 at a near-maximiser contradicts
   `M`, so `ρ_s(L+c) ≤ ρ_s(L)`.
4. **Mass doubling** follows by splitting `ℤⁿ = ⋃_{a∈{0,1}ⁿ} (2ℤⁿ + a)` (`splitEquiv`):
   `ρ_{2s}(L) = ∑_a ρ_s(L + φ(a)/2) ≤ 2ⁿ ρ_s(L)`.

**Normalization check for the `ℤⁿ` Poisson identity.** With `gaussianWeight s r = exp(-π r²/s²)` we
have `ρ_{1/s}(w) = exp(-π s²‖w‖²)`, `det ℤⁿ = 1` and `(ℤⁿ)* = ℤⁿ`, so `poisson_shift_Zn` is exactly
`ρ_s(ℤⁿ + c) = sⁿ/det(ℤⁿ) · ∑_{w∈(ℤⁿ)*} e^{2πi⟨w,c⟩} ρ_{1/s}(w)`. It is proved from mathlib's
1-D `Complex.tsum_exp_neg_quadratic` (`poisson_shift_1d`) and a product formula for `tsum` over
`Fin n → ℤ` (`tsum_pi_prod`).

**What remains / honest scope.**
- The Poisson identity itself is proved only for `ℤⁿ`. For a non-orthogonal `B` it would need
  `n`-D Poisson summation for non-separable Gaussians (Fourier series on the `n`-torus, or the
  Fourier transform of `exp(-π xᵀQx)`). Nothing in this repo depends on it now.
- (Since closed: the probability layer now runs over general lattices; see the next section.)
- (Since closed: the toy-regime condition `√(n+2)·s < 1` is replaced by the real-valued
  decoding radius `√n·s < λ/2`; see "Real-valued decoding" below.)

## Probability layer over general lattices (`LatticeSampling.lean`)

The error of a sample is a discrete Gaussian `D_{L+c,s}` over a coset of any `GLattice`, in
particular `L = B·ℤⁿ` via `GLattice.ofEquiv B` / `LatticeSamplingModel.ofEquiv`. An index
`z ∈ ℤⁿ` gives the error `φ z + c`, with weight `exp(-π‖φ z + c‖²/s²)`.

**Interface (the shape later steps build on).**
- `GLattice.cosetProb L s c S`: the probability of an index set `S` under `D_{L+c,s}`.
  `GLattice.farIdx L s c` is the far set `{z : ‖φ z + c‖ > √n·s}`.
- `LatticeSamplingModel E n`:
  - fields: `L` (a `GLattice`), `shift`, `dualCoset : Set E`, `center ∈ dualCoset`, `s > 0`, `eps > 0`;
  - derived: `sample z = center + (φ z + shift)`, `radius = √n·s`, `prob = L.cosetProb s shift`,
    `massRatio = ρ_s(L)/ρ_s(L+shift) ≥ 1`, and the typical set `typical = (farIdx)ᶜ`.

**Theorems (no analytic hypotheses).**
- `GLattice.cosetProb_not_far_ge`: `Pr_{D_{L+c,s}}[‖e‖ ≤ √n·s] ≥ 1 − 2⁻ⁿ·ρ_s(L)/ρ_s(L+c)`, from
  `GLattice.banaszczyk_coset`.
- Clean forms:
  - `…_zero` (centered `D_{L,s}`: `≥ 1 − 2⁻ⁿ`);
  - `…_of_mem` (shift in `L`: `≥ 1 − 2⁻ⁿ`);
  - `…_of_mass_ge` (given `ρ_s(L+c) ≥ β·ρ_s(L)`: `≥ 1 − 2⁻ⁿ/β`).
- `LatticeSamplingModel`:
  - `goodProb_ge`, `goodProb_ge_of_shift_zero`, `goodProb_ge_of_shift_mem`, `goodProb_ge_of_mass_ge`;
  - `toSamplingModel`, whose `close` field is **proved**, and `sampled_prob_ge`;
  - the decoder-generic `prob_ge_of_decode`: any `Good : E → Prop` implied by
    `CloseToCoset dualCoset radius` holds with probability `≥ 1 − 2⁻ⁿ·massRatio`.

**`ℤⁿ` layer = specialization.** `GLattice.std n = GLattice.ofEquiv (refl)`. Then
`gaussProb_eq_cosetProb : gaussProb n s S = (GLattice.std n).cosetProb s 0 S`, and
`gaussProb_not_far_ge` is now derived from `cosetProb_not_far_ge_zero`. `GaussianSamplingModel`,
`goodProb_ge`, `toSamplingModel`, `sampled_prob_ge` and `proxy_prob_ge` keep their names and
statements, so nothing downstream changed. The `ℤⁿ` model still measures closeness in the
`ℤ`-vector sup norm that the integer-rounding step `hdecode_of_structured` needs. The regime
(`√(n+2)·s < 1`, integer errors) is unchanged.

**Gap.** For a shift `c ∉ L`, the bound carries the factor `ρ_s(L)/ρ_s(L+c) ≥ 1`. Removing it
requires a smoothing-parameter lower bound `ρ_s(L+c) ≥ β·ρ_s(L)` (for `s ≥ η_ε(L)`,
`β = (1−ε)/(1+ε)`). That is now proved for every `L = B·ℤⁿ` from the Poisson identity
(see "Eliminating `β`" below). The `…_of_mass_ge` forms are kept for arbitrary `GLattice`s.

## Real-valued decoding, end to end (`RealDecoder.lean`)

The sample is `v = center + e ∈ E` with a **real-valued** error `e ∼ D_{L+shift,s}` over any
`GLattice` (e.g. `B·ℤⁿ`). It is decoded by a bounded-distance decoder, read out to an integer
vector, and turned into `k` by `recoverVec`.

- `bddDecode D δ v`: some `c ∈ D` with `‖v − c‖ ≤ δ` if one exists (`Classical.choose`), else `none`.
  `bddDecode_some` / `bddDecode_spec` give its specification.
- `bddDecode_eq_of_close` (**decoder correctness**): if distinct points of `D` are `≥ λ` apart and
  `2δ < λ`, then every `v` with `‖v − c‖ ≤ δ`, `c ∈ D`, decodes to exactly `c`
  (via `closeToCoset_unique`).
- `decodeRead D δ read v = (bddDecode D δ v).map read`, `recoverReal = decodeRead … >>= recoverVec m`.
- `LatticeSamplingModel.decode_sample` / `decode_prob_ge`: on the typical set
  `‖e‖ ≤ √n·s` the decoder returns the true center, so
  `Pr[bddDecode = some center] ≥ 1 − 2⁻ⁿ·massRatio`.
- `LatticeSamplingModel.recover_prob_ge` (**end to end**): with `hsep` (separation `λ` of
  `dualCoset`), `hrad : 2·radius < λ` (i.e. **`√n·s < λ/2`**) and `hk : read center = w_k`,
  `Pr[recoverReal … sample = some k] ≥ 1 − 2⁻ⁿ·ρ_s(L)/ρ_s(L+shift)`.
  - `…_of_shift_mem`: centered or lattice shift gives `≥ 1 − 2⁻ⁿ`;
  - `…_of_mass_ge`: given `ρ_s(L+shift) ≥ β·ρ_s(L)`, gives `≥ 1 − 2⁻ⁿ/β`.
- `LatticeSamplingModel.proxy_prob_ge_real`: wired through `prob_ge_of_decode`. If every coset
  point reads out with `x`-coordinate `1`, the decoded readout satisfies the M4
  `(modelOf m).GoodSample` proxy with probability `≥ 1 − 2⁻ⁿ·massRatio`. No separation is needed.
- **Integer coset points** in `ℝ^{m+2}` (`dualCoset = intVec '' S`, `readRound` = coordinatewise
  rounding): separation `λ = 1` is **proved** (`one_le_norm_intVec_sub`, `intVec_image_sep`), and
  `readRound (intVec w) = w`. `recover_prob_ge_int` (+ `_of_shift_mem`) then needs only
  `√n·s < 1/2` and `center = intVec w_k`. The lattice error is genuinely real-valued: it is never
  assumed to be integral or almost always `0`.

**What this supersedes.** `GaussianSamplingModel.proxy_prob_ge` (integer errors,
`√(n+2)·s < 1`, which forces the error to be `0` almost always) is superseded by
`recover_prob_ge_int` / `recover_prob_ge`. It is kept under its old name and is not a
specialization of the new theorems, because it measures closeness in the `ℤ`-vector sup norm.

**Residual hypotheses (all explicit).**
- The mass ratio. It is `1` for lattice shifts; otherwise it is the hypothesis
  `ρ_s(L+shift) ≥ β·ρ_s(L)` (`…_of_mass_ge`). For `L = B·ℤⁿ` it is discharged by smoothing
  (see "Eliminating `β`" below).
- `hsep`: the minimum separation `λ` of the coset set. It is a hypothesis in the general theorem
  and proved (`λ = 1`) for integer coset points.
- `hk : read center = w_k`: what the readout of the true center means. It is definitional for the
  integer instance (`readRound_intVec`).

## The Regev/EG coset, instantiated (`RegevCoset.lean`)

This section discharges both preconditions of `recover_prob_ge` (`hsep` and `hk`) for a
**real-valued embedding of the DLP relation lattice** `L = relationLattice a x g ⊆ ℤ^{m+2}`.

- **Embedding.** `embed B t u = B·u + t ∈ ℝ^{m+2}`, for any invertible linear `B` (a scaling `R·I`,
  a basis matrix, …) and offset `t`. The coset set is
  `regevCoset a x g B t = embed B t '' relationLattice a x g`, and the center is `embed B t (wVec m k)`.
- **`hk`, proved.** The readout is `readEmbed B t v = round(B⁻¹(v − t))` (inverse basis, then
  rounding), and `readEmbed_embed : readEmbed B t (embed B t u) = u`. So
  `read center = wVec m k` holds exactly.
- **`hsep`, proved with an explicit `λ`.** `embedSep B = ‖B⁻¹‖⁻¹`, and `embedSep_le` /
  `embed_image_sep` show that distinct embedded points are `≥ ‖B⁻¹‖⁻¹` apart. This uses
  `‖u − u'‖₂ ≥ 1` for distinct integer vectors and `‖u − u'‖ ≤ ‖B⁻¹‖·‖B(u − u')‖`. For a general
  `GLattice` coset, coercivity gives `1/√K` (`GLattice.sep_le`). For `ofEquiv B`, the bound
  `1/√(‖B⁻¹‖²+1) ≤ ‖B⁻¹‖⁻¹` (`inv_sqrtK_le_embedSep`) shows that the operator-norm `λ` is the sharper one.
- **Membership and T5.** `embed_wVec_mem`: `x = g^k ⇒ center ∈ regevCoset`. `dlog_of_mem` /
  `dlog_of_model`: conversely, any model with this coset and center has `x = g^k` (T5 plus
  injectivity of `embed`).
- **Model.** `regevModel B t a x g L shift hx s hs eps heps`: error `D_{L+shift,s}` over any
  `GLattice` `L` of rank `n`, with the coset set and center above.
- **End to end.** `regev_recover`: if `2·√n·s < ‖B⁻¹‖⁻¹`, then
  `Pr[recoverReal (regevCoset …) (√n·s) (readEmbed B t) sample = some k] ≥ 1 − 2⁻ⁿ·massRatio`.
  - `_of_shift_mem`: centered or lattice shift gives `≥ 1 − 2⁻ⁿ`;
  - `_of_mass_ge`: `ρ_s(L+shift) ≥ β·ρ_s(L)` gives `≥ 1 − 2⁻ⁿ/β`.
- **The general-`S` form** is `embed_recover`, for any coset `embed B t '' S`. The case `B = id`,
  `t = 0` gives `embed_recover_id`, which has exactly the statement of `recover_prob_ge_int`
  (`embedSep id = 1`, `readEmbed id 0 = readRound`).

**Remaining hypotheses.**
- `2·√n·s < ‖B⁻¹‖⁻¹`: the decoding-radius condition, with explicit `λ`.
- The mass ratio. It is `1` for a centered or lattice shift. Otherwise it is the `β` hypothesis,
  which `regev_recover_smooth` replaces by `IsSmooth B' ε s` for any `L = B'·ℤⁿ`.
- `hx : x = g^k`: the model-level fact that `k` is the discrete log being recovered. It is needed
  only to build the model (so that the center lies in the coset set), and `dlog_of_model` shows
  that it is forced by any such model anyway.
- The center being `embed B t (wVec m k)`. This is the definition of the encoding, so it holds by
  `rfl` in `regevModel`; in `embed_recover` it is the hypothesis `hc`.

**Weakenings relative to the real Regev/EG setting (honest scope).**
- **Single-sample decoding onto the primal relation lattice.** In Regev/EG the quantum samples lie
  near points of `L*/ℤ^{d+1}` (the dual lattice mod `ℤ`). `L`, and then `w_k` as a short vector in
  `L`, are recovered from many samples by lattice reduction. Here one sample is modeled as
  `embed(w_k) + e` and decoded onto the embedded **primal** relation lattice: this is the M4
  `GoodSample` abstraction made real-valued. The multi-sample reduction step is still the LLL/BKZ
  oracle hypothesis in `Recovery.lean` (`RecoveryInstance.guarantee`). The dual-coset geometry is
  modelled separately, in `DualCoset.lean` (see below).
- **Conservative spacing.** `λ = ‖B⁻¹‖⁻¹` lower-bounds the minimum distance of all of
  `B·ℤ^{m+2}`, not of the sparser `B·L`. It is valid but can be far from `λ₁(B·L)`. It uses no group
  structure beyond T5.
- **No coupling between `B` and the error lattice.** The error is `D_{L+shift,s}` over an arbitrary
  `GLattice` `L` of rank `n`. The theorem does not require the error lattice to be the specific
  one the quantum circuit induces.

## Eliminating `β`: smoothing over the dual lattice (`Smoothing.lean`, `PoissonDiag.lean`, `PoissonGeneral.lean`)

Convention: `ρ_s(r) = gaussianWeight s r = exp(-π r²/s²)`, so `ρ_{1/s}(w) = exp(-π s²‖w‖²)`. For
`L = B·ℤⁿ` (`GLattice.ofEquiv B`), the dual is `L* = B^{-T}ℤⁿ`, with `dualVec B w = (B⁻¹)† w`
(adjoint) and `dualPts B w = ‖B^{-T}w‖`. `absDet B = |det B|`.

- **`PoissonFor B`** (a `Prop`) is the general-`B` Poisson identity:
  `ρ_s(L + c) = sⁿ/|det B| · ∑_{w∈ℤⁿ} e^{2πi⟨B^{-T}w, c⟩} ρ_{1/s}(B^{-T}w)` for all `s > 0`, `c`.
  It is the exact statement whose `B = id` case is `poisson_shift_Zn`.
- **Smoothing.** `IsSmooth B ε s :⇔ ρ_{1/s}(L*) ≤ 1 + ε`, i.e. `ρ_{1/s}(L* ∖ {0}) ≤ ε`.
  `dualSmoothing B ε = smoothingParam (dualPts B) ε` is the existing `η_ε` applied to the dual points.
  `isSmooth_of_lt`: `η_ε < s` ⇒ `IsSmooth`, provided `η_ε`'s defining set is nonempty.
  `IsSmooth.mono`: smoothing is upward closed in `s`.
- **Consequences of `PoissonFor B`, all proved** (`poisson_bounds` is the generic
  real-part argument):
  - `PoissonFor.mass_zero`: `ρ_s(L) = sⁿ/|det B| · ρ_{1/s}(L*)`;
  - `PoissonFor.mass_mem_Icc`: `ρ_s(L+c) ∈ [1−ε, 1+ε]·sⁿ/|det B|`;
  - `PoissonFor.mass_ge`: `ρ_s(L+c) ≥ (1−ε)/(1+ε)·ρ_s(L)`, for every `c`.
- **Wiring (no `β`).** `LatticeSamplingModel.goodProb_ge_of_smooth`, `…recover_of_smooth`, and
  `regev_recover_of_smooth` give `≥ 1 − 2⁻ⁿ·(1+ε)/(1−ε)` for **every** shift. Their only extra
  hypotheses are `PoissonFor B`, `ε < 1`, and `IsSmooth B ε s`.
- **Discharged for diagonal `B`.** `poissonFor_diag b hb : PoissonFor (diagEquiv b hb)` for every
  `b` with `bᵢ ≠ 0`. This covers ℤⁿ, scaled ℤⁿ and axis-aligned boxes. The proof:
  - `poisson_shift_diag`, the separable identity with per-coordinate widths `s/|bᵢ|`;
  - `det_diagEquiv`, `det = ∏ bᵢ`;
  - `dualMap_diagEquiv`, `B^{-T} = diag(1/b)`.

  So `goodProb_ge_diag`, `mass_ge_diag` and `regev_recover_diag` are fully `β`-free.
- **Discharged for every invertible `B`** (`PoissonGeneral.lean`):
  `poissonFor_general B : PoissonFor B`. The proof:
  - periodize `x ↦ ρ_s(Bx + c)` over `ℤⁿ` (`perB`; continuous by local domination);
  - descend it to `UnitAddTorus (Fin n)` (`perT`);
  - compute its Fourier coefficients (`mFourierCoeff_perT`). This uses the cube tiling
    `integral_unfold`, the Gaussian Fourier transform `fourier_gaussian_B` and the change of
    variables `integral_comp_B`;
  - sum the absolutely convergent Fourier series at `0` (`hasSum_mFourier_series_apply_of_summable`).

  Hence `mass_ge_of_smooth`, `mass_Icc_of_smooth`, `LatticeSamplingModel.goodProb_ge_smooth` and
  `regev_recover_smooth` have **no** Poisson or `β` hypothesis, for any error lattice `B'·ℤⁿ`.

**Remaining gaps (honest).**
- `η_ε` bridge: `isSmooth_of_lt` needs the defining set of `η_ε` to be nonempty and gives only
  `s > η_ε` (not `s ≥ η_ε`). The main theorems take `IsSmooth B ε s` directly, which is
  exactly the defining condition.

## Dual-coset geometry `L*/ℤⁿ` (`DualCoset.lean`)

**Modelling choice (explicit).** The QFT amplitudes are **not** modelled. A Regev/EG sample is the
real vector `u = y + e`, read modulo `ℤⁿ`. Its parts are independent:
- `y = B^{-T}w ∈ L*` with `w ∼ D_{L*,σ}`, the centered discrete Gaussian on the dual
  `L* = B^{-T}ℤⁿ` of the primal `L = B·ℤⁿ`. This is the Gaussian envelope of the QFT output;
- `e = P z + c` with `z ∼ D_{Λ+c,s}`, a discrete Gaussian perturbation on a grid coset `Λ + c`,
  `Λ = P·ℤⁿ`. `P` is any invertible map, e.g. a fine grid `(1/R)·I` or `dualEquiv B`.

`DualCosetModel` holds `B, σ, P, c, s`. The joint law on index pairs `(w, z)` is the product
weight `D_{L*,σ}(w)·D_{Λ+c,s}(z)`. It is stated as `wt`/`prob`, with `prob_univ = 1` and the Fubini
form `prob_eq`.

- **(a) Concentration near `L*` modulo `ℤⁿ`.** `CloseMod D r u :⇔ ∃ y ∈ D, ∃ z ∈ ℤⁿ, ‖u − (y+z)‖ ≤ r`,
  and `closeMod_add_int` shows that it depends only on `u mod ℤⁿ`.
  - `closeMod_prob_ge`: if `s` is `ε`-smoothing for `Λ` (`IsSmooth P ε s`, `ε < 1`), then
    `Pr[CloseMod L* (√n·s) u] ≥ 1 − 2⁻ⁿ·(1+ε)/(1−ε)`.
  - `closeMod_prob_ge_zero`: `≥ 1 − 2⁻ⁿ` when `c = 0`.
  - The proof applies Banaszczyk to the grid coset (`cosetProb_typ_smooth`, with `β` removed by
    `mass_ge_of_smooth`) inside every `w`-fibre (`prob_ge_of_fibre`).
- **(b) Coset uniformity.** Assume `ℤⁿ ⊆ L*` (`hZ`, i.e. `L ⊆ ℤⁿ`, as for the relation lattice).
  - `classProb_eq`: the class `y₀ + ℤⁿ` of `L*/ℤⁿ` has `D_{L*,σ}`-mass `ρ_σ(ℤⁿ+y₀)/ρ_σ(L*)`.
  - Suppose `σ` is `ε`-smoothing for `ℤⁿ` (`IsSmooth (refl) ε σ`, i.e. `ρ_{1/σ}(ℤⁿ) ≤ 1+ε`). Then
    `mass_Icc_of_smooth` (that is, `poissonFor_general` for `B = id`) gives:
    - `classProb_mem`: every class mass lies in `[1−ε, 1+ε]·σⁿ/ρ_σ(L*)`;
    - `classProb_ratio`: any two class masses are within ratio `(1−ε)/(1+ε)`;
    - `classProb_avg`: each class mass is within `[(1−ε)/(1+ε), (1+ε)/(1−ε)]` of the average over
      any finite nonempty family of classes.
  - **Finite form (`DualCosetFin.lean`), for an integral `L`:** see "Integral basis" below —
    `classProb_uniform` sharpens the average to `1/|det B|` over the actual `|det B|` classes.

**Weakenings, stated.**
- No QFT amplitude model: the law `y + e` is the standard idealization of the Regev/EG output.
  The coupling between `σ`, `s` and the circuit parameters is not derived.
- The perturbation is a discrete Gaussian on a grid coset, not a continuous Gaussian.
- `classProb_avg` uses any finite family of classes. For an **integral** `L` the finite,
  `|det B|`-class form is proved in `DualCoset`Fin (`classProb_uniform`); see below.
- Smoothing is a hypothesis (`IsSmooth …`), exactly the defining condition `ρ_{1/s}(Λ*) ≤ 1+ε`.


## Integral basis, `ℤⁿ ⊆ L*`, and `|L*/ℤⁿ| = |det B|` (`IntegralBasis.lean`, `DualCosetFin.lean`)

This ties the dual-coset geometry to the DLP relation lattice and makes the coset count exact.

- **`IsIntegral B :⇔ ∀ z, ∃ y, B (intVec z) = intVec y`** — `L = B·ℤⁿ ⊆ ℤⁿ` is an integral lattice.
  From it:
  - `dualIdx B : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)` is the integer matrix of `Bᵀ`, with
    `intVec_dualIdx : B^{-T}` sends integer vectors to `intVec (dualIdx ·)` and
    `det_dualIdx : (det (dualIdx B) : ℝ) = det B`.
  - **`int_sub_dual : ∀ z, ∃ w, dualVec B w = intVec z`** — i.e. `ℤⁿ ⊆ L*`. This discharges the
    `hZ` hypothesis of the dual-coset uniformity theorems.
  - **`card_dual_quot : (Nat.card ((Fin n → ℤ) ⧸ range (dualIdx B)) : ℝ) = absDet B`** — the number
    of classes of `L*/ℤⁿ` (in dual coordinates) is finite and equals `|det B|`, via mathlib's
    `Submodule.natAbs_det_equiv` (Smith normal form). `classes_iff` identifies the classes:
    `B^{-T}w − B^{-T}w' ∈ ℤⁿ ↔ w − w' ∈ range (dualIdx B)`.
- **Finite coset uniformity (`DualCosetFin.lean`).** For a complete set of representatives
  `reps : Fin N → ℤⁿ` of `ℤⁿ / range(Bᵀ)` (`IsReps`):
  - `classProb_sum`: `∑ j, classProb (B^{-T} reps j) = 1`;
  - `card_reps_eq_det`: `(N : ℝ) = |det B|`;
  - **`classProb_uniform`**: with `σ` `ε`-smoothing for `ℤⁿ`, each class has probability in
    `[(1−ε)/(1+ε)·1/|det B|, (1+ε)/(1−ε)·1/|det B|]`.
- **`RelBasis a x g`** bundles an invertible `B` with `maps`/`onto` witnessing that `B` sends
  `ℤ^{m+2}` **bijectively onto `relationLattice a x g`** (embedded by `intVec`). Then:
  - `RelBasis.isIntegral` and `RelBasis.hZ` are derived (not assumed);
  - `RelBasis.model σ … P c s …` is the dual-coset model whose primal lattice is the relation
    lattice;
  - `RelBasis.model_closeMod` / `RelBasis.model_uniform` are stage-1 (a)/(b) for that model, with
    `hZ` discharged;
  - `RelBasis.regev_dual_multi_recover` is the rewired multi-sample end-to-end theorem: the
    `B`-to-relation-lattice link is now the structure `R`, not an unstated assumption.

**Remaining hypotheses and weakenings (honest).**
- `IsReps`/`RelBasis.model_uniform` take a complete set of representatives as input. We prove it has
  `|det B|` members (`card_reps_eq_det`) but do not construct one; its existence is standard
  (`ℤⁿ/range(Bᵀ)` is a finite group of order `|det B|`).
- `RelBasis` asserts `B·ℤ^{m+2}` is exactly `relationLattice a x g`. *(Update: an explicit `B` is now
  built when every `aᵢ ∈ ⟨g⟩` and `g` has finite order; see A6. The general case is still open.)*
  We do not build such a `B` for an arbitrary DLP instance; constructing the quantum-induced error basis is out of scope (the reduction
  contract of `MultiSample` is still assumed — items 2 and 3).
- Everything in the dual-coset modelling choice above (no QFT amplitudes, i.i.d. samples, discrete
  grid perturbation, smoothing as a hypothesis) still applies.

## Multi-sample reduction (`MultiSample.lean`)

- **`K` independent samples.** `DualCosetModel.pmf`/`meas` is the single-sample law as a `PMF`
  and as a probability measure, with `meas_apply : meas S = ofReal (prob S)`.
  `jointProb K S` is the probability under the product measure
  `Measure.pi (fun _ : Fin K => meas)`.
- **Joint good-sample bound.**
  - `pi_all_ge` (generic) and `joint_all_ge` (product form): if one sample is good with
    probability `≥ 1 − p` and `p ≤ 1`, then all `K` samples are good with probability
    `≥ (1 − p)^K`.
  - `joint_all_ge_union` (union-bound form): `≥ 1 − K·p`, for any `p`.
- **`ReductionOracle m K a x g D r`: the typed contract for lattice reduction.**
  - `reduce : (Fin K → ℝ^{m+2}) → Option ℤ^{m+2}` is the classical post-processing.
  - `spec`: if `∃ k, x = g^k` and every sample is within `r` of `D` modulo `ℤ^{m+2}`, then
    `reduce` returns `some (w_{k₀})` with `w_{k₀} ∈ relationLattice a x g`.
  - `recover = reduce >>= recoverVec`. `recover_sound` (via T5) shows that the result is a valid
    discrete log.
  - On the Regev path this replaces T1's `RecoveryInstance.guarantee`. T1 is kept unchanged.
- **End to end.** Take `M : DualCosetModel (m+2)` and `O : ReductionOracle m K a x g L* (√(m+2)·s)`,
  assume grid smoothing `IsSmooth M.P ε M.s` with `ε < 1`, and set `p = 2^{-(m+2)}·(1+ε)/(1−ε)`.
  - `regev_multi_recover`: `Pr[recover returns some k₀ with x = g^k₀] ≥ (1 − p)^K`, given `p ≤ 1`.
  - `regev_multi_recover_union`: `≥ 1 − K·p`.
  - `regev_multi_recover_k`: for a target `k` with `x = g^k`, the same bound holds for
    `g^{k₀} = g^k`, i.e. `k₀ ≡ k (mod ord g)`.

**Remaining hypotheses and weakenings (honest).**
- **The reduction contract is assumed.** We do not prove that LLL/BKZ, or any algorithm,
  satisfies `spec`. It asks for success on *every* `K`-tuple of good samples, which is
  stronger than the real (probabilistic, `K ≳ √n`-dependent) Regev/EG guarantee. The contract
  returns a structured `w_{k₀}`, not an arbitrary short vector of `L`.
- **`B` can be tied to the relation lattice.** The generic `DualCosetModel`/`ReductionOracle`
  theorems do not force `L = B·ℤ^{m+2}` to equal `relationLattice a x g`. For the Regev path this
  link is supplied by `RelBasis` (see "Integral basis" below), and the rewired theorems
  (`RelBasis.regev_dual_multi_recover`) carry it structurally, with `hZ` derived.
- **Independence is modelled.** Samples are i.i.d. from `DualCosetModel` (product measure). No
  quantum circuit is modelled (see the dual-coset modelling choice above).
- `p ≤ 1` is needed only for the product form.

**Not a weakening.** We report "returns a valid discrete log `k₀` with `x = g^{k₀}`" rather than
`k₀ = k`. A discrete log is only defined modulo `ord g` — `g^k = g^{k'}` iff `k ≡ k' (mod ord g)` —
so recovering `k` up to that ambiguity is exactly correct, not a loss (same convention as T1).

## Probabilistic reduction oracle (`ProbOracle.lean`)

The multi-sample contract above demands success on *every* good tuple. Item 2 relaxes it to a
**density** contract and carries the class envelope `((1−ε)/(1+ε))` through the end-to-end bound,
keeping the two smoothing parameters separate: `ε` for the `ℤ^{m+2}`-smoothing that governs the
coset-class envelope, and `ε'` for the grid smoothing that governs perturbation closeness. Write
`p = 2^{-(m+2)}·(1+ε')/(1−ε')`.

- **Representatives.** `M.classIdx hreps w : Fin N` is the coset class of `w` in `L*/ℤ^{m+2}`,
  with `N = |det B|` classes (`card_reps_eq_det`). We assume a representative family
  `reps : Fin N → ℤ^{m+2}` with `IsReps` (one representative per class); *constructing* it (e.g. via
  `Quotient.out`) is out of scope.
- **`ProbReductionOracle M hB reps hreps a x g K`.** Fields: a success set
  `S : Finset (Fin K → Fin N)` of class-tuples; a density `p_red ≥ 0` with
  `density : p_red · |det B|^K ≤ |S|`; the post-processing `reduce`; and
  `spec`: *if* the `K` latent classes `(fun k => classIdx (ω k).1)` land in `S` **and** every
  sample is `CloseMod` within `√(m+2)·s`, *then* `reduce` returns `some (w_{k₀})` with
  `w_{k₀} ∈ relationLattice a x g`. The old `ReductionOracle` and its theorems are untouched.
- **Class-tuple bound (consumes `classProb_uniform`).** `classTuple_prob_ge`:
  `Pr[the K draws' classes land in S] ≥ ((1−ε)/(1+ε))^K · p_red`. Proof: a discrete Fubini identity
  (`jointProb_tuple_eq`) writes the joint law as `∑_{t∈S} ∏_k classProb(reps(t_k))·cosetProb(T)`;
  each class probability is `≥ (1−ε)/(1+ε)·1/|det B|` (`classProb_uniform`,
  `card_reps_eq_det`), so each tuple contributes `≥ ((1−ε)/(1+ε)·1/|det B|)^K` and the
  `|det B|^K` cancels against the density, leaving `((1−ε)/(1+ε))^K · p_red`.
- **End to end (`regev_prob_recover`, product form).**
  `Pr[recover = valid dlog] ≥ ((1−ε)/(1+ε))^K · p_red · (1−p)^K`, given `p ≤ 1`. The class event
  (depends only on each sample's `w`-part) and the closeness event (depends only on the grid part)
  combine in the same `∑_{t∈S} ∏_k` computation, so no separate factorisation lemma is needed:
  `cosetProb((farIdx)ᶜ) ≥ 1−p` (`cosetProb_typ_smooth`) supplies the `(1−p)^K` factor.
- **End to end (`regev_prob_recover_union`, union form).**
  `Pr[recover = valid dlog] ≥ ((1−ε)/(1+ε))^K · p_red − K·p`, with no `p ≤ 1` needed. Proof via
  `jointProb_inter_ge` (`Pr[A∩B] ≥ Pr[A]+Pr[B]−1`), the class-tuple bound for `A`, and
  `joint_all_ge_union` (closeness) for `B`.

**Remaining hypotheses and weakenings (honest).**
- **The probabilistic contract is still assumed.** We do not prove any concrete algorithm meets
  `spec`; we only relax "every tuple" to "every tuple whose classes lie in a set `S` of density
  `≥ p_red`". `p_red` is an input, not derived from a reduction analysis.
- **Representative-set construction is out of scope.** `IsReps` is assumed; we do not build `reps`
  from the quotient, and we do not construct an explicit `RelBasis` for a concrete DLP instance *(update: done in A6
  for `aᵢ ∈ ⟨g⟩`, `IsOfFinOrder g`; `reps` are now `canonReps`, constructed in `Discharge.lean`)*.
- **No quantum circuit / QFT amplitudes.** Samples remain i.i.d. draws from `DualCosetModel`
  (product measure); the QFT amplitude layer (item 3) is not modelled here.
- `p ≤ 1` is needed only for the product form; the union form is unconditional in `p`.

## Finite QFT measurement law (`QFT.lean`, Item 3)

Item 3 asks to *derive* the `y + e` law from QFT amplitudes. We formalise the honest core — the
finite quantum Fourier transform, its unitarity, and the measurement distribution as a genuine
probability law — and flag precisely the analytic bridge that remains. The earlier modelling note
in `DualCoset.lean` ("we do not model the QFT amplitudes") is now *partially* discharged: the
finite-register QFT and its measurement law are formalised; the exact/ε-close identity to the
continuous `DualCosetModel` law is the stated gap, so the two layers are not yet fused.

We model the output register as `ZMod N` (`N = D`, the QFT modulus) and reuse Mathlib's `ZMod.dft`
(`𝓕`), the standard additive character `stdAddChar(j) = exp(2πi·j/N)`.

- **Plancherel / Parseval (`parseval`).** `∑ₖ ‖𝓕 Φ k‖² = N · ∑ⱼ ‖Φ j‖²`, proved from the
  orthogonality of `stdAddChar` (`AddChar.sum_mulShift`, `isPrimitive_stdAddChar`). The complex form
  `parseval_C` is `∑ₖ conj(𝓕Φ k)·𝓕Φ k = N·∑ⱼ conj(Φ j)·Φ j`.
- **Unitarity (`qft_unitary`).** The `1/√N`-normalised transform `qft Φ u = (√N)⁻¹·𝓕 Φ u`
  preserves the `ℓ²` norm: `∑ᵤ ‖qft Φ u‖² = ∑ⱼ ‖Φ j‖²`. This is the statement that measurement
  probabilities equal `|amplitude|²`.
- **Measurement distribution (`measP`).** `measP Φ u = ‖𝓕 Φ u‖² / ∑ₖ ‖𝓕 Φ k‖²`, with
  `measP_nonneg`, `measP_eq_parseval` (closed-form normaliser `Z = N·∑‖Φ‖²`), and `measP_sum_one`
  (`∑ᵤ measP Φ u = 1` for any nonzero state): a genuine probability distribution.
- **Gaussian state (`gaussAmp`, `measP_gauss`).** `gaussAmp t v = ρ_t(v) = exp(-π v²/t²)` (reuses
  `gaussianWeight`), and the measurement law in explicit QFT char-sum (Poisson) form:
  `measP(amp)(u) = |∑ᵥ ρ_t(v)·stdAddChar(-(v·u))|² / (N·∑ᵥ ρ_t(v)²)`.
- **Amplitude convention + corrected, proved dictionary (step 2).** The convention is fixed
  explicitly with `ρ_R(x) = gaussianWeight R x`. Proved algebra: `gaussianWeight_sq`
  (`ρ_R² = ρ_{R/√2}`) and `sqrt_gaussianWeight` (`√ρ_R = ρ_{√2·R}`). Proved dual width via the
  Fourier/Poisson machinery: `fourier_gaussianWeight` shows the continuous FT of `ρ_R` is
  `Rⁿ·ρ_{1/R}` (`ψ̂ ∝ ρ_{1/R}`, dual width `1/R`). Hence the measured `|ψ̂|²` widths:
  `ampRho_dual_sq` (amplitude `ρ_R` ⟹ `ρ_{1/R}² = ρ_{dualWidthRho R}`, `dualWidthRho R = 1/(√2·R)`)
  and `ampSqrtRho_dual_sq` (amplitude `√ρ_R` ⟹ `ρ_{1/(√2R)}² = ρ_{dualWidthSqrtRho R}`,
  `dualWidthSqrtRho R = 1/(2·R)`). The grid spacing `gridWidthOf D = 1/D` (`P = (1/D)·I`) is kept
  separate from the Gaussian width (`1/R`). **What changed:** the earlier `sigmaOf s₀ := 1/s₀` is
  removed — it omitted the `√2` from squaring the dual amplitude and conflated the amplitude
  convention with the measured width; the corrected widths above are now backed by proofs.
- **Transfer tool (`tvDist`, `prob_ge_of_tvDist`).** The fully general total-variation transfer:
  for two distributions summing to `1`, `∑_{E} q ≥ ∑_{E} p − tvDist(p,q)`. This is the exact
  mechanism by which an ε-close identity would carry `regev_prob_recover`/`_union` from the
  `DualCosetModel` law `p` to the QFT law `q`, with loss `tvDist`.

- **TV transfer into recovery (step 3, `Transfer` section).** Proved, fully general:
  - `prob_ge_of_tvDist`: for two distributions summing to `1`, `∑_{E} q ≥ ∑_{E} p − tvDist(p,q)`.
  - `l1_prod_le` / `tvDist_prod_le`: **K-fold product subadditivity** of TV,
    `TV(⊗ᴷp, ⊗ᴷq) ≤ K·TV(p,q)` (hybrid/telescoping induction; `sum_prod_eq_one` gives `(∑q)ᴷ=1`).
  - **Coupling map** `pushforward p f b = ∑_{a : f a = b} p a` (instantiate `f` as the residue map
    `u ↦ u/D (mod ℤⁿ)`), with `pushforward_sum_one`, `pushforward_event` (event mass = preimage
    mass), and `tvDist_pushforward_le` (the **data-processing inequality**: a deterministic map
    cannot increase TV).
  - `qft_recover_transfer`: if the reference `DualCosetModel`-style K-fold product law assigns a
    recovery event probability `≥ C` (as `regev_prob_recover`/`regev_prob_recover_union` provide),
    the QFT K-fold product law assigns it `≥ C − K·δ`, `δ = TV(p,q)` the single-sample TV distance —
    the end-to-end QFT bound with loss `K·δ`, routed through `prob_ge_of_tvDist`.

**Remaining gaps (honest — flagged, not hidden behind hypotheses).** *Update:* the first two
bullets (aliasing, numeric `δ`) are now closed for the `ℤⁿ` Gaussian register state in the next
section (`QFTWrap.lean`, `QFTRecover.lean`); they are kept here as the record of step 3.
- **Finite-register aliasing identity not proved.** The *continuous* dual-width is proved
  (`fourier_gaussianWeight`: FT of `ρ_R` is `Rⁿ·ρ_{1/R}`), and the convention/width algebra is
  proved. What is *not* proved is the exact rewrite of the **finite**-register `measP_gauss`
  char-sum into a periodic Gaussian in `u/D` near `L*/ℤⁿ`: the state `gaussAmp t v = ρ_t(v.val)`
  is a truncation to `{0,…,D−1}`, not a genuinely periodic function, so finite Poisson summation
  holds only up to the Gaussian tail/wrap-around mass beyond the fundamental domain. Bounding that
  aliasing error is the missing analytic step.
- **The single-sample TV distance `δ` is not given a numeric bound.** Step 3 proves the whole
  transfer machinery — product subadditivity (`≤ K·δ`), the coupling/pushforward map with its
  data-processing inequality, and `qft_recover_transfer` (QFT event probability `≥ C − K·δ`) — with
  `δ` the *genuine* single-sample TV distance (no hidden hypothesis: `δ = tvDist p q`). What is
  *not* proved is a numeric upper bound on `δ` (e.g. in terms of the smoothing `ε`/`ε'`, the
  Gaussian tail mass, or the finite-register wrap-around), which is exactly the finite-register
  aliasing result flagged above, together with the explicit identification of the reference law `p`
  as the register image of the `DualCosetModel` law on the common (pushforward) space. The
  dual-Gaussian widths (`dualWidthRho`/`dualWidthSqrtRho`) and grid spacing (`gridWidthOf D = 1/D`)
  are the proved position/dual-domain dictionary.
- **n-dimensional register (`NDim` section).** `dftN`/`qftN`/`measPn`/`measPn_gauss` lift the
  single-coordinate transform to the product register `Fin n → ZMod D` via the tensor-product DFT
  (product characters `∏ᵢ stdAddChar(·)`). `prod_ortho` is product-character orthogonality
  (`∑ᵤ ∏ᵢ χ(wᵢuᵢ)χ(−vᵢuᵢ) = D^n·[w=v]`), `parsevalN`/`parsevalN_C` the product Parseval
  (`∑ᵤ ‖dftN Ψ u‖² = D^n·∑ᵥ ‖Ψ v‖²`), `qftN_unitary` the n-D unitarity, `measPn_sum_one`/`measPn_nonneg`
  that `measPn` is a probability distribution, and `gaussAmpN t v = ∏ᵢ ρ_t(vᵢ)` the product Gaussian
  state with `measPn_gauss` its product-char measurement law.
- **No quantum circuit semantics.** `qft`/`gaussAmp` are the amplitude functions; no state
  preparation gate sequence or circuit model is formalised — only the resulting discrete transform
  and its measurement law.

## Wrap-around bound and numeric `δ` (`QFTWrap.lean`)

This section addresses the two step-3 gaps above (finite-register aliasing and a numeric `δ`),
piece by piece. Everything is proved; hypotheses are stated explicitly.

**Piece 1 — primal `ℓ²` truncation bound (via Parseval / `qftN_unitary`).**
- `l2 a = √(∑ᵢ ‖aᵢ‖²)`, `intensity a i = ‖aᵢ‖²/∑ⱼ‖aⱼ‖²` (so `measPn Ψ = intensity (dftN Ψ)`,
  `measPn_eq_intensity`, definitionally).
- `tvDist_sq_le_l2`: for unit amplitudes, `TV(|a|², |b|²) ≤ ‖a − b‖₂`
  (`½∑||aᵢ|²−|bᵢ|²| ≤ ½‖a−b‖₂(‖a‖₂+‖b‖₂)`, Cauchy–Schwarz).
- `norm_normalize_sub_le` (any real normed space): `‖x/‖x‖ − y/‖y‖‖ ≤ 2‖x − y‖/‖y‖`;
  `tvDist_intensity_le`: `TV(intensity a, intensity b) ≤ 2‖a − b‖₂/‖b‖₂`.
- `dftN_sub`, `l2_dftN` (`‖dftN Ψ‖₂ = √(Dⁿ)·‖Ψ‖₂`), `l2_qftN_sub` (`‖qftN Ψ − qftN Φ‖₂ = ‖Ψ − Φ‖₂`:
  the frequency-domain error *equals* the primal error), hence
  `tvDist_measPn_le`: `TV(measPn Ψ, measPn Φ) ≤ 2‖Ψ − Φ‖₂/‖Φ‖₂` — entirely in primal space.
- States: `psiTrunc t v = ∏ᵢ ρ_t(ṽᵢ)` with the **centered** representative `ṽᵢ = (vᵢ).valMinAbs`
  (not `v.val`, whose truncation to `{0,…,D−1}` would put half the Gaussian at the wrong end), and
  the periodization `psiPer t v = ∏ᵢ ∑_{z∈ℤ} ρ_t(ṽᵢ + D z)`, with `psiPer_eq_tsum` proving it equals
  `∑_{z∈ℤⁿ} exp(−π‖ṽ + D z‖²/t²)` — the `n`-D Gaussian summed over the `D·ℤⁿ` shifts.
- `tvDist_measPn_trunc_per`:
  `TV(measPn Ψ_trunc, measPn Ψ_per) ≤ 2‖Ψ_trunc − Ψ_per‖₂/‖Ψ_per‖₂` (for `t > 0`).
- Note: the step-1 state `gaussAmp`/`gaussAmpN` (uncentered `v.val`) is kept unchanged; the
  wrap-around analysis uses the centered `psiTrunc`.

**Piece 2 — exact Poisson rewrite of `dftN Ψ_per`.**
- `dft1_psiPer_unfold`: unfolding the `D·ℤ` periodization against the register character,
  `∑_{v∈ℤ/D} χ(−v·u)·∑_z ρ_t(ṽ + D z) = ∑_{x∈ℤ} ρ_t(x)·χ(−x·u)` (bijection `ℤ/D × ℤ ≅ ℤ`, done by
  `Function.Injective.tsum_eq` on each residue class and a finite/infinite sum swap).
- `tsum_gauss_char_poisson` (modulated Poisson, from `poisson_shift_1d` with `s = 1/t`,
  `c = −ũ/D`): `∑_{x∈ℤ} ρ_t(x)·χ(−x·u) = t·∑_{k∈ℤ} ρ_{1/t}(k − ũ/D)`.
- `dftN_prod` (DFT of a product state is the product of 1-D DFTs) and
  `dftN_psiPer_poisson`: `dftN Ψ_per (u) = tⁿ·∏ᵢ ∑_{k∈ℤ} ρ_{1/t}(k − ũᵢ/D)`;
  `dftN_psiPer_lattice`: `dftN Ψ_per (u) = tⁿ·∑_{w∈ℤⁿ} exp(−π t²‖w − ũ/D‖²)` — the dual Gaussian
  `ρ_{1/t}` summed over `L* = ℤⁿ`, evaluated at the grid point `ũ/D`. This is exact (no error term).
- Scope: the register state is a Gaussian on `ℤⁿ`, so the primal lattice is `ℤⁿ` and `L* = ℤⁿ`
  (one dual class). A general `B·ℤⁿ` primal state is not modelled here.

**Piece 3 — cross terms, the register image of `DualCosetModel`, and one explicit `δ`.**
- 1-D objects: `perG W r = ∑_{z∈ℤ} ρ_W(r̃ + D z)` (periodized Gaussian on `ℤ/D`),
  `qftLaw1 W = P_W²/∑P_W²` (periodized QFT law), `mixLaw1 W = P_W/∑P_W` (mixture law), and
  `wrapTail a = ρ_a(ℤ∖0) = ∑_{z≠0} exp(−π z²/a²)`.
- `measPn_psiPer_prod`: `measPn Ψ_per (u) = ∏ᵢ qftLaw1 (D/t) (uᵢ)` (from piece 2 + `perG_eq_dual`:
  `∑_k ρ_{1/t}(k − r̃/D) = P_{D/t}(r)`).
- **Cross terms** (`tvDist_cross_1d`): `P_W² = (∑_z a_z)²` vs the mixture
  `P_{W/√2} = ∑_z a_z²` (`perG_sq_width`, i.e. `ρ_W² = ρ_{W/√2}`, the `ρ_{1/(√2·t)}` dictionary
  width) differ pointwise by `0 ≤ P_W² − P_{W/√2} ≤ ε(2+ε)`, `ε = ρ_{2W/D}(ℤ∖0)` (every `z ≠ 0`
  term is `≤ ρ_{2W/D}(z)` because `|r̃| ≤ D/2`, `gauss_shift_tail_le`). With the `ℓ¹`
  normalization bound `tvDist_normalize_le` and the Poisson lower bound `le_tsum_gauss`
  (`ρ_W(ℤ) ≥ W`): `TV(qftLaw1 W, mixLaw1 (W/√2)) ≤ D·ε(2+ε)/(W/√2)`.
- **Reference law** `pRef t u = ∏ᵢ mixLaw1 (D/(√2 t)) (uᵢ)`, and **`regImage_eq`**: for any
  `M : DualCosetModel n` with `P = (1/D)·I`, `c = 0`, `s = dualWidthRho t = 1/(√2 t)` (any `B`,
  `σ`), `∑_{(w,z) : regMap(w,z) = u} M.wt (w,z) = pRef t u`, where `regMap (w,z) = z mod D` is the
  register readout of the sample `w + z/D` (for `B = id`). Proved via `fiber_sum`
  (residue-class sums factorize) and `grid_mass_eq` (`ρ_s(Pℤⁿ) = (∑_r P_{Ds}(r))ⁿ`).
- `tvDist_per_ref`: `TV(measPn Ψ_per, pRef t) ≤ n·√2·t·ε(2+ε)` with `ε = ρ_{2/t}(ℤ∖0)`
  (K-fold product subadditivity over the `n` coordinates).
- **Truncation tail, explicit** (`trunc_ratio_sq`, `tvDist_trunc_per_explicit`):
  `(‖Ψ_trunc − Ψ_per‖₂/‖Ψ_per‖₂)² ≤ 2n·τ·S` with `τ = ρ_{2t/D}(ℤ∖0)`, `S = ρ_t(ℤ)` (pointwise
  `(∏P − ∏T)² ≤ ∏P² − ∏T²`, then `1 − xⁿ ≤ n(1 − x)`), so
  `TV(measPn Ψ_trunc, measPn Ψ_per) ≤ 2√(2n·τ·S)`.
- **The single explicit `δ`** (`deltaQFT`, `tvDist_qft_ref`):
  `TV(measPn Ψ_trunc, pRef t) ≤ δ(n,D,t) := 2√(2n·ρ_{2t/D}(ℤ∖0)·ρ_t(ℤ)) + n·√2·t·ε(2+ε)`,
  `ε = ρ_{2/t}(ℤ∖0) = ∑_{z≠0} exp(−π t² z²/4)`. Every quantity is an explicit Gaussian mass; no
  smoothing hypothesis is needed for this bound. Numerically, `ε ≈ 2e^{−πt²/4}` and
  `ρ_{2t/D}(ℤ∖0) ≈ 2e^{−πD²/(4t²)}`, so `δ` is small when `t ≳ 3` and `D ≫ t`.

**Piece 4 — closing the transfer (`QFTRecover.lean`).**
- `meas_pi_pushEvent`: for `K` i.i.d. draws, `μ^K{(f ωₖ)ₖ ∈ S} = ∑_{t∈S} ∏ₖ μ{f = tₖ}` (any `f`,
  finite `S`); `jointProb_reg_eq`: the model's `K`-sample register image is the product law,
  `M.jointProb K {(regMap ωₖ)ₖ ∈ E} = ∑_{u∈E} ∏ₖ pRef t (uₖ)` (via `regImage_eq`).
- `liftReg u = ũ/D` (centered lift); `sample_eq_lift_add`: with `dualVec M.B = intVec`
  (`L* = ℤⁿ`; holds for `B = id`, `dualVec_refl`), `P = (1/D)·I`, `c = 0`, every model sample is
  `liftReg (regMap p) + intVec a` for some `a ∈ ℤⁿ`.
- `qftEvent O`: register outcomes whose centered lifts make `O.recover` return a valid dlog;
  `dlogEvent_sub_reg`: `O.dlogEvent ⊆ {(regMap ωₖ)ₖ ∈ qftEvent O}` provided `O.reduce` is
  `ℤⁿ`-invariant per sample (`hinv`, explicit).
- **Final theorems** (`regev_qft_recover`, `regev_qft_recover_union`): under the hypotheses of
  `regev_prob_recover`/`_union` plus the explicit model-shape hypotheses `hdual`, `hP`, `hc`,
  `hs : M.s = dualWidthRho t` and `hinv`,
  `∑_{u ∈ qftEvent O} ∏ₖ measPn Ψ_trunc (uₖ) ≥ [regev bound] − K·deltaQFT (m+2) D t`.
  The left side is the probability that `K` i.i.d. QFT measurements of the centered truncated
  Gaussian register state, post-processed on their centered lifts, recover a valid discrete log.

**Remaining gaps (honest).**
- **`L* = ℤⁿ` only (for this section's final theorems).** `regev_qft_recover`/`_union` require
  `dualVec M.B = intVec`. The coset generalization to `L = Bℤⁿ` is in the next section
  (`QFTCoset.lean`), under the explicit, much weaker hypothesis `D·L* ⊆ ℤⁿ`.
- **`ℤⁿ`-invariance of the post-processing (`hinv`) is an explicit hypothesis**, not derived from
  `ProbReductionOracle.spec`; it holds for any reduction that reads samples only mod `ℤⁿ`.
- `hgrid : IsSmooth M.P ε' M.s` (grid smoothing of `(1/D)ℤⁿ` at `s = 1/(√2 t)`) is carried over
  unchanged from `regev_prob_recover`; it needs `1/(√2 t)` above the smoothing parameter of
  `(1/D)ℤⁿ` (i.e. `t ≲ D`), which is consistent with `δ` small (`t ≳ 3`, `D ≫ t`) but not
  discharged numerically here.
- Gate-level state preparation and circuit semantics remain out of scope; the old theorems are
  unchanged.

## Coset state over `L = Bℤⁿ` and `L*` (`QFTCoset.lean`)

Generalizes the QFT transfer from `L* = ℤⁿ` to an integral lattice `L = Bℤⁿ`
(`IsIntegral B`) and its dual `L*`. Every new hypothesis is explicit.

**Piece 1: the periodized coset state, its collapse, and the `L*` form.**
- `cosetPer B t v₀ x = ∑_{y ∈ ℤⁿ} 1[y ∈ L+v₀ ∧ y ≡ x (mod D)]·ρ_t(y)`, where `InCoset B v₀ y` means
  `∃ z, y = Bz + v₀`, `v₀ ∈ ℤⁿ` and `ρ_t = gaussZ t`.
- `dftN_cosetPer` (the collapse, **no** `Dℤⁿ ⊆ L` needed):
  `dftN Ψ_per(u) = ∑_{y∈L+v₀} ρ_t(y)·e^{−2πi⟨y, ũ/D⟩}`.
- Abstract finite Fourier layer. `SubEnum` is an injective enumeration `ξ : Fin N → (ZMod D)ⁿ`
  of a subgroup `Ξ`, closed under translation, with annihilator `annih = Ξ^⊥`.
  - `sum_char_annih`: `∑_j χ(ξ_j·y) = N·[y ∈ Ξ^⊥]`.
  - `cut v Ψ = 1_{v+Ξ^⊥}·Ψ`.
  - `dftN_cut`: `dftN(cut v Ψ)(u) = (1/N)∑_j χ(−ξ_j·v)·dftN Ψ(u − ξ_j)`.
- Lattice instance (`latEnum`). It uses the explicit hypothesis **`DualDiv B D` : `D·L* ⊆ ℤⁿ`**
  (equivalently `Dℤⁿ ⊆ L`), which is much weaker than `hdual` (`L* = ℤⁿ`).
  - Definition: `ξ_j = D·B^{-T}(reps j) mod D`, with one point per class of `L*/ℤⁿ`, so
    `N = |det B|` (`card_reps_eq_det`).
  - `latEnum_annih_iff`: `π(y) ∈ Ξ^⊥ ↔ y ∈ L`. The proof uses `L** = L`.
  - `latEnum_phase`: `χ(−ξ_j·πv₀) = e^{−2πi⟨B^{-T}reps j, v₀⟩}`.
- `cosetPer_eq_cut`: under `DualDiv`, `Ψ_per^{L+v₀} = cut (πv₀) Ψ_per^{ℤⁿ}`.
- `dftN_cosetPer_dual` (the general-`B` Poisson form over `L*`):
  `dftN Ψ_per^{L+v₀}(u) = (tⁿ/|det B|)·∑_j e^{−2πi⟨B^{-T}reps j, v₀⟩}·∑_{w∈ℤⁿ} exp(−πt²‖w − (u−ξ_j)~/D‖²)`.
  This is a sum over the `|det B|` classes `ξ_j/D + ℤⁿ` of `L*/ℤⁿ`.
- `dftN_cosetPer_Lstar` (the same identity as one modulated Poisson sum over `L*`):
  `dftN Ψ_per^{L+v₀}(u) = (tⁿ/|det B|)·∑_{w∈ℤⁿ} e^{−2πi⟨B^{-T}w, v₀⟩}·ρ_{1/t}(‖B^{-T}w − ũ/D‖)`.
  It is obtained by reindexing through the bijection `classEquivZ : Fin N × ℤⁿ ≃ ℤⁿ`,
  `(j, z) ↦ reps j + Bᵀz`.

**Piece 2: averaging over `v₀ ∈ ℤⁿ/L`, which traces out the oracle register.**
- `avgInt_eq` (the cross terms cancel exactly):
  `∑_v |dftN(cut v Ψ)(u)|² = (Dⁿ/N²)·∑_j |dftN Ψ(u − ξ_j)|²`.
  Every cross term with `ξ_j ≠ ξ_k` cancels, i.e. `w₁ − w₂ ∉ ℤⁿ` (`sum_char_pair`).
- `measAvg_eq`: the averaged QFT law equals `shiftAvg (measPn Ψ)`, where
  `shiftAvg p u = (1/N)∑_j p(u − ξ_j)`.
- `tvDist_shiftAvg_le`: TV contracts under the `Ξ`-mixture (convexity). This carries the
  truncation step and the remaining `ℤⁿ`-shift cross terms (the `tvDist_cross_1d` terms inside
  `deltaQFT`).
- `tvDist_avg_ref`: `TV(measAvg Ψ_trunc, shiftAvg pRef) ≤ deltaQFT n D t`.
  - The `v`-sum runs over all `v ∈ (ZMod D)ⁿ`. Each class of `ℤⁿ/L ≅ (ZMod D)ⁿ/Ξ^⊥` is counted
    `|Ξ^⊥|` times, which is a uniform weight.
  - Each `v` gets weight `‖cut v Ψ‖²`, which is exactly the law after tracing out the oracle
    register.

**Piece 3: the general-`B` model register law and the `hdual`-free transfer.**
- `regMapB hD (w,z) = (D·B^{-T}w + z) mod D`.
  `sample_eq_lift_addB`: every model sample is `liftReg (regMapB p) + intVec a`. This needs only
  `hD : D·L* ⊆ ℤⁿ`, `P = (1/D)·I` and `c = 0`, with no `hdual`.
- `regImageB_eq`: the model register law is the class mixture
  `p_M(u) = ∑_j classProb(B^{-T}reps j)·pRef t (u − ξ_j)` (`regLawB`).
- `tvDist_regLawB_shiftAvg`: with the same `L*`-smoothing hypothesis `hsm` as
  `regev_prob_recover`, `TV(p_M, shiftAvg pRef) ≤ ε/(1−ε)`.
  The proof uses `classProb_uniform`: `|classProb_j − 1/|det B|| ≤ 2ε/((1−ε)|det B|)`.
- **Explicit `δ` for general `L`:** `deltaCoset n D t ε = deltaQFT n D t + ε/(1−ε)`.
  `tvDist_regLawB_measAvg` gives `TV(p_M, measAvg Ψ_trunc) ≤ deltaCoset`.
- **Final theorems** (`regev_qft_recover_coset`, `regev_qft_recover_coset_union`):
  - Hypotheses: those of `regev_prob_recover`/`_union`, plus `hD : DualDiv M.B D`, `hP`, `hc`,
    `hs` and `hinv`. **`hdual` is not needed.**
  - Conclusion: `∑_{u∈qftEvent O} ∏ₖ measAvg_L Ψ_trunc (uₖ) ≥ [regev bound] − K·deltaCoset (m+2) D t ε`.
  - `measAvg_L` is the `v₀`-averaged QFT law of the coset state over `L = Bℤⁿ`.
  - The old `regev_qft_recover`/`_union` are unchanged.

**Remaining gaps (honest).**
- **`D·L* ⊆ ℤⁿ` (`DualDiv B D`, equivalently `Dℤⁿ ⊆ L`) is a hypothesis of the `_coset` theorems.**
  It is now *derived* from `|det B| ∣ D` (see the next subsection), but that divisibility is still
  a restriction on `D`. Without `DualDiv`, the model samples `B^{-T}w + z/D` are not
  register-liftable, and the finite-Fourier route over `Ξ` breaks down.
  - The collapse lemma `dftN_cosetPer` itself needs no `DualDiv`.
  - A **`DualDiv`-free** modulated general-`B` Poisson formula is not derived. The repo's
    `PoissonFor B` covers only a real shift without modulation. The `L*` form
    `dftN_cosetPer_dual` goes through the finite route under `DualDiv`.
- **The fixed-`v₀` bound** (via the off-zero dual tail `ρ_{1/t}(L*∖{0})`) is not done. Only
  the `v₀`-averaged law, with the oracle register traced out, is bounded.
- In `measAvg`, the truncated coset state is `1_{πv₀+L mod D}·Ψ_trunc`. That is the cut of the
  centered truncated Gaussian, not a truncation of `ρ_t` restricted to `L+v₀` in some other
  window.
- `hinv` and `hgrid` remain explicit, as before.
- Gate-level state preparation is still out of scope.

### Deriving `DualDiv B D` from `|det B| ∣ D` (`QFTCoset.lean`, Cramer / adjugate)

- `smul_mem_range_dualIdx`: for an integral `B` with `natAbs (det Bᵀ) ∣ D`, `(D:ℤ)•w ∈ range Bᵀ`
  for every `w ∈ ℤⁿ`. Proof: with `D = |d|·k` and `d = det Bᵀ`, take
  `z = (sign d · k)·adj(Bᵀ)·w`. Then `Bᵀ z = (sign d·d·k)·w = D·w`, using
  `Bᵀ·adj(Bᵀ) = d·I` (`Matrix.mul_adjugate`).
- `dualDiv_of_dvd : natAbs (LinearMap.det hB.dualIdx) ∣ D → DualDiv B D`.
- `natAbs_det_eq_absDet : (natAbs (det hB.dualIdx) : ℝ) = absDet B`, via `det_dualIdx`.
  `exists_nat_mul_absDet` gives `∃ k : ℕ, (D:ℝ) = k * absDet B` from the divisibility, and
  `dvd_of_exists_nat_mul_absDet` is its converse.
- **Wired theorems:** `regev_qft_recover_det`, `regev_qft_recover_det_union`, and
  `regev_qft_recover_det_real`, which takes `∃ k : ℕ, (D:ℝ) = k * absDet M.B`. They are the
  `_coset` theorems with `hD` replaced by the divisibility. The register law is `measAvg`
  for `latEnum (dualDiv_of_dvd hB hdet) hB hreps`.

**Coupling caveat.** Taking `|det B| ∣ D` ties the register modulus `D` to the determinant of
the relation lattice `L`, which is the *unknown* group-order data (it depends on `ord(g)`). So
these theorems fit a choice of `D` made with knowledge of `|det B|`, e.g. a multiple of
`ord(g)`-type quantities. They do not cover an arbitrary `D`, such as a power of 2 as in real
Regev. Removing the coupling needs the modulated general-`B` Poisson proof **without** `hD`,
which is not done: `PoissonFor B` handles only an unmodulated real shift.

## Discharging side hypotheses (`Discharge.lean`)

**1. Canonical representatives (`reps`/`IsReps` no longer supplied by the caller).**
- `DualQuot hB = ℤⁿ ⧸ range(Bᵀ)` is `Finite`, because its `Nat.card` equals `|det B| > 0`
  (`card_dual_quot`, `absDet_pos`).
- `canonN hB = Nat.card (DualQuot hB)`, and `canonN_eq_absDet : (canonN hB : ℝ) = absDet B`.
- `canonEquiv : Fin (canonN hB) ≃ DualQuot hB` comes from `Finite.equivFin`.
- `canonReps hB j = Quotient.out (canonEquiv hB j)`.
- `canonReps_spec : ∀ w, ∃! j, w − canonReps hB j ∈ range(Bᵀ)`, which is
  `M.canonIsReps hB : M.IsReps hB (canonReps hB)`.
- `regev_prob_recover_canon`, `regev_prob_recover_union_canon`, `regev_qft_recover_det_canon` and
  `regev_qft_recover_det_union_canon` take an oracle over the canonical system. There is no
  `reps`/`IsReps` input. The originals are unchanged.

**2. Mod-`ℤⁿ`-invariant oracle (`hinv` derived).**
- `InvProbReductionOracle … extends ProbReductionOracle …` adds one field,
  `reduce_inv : ∀ v z, reduce (fun k => v k + intVec (z k)) = reduce v`.
- `InvProbReductionOracle.hinv` is the derived premise, and `ofInv` packages an existing oracle
  together with an invariance proof.
- `regev_qft_recover_det_inv` and `regev_qft_recover_det_union_inv` have no `hinv` premise.
  `ProbReductionOracle` and its theorems are unchanged.
- Honest note: invariance is now part of the oracle's contract rather than derived from `spec`.
  A reduction that reads samples only mod `ℤⁿ` satisfies it, e.g. one that first maps each
  sample to its centered representative.

**3. Numeric `hgrid` (grid smoothing of `(1/D)ℤⁿ` at `s = 1/(√2 t)`).**
- `dualMap_scalar`: for `P = (1/D)·I`, `P^{-T} = D·I`, so the grid's dual is `Dℤⁿ`.
- `rhoSum_dualPts_scalar`: `ρ_W(Dℤⁿ) = (1 + wrapTail(W/D))ⁿ`, using
  `tsum_gauss_eq_one_add_wrapTail` and the product formula.
- `gridEps n D t = (1 + wrapTail(√2 t/D))ⁿ − 1`, where
  `wrapTail(√2t/D) = ∑_{z≠0} e^{−πD²z²/(2t²)}`. The leading term per coordinate is
  `2e^{−πD²/(2t²)}`.
- `isSmooth_grid` gives `IsSmooth P (gridEps n D t) (dualWidthRho t)`, and
  `isSmooth_grid_model` states it for the model under `hP`/`hs`.
- **Combined final theorems.** `regev_qft_recover_det_final` and
  `regev_qft_recover_det_union_final` drop `reps`/`IsReps` (canonical), `hinv` (invariant
  oracle) and `hgrid` (replaced by `ε' = gridEps (m+2) D t`).
  - Explicit numeric premises remain: `gridEps (m+2) D t < 1` and, in product form,
    `2^{−(m+2)}(1+ε')/(1−ε') ≤ 1`. Both hold once `D ≫ t`.
  - `hsm` (`L*`-side smoothing at `σ`) also remains, as do `|det B| ∣ D` and the model shape
    `hP`, `hc`, `hs`.

**4. Arbitrary `D`, piece A: the modulated general-`B` Poisson identity (`PoissonMod.lean`).**
- `poissonMod_general B (hs : 0 < s) (c ξ : Euc n)`:
  `∑_z ρ_s(Bz+c)·e^{−2πi⟨ξ,Bz+c⟩} = sⁿ/|det B| · ∑_k e^{2πi⟨B^{-T}k,c⟩}·ρ_{1/s}(B^{-T}k + ξ)`.
  - It holds for every invertible `B` and every real `c` and `ξ`, with no integrality and no `D`.
  - The proof follows `poissonFor_general`'s torus route: periodize the modulated integrand
    (`perBM`/`perTM`), expand it in a Fourier series on `UnitAddTorus`, and evaluate each
    coefficient as `fourier_gaussian_B` at the shifted frequency `k + Bᵀξ` (`integral_ekhM`).
- `dftN_cosetPer_Lstar_general` (Discharge.lean): for any integral `B` and **any** `D`
  (e.g. a power of 2), with no `DualDiv` and no `|det B| ∣ D`,
  `dftN Ψ_per^{L+v₀}(u) = (tⁿ/|det B|)·∑_w e^{−2πi⟨B^{-T}w, v₀⟩}·ρ_{1/t}(B^{-T}w − ũ/D)`.
  This is the same right-hand side as `dftN_cosetPer_Lstar`, minus its `hD`/`hreps` premises.

**Item 4: what was missing for an `hD`-free final theorem (as of `e6270f1`; all four items are now closed under Option A, see below).** Piece A gives the
exact `L*` form for arbitrary `D`. The final recovery theorem still needs `hD`/`|det B| ∣ D`,
because the steps below are not formalized:
1. **`v₀`-averaging on the `L*` side for arbitrary `D`.** Character orthogonality on the finite
   group `ℤⁿ/L` (`|det B|` elements, characters `v₀ ↦ e^{−2πi⟨w*, v₀⟩}` for `w* ∈ L*`), together
   with the double-`tsum` expansion of `|∑_w …|²`. This should give
   `∑_{v₀∈ℤⁿ/L} |dftN Ψ_per^{L+v₀}(u)|² ∝ ∑_{C ∈ L*/ℤⁿ} |∑_{w*∈C} ρ_{1/t}(w* − ũ/D)|²`.
   The `hD` route (`avgInt_eq`) does this only through the register subgroup `Ξ`, which needs
   `D·L* ⊆ ℤⁿ`.
2. **Per-class cross terms and truncation with non-grid centers.** Each class `C = y_C + ℤⁿ`
   factorizes per coordinate, but its center `y_C` is no longer on `(1/D)ℤⁿ`. `tvDist_cross_1d`
   and `tvDist_trunc_per_explicit` need versions with a real center offset.
3. **The grid-mismatch TV term.**
   - The model's register readout is `round(D·y*) + z`, while the QFT law per class is a discrete
     Gaussian on `ℤ` centered at the non-integer point `D·y*`.
   - The two differ by a center shift of at most `1/2` per coordinate at width `W = D/(√2t)`.
   - A bound of the form `TV ≤ n·O(1/W)` (or via the 1-D shifted-Gaussian TV) is not proved.
4. **The lifting/transfer step.**
   - Without `hD`, the model sample `B^{-T}w + z/D` differs from the centered lift of its register
     readout by a non-integer vector of size `≤ √n/(2D)`, so `hinv` (mod-`ℤⁿ` invariance) no
     longer suffices.
   - The transfer needs either an oracle contract robust to perturbations of that size (e.g. a
     `CloseMod` radius margin in `spec`), or a model whose dual samples are pre-rounded to the
     grid.
   - This is a design choice that is not made here.

## Option A: radius-margin oracle and the `hD`-free route (`Margin.lean`, …)

**A1. The margin oracle interface (`Margin.lean`).**
- `DualCosetModel.marginRadius M D := M.radius + √n/(2D)`. By `marginRadius_eq`, on the recovery
  path this is `√(m+2)·(s + 1/(2D))`.
- `structure MarginProbReductionOracle M hB reps hreps a x g K D` has the same `S` / `p_red` /
  `density` / `reduce` data as `ProbReductionOracle`. Its `spec` is a noise-tolerant contract:
  for every latent tuple `w` with classes in `S` and every real input `v` with
  `∀ k, ∃ z, ‖v k − (B^{-T}w_k + z)‖ ≤ marginRadius D`, `reduce v` returns a valid relation
  vector.
  - The `ℤⁿ` slack `z` is part of the contract, so no separate `hinv` is needed.
  - The extra `√n/(2D)` absorbs the rounding of off-grid dual points `B^{-T}w ∉ (1/D)ℤⁿ` on the
    register.
- `recover_sample`: the margin contract also covers the model's own exact samples (typical
  perturbation, radius `r ≤ r + √n/(2D)`).
- `qftEventM`: the QFT recovery event on centered register lifts.
- `DualCosetModel`, `ProbReductionOracle` and `InvProbReductionOracle` are unchanged.

**A2. Part 1: averaging over `v₀ ∈ ℤⁿ/L` without `D·L* ⊆ ℤⁿ` (`AvgL.lean`).**
- `sum_dChar_canon`: character orthogonality over `ℤⁿ/L`, for any integral `B` and no `D`.
  For `v ∈ ℤⁿ`, `∑_j e^{2πi⟨B^{-T}reps_j, v⟩} = |det B|·[v ∈ L]`, summed over the canonical
  representatives of `L*/ℤⁿ`. Its key step is `mem_of_dChar` (`L** = L`).
- The physical label-averaged law, for any `D`:
  - the register holds signed integers `x̃ = liftZ x ∈ (−D/2, D/2]ⁿ`;
  - the oracle label is `label B x = x̃ + L ∈ ℤⁿ/L` (`PrimQuot B`);
  - `cutL B q Ψ` is the label-`q` branch;
  - `avgIntL` sums `|dftN(cutL q Ψ)(u)|²` over all labels hit by the register, and `measAvgL`
    normalizes it.
- `avgIntL_eq`: the cross terms `w₁ − w₂ ∉ ℤⁿ` cancel for arbitrary `D`:
  `∑_q |dftN(cutL q Ψ)(u)|² = (1/|det B|)·∑_j |dftN(modState B reps_j Ψ)(u)|²`, where
  `modState B w Ψ x = e^{2πi⟨B^{-T}w, x̃⟩}Ψ(x)`.
- `measAvgL_eq`: `measAvgL B Ψ = (1/|det B|)·∑_j measPn(modState B reps_j Ψ)`, the uniform
  mixture over `L*/ℤⁿ` of the modulated laws (with Parseval: `sum_dftN_modState`).
  `measAvgL_nonneg` and `measAvgL_sum` make it a probability law.
- The identity is applied to the truncated register state directly. This is the physical state,
  and it is exactly the label-cut version of `dftN_cosetPer_Lstar_general`'s state before
  periodization.

**A3. Part 2: off-grid centers, uniform over `δ ∈ [−1/2, 1/2]ⁿ`, and the grid-mismatch TV bound
(`Mismatch.lean`).** The `j`-th component of `measAvgL` is the QFT law of `Ψ_trunc` modulated by
the register frequency `a = D·B^{-T}reps_j ∈ ℝⁿ`, which is off-grid unless `D·L* ⊆ ℤⁿ`. Write
`a = r + δ` with `r = round a ∈ ℤⁿ` and `|δᵢ| ≤ 1/2`.
- `dftN_offState_shift` / `measPn_offState_shift`: the integer part is an exact register shift,
  `measPn(e^{2πi⟨r+δ,x̃⟩/D}Ψ)(u) = measPn(e^{2πi⟨δ,x̃⟩/D}Ψ)(u − r mod D)`. Also `tvDist_shift`:
  TV is invariant under a common shift.
- `tvDist_offState_le`, the grid-mismatch TV bound, uniform over every `δ` with `|δᵢ| ≤ 1/2`:
  `TV(measPn(e^{2πi⟨δ,x̃⟩/D}Ψ_trunc), measPn Ψ_trunc) ≤ mismatchQFT n D t`, where
  `mismatchQFT n D t = 2·√(π n² t² ρ_t(ℤ)/(e D²))`, i.e. `2(nt/D)·√(πρ_t(ℤ)/e)`. The proof
  combines:
  - the primal ℓ² bound (`tvDist_measPn_le`);
  - `|e^{iθ} − 1| ≤ |θ|` with Cauchy–Schwarz (`norm_offPhase_sub_one_sq`);
  - a per-coordinate second moment `∑ₓ x̃ᵢ²|Ψ_trunc|² ≤ (t²ρ_t(ℤ)/(πe))∑ₓ|Ψ_trunc|²`
    (`second_moment_le`, from `y e^{−y} ≤ 1/e`).

  This is the TV bound for the off-grid shift at width `D/(√2t)`: it is small exactly when
  `t ≪ D`.
- `tvDist_offState_ref`, the off-grid cross-term + truncation bound, uniform in `δ`:
  `TV(measPn(e^{2πi⟨δ,x̃⟩/D}Ψ_trunc), pRef t) ≤ deltaQFT n D t + mismatchQFT n D t`.
  - Rather than re-deriving the cross-term (`tvDist_cross_1d`) and truncation
    (`tvDist_trunc_per_explicit`) bounds with a real center offset, the off-grid law is compared
    to the on-grid one. The existing `deltaQFT` then applies unchanged, and the offset costs only
    `mismatchQFT`.
  - Slack, stated honestly: the second-moment step bounds `∑_box ρ_{t/√2}` below by `1`, so
    `mismatchQFT` scales like `n·t^{3/2}/D` rather than the sharp `√n·t/D`.

**A4. Part 3: grid-mismatch transfer and the `hD`-free recovery theorems (`RecoverG.lean`).**
- `regMapG` is the model readout `round(D·B^{-T}w) + z (mod D)`.
  - `modVec_round_class`: the readout's shift `ξ_j = round(D·B^{-T}reps_j) mod D` depends only on
    the class in `L*/ℤⁿ`.
  - `regImageG_eq`: the model register law is `regLawG = ∑_j classProb_j·pRef t(· − ξ_j)`.
- `lift_regMapG_close`: this is where the margin is used. For a typical perturbation, the
  centered lift of the readout is within `r + √n/(2D)` of `B^{-T}w + ℤⁿ`. The rounding error is
  `‖δ/D‖ ≤ √n/(2D)` (`norm_offErr_le`).
- `measAvgL_eq_mix` + `tvDist_regLawG_measAvgL`: `TV(regLawG, measAvgL B Ψ_trunc) ≤ deltaMargin`,
  where `deltaMargin n D t ε = deltaQFT n D t + mismatchQFT n D t + ε/(1−ε)`. It combines the
  class-uniformity term (`tvDist_regLawG_mix`), mixture contraction (`tvDist_mixG_le`) and the
  uniform off-grid bound (`tvDist_offState_ref`).
- `regev_qft_recover_margin` (product form) and `regev_qft_recover_margin_union` (union form).
  - They take `O : MarginProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K D`,
    `hsol`, `hε`, `hsm`, `ht`, `hε' : gridEps (m+2) D t < 1`, `hp` (product form only), `hP`,
    `hc`, `hs`.
  - They conclude
    `((1−ε)/(1+ε))^K·p_red·(1 − 2^{−(m+2)}(1+ε')/(1−ε'))^K − K·deltaMargin (m+2) D t ε ≤ ∑_{u∈qftEventM O} ∏_k measAvgL M.B (psiTrunc t) (u k)`
    (union form: `((1−ε)/(1+ε))^K·p_red − K·2^{−(m+2)}(1+ε')/(1−ε') − K·deltaMargin`).
  - They have no `hdet`, no `hD`, no `DualDiv` and no `hinv`: `D` is arbitrary, e.g. a power of 2.

**Remaining gaps and weakenings after Option A (honest).**
1. **The margin contract: instantiated from an abstract solver (A9).** `MarginProbReductionOracle.spec`
   asks the classical post-processing to succeed for every input within `r + √n/(2D)` of
   `L* + ℤⁿ` whose latent classes lie in `S`. `geomOracle` (A9) proves this spec from a
   `γ`-approximate basis-reduction solver (`ApproxBasisSolver`, a contract, not an
   implementation), the short-basis hypothesis `ShortBasisLe` (`λ_{m+2}(L) ≤ λ`) and the
   parameter relation `γ·μ·(1/T + ρ) < δ₀ ≤ 1`. Still open: LLL in Lean (the solver), a lower
   bound on `p_red = |S|/|det B|^K`, and a regime where the parameter relation is satisfiable
   for realistic `γ·λ` (see A9). Note that the structure alone admits trivial instances whose
   `reduce` consults `x`, `g`; `geomOracle_reduce` shows ours is `decodeW ∘ solve`.
   It is a different contract from `ProbReductionOracle.spec`, and neither implies the other.
2. **`mismatchQFT` is not sharp; closed by `mismatchQFT'` (see A5).** The original
   `mismatchQFT` (`n·t^{3/2}/D`) is kept unchanged. The tightened `mismatchQFT' = O(√n·t/D)` is
   proved and wired through `deltaMargin'` and `regev_qft_recover_margin'` / `_union'`. What is
   left is only the constant: `cMis ≈ 3.48`, against about `0.89` from the sharp discrete variance
   `t²/(4π)`.
3. **The off-grid cross-term and truncation bounds are not re-derived per offset.** The off-grid
   law is compared to the on-grid one (`tvDist_offState_le`), and the existing `deltaQFT` is
   reused. There is no direct bound with a real center offset in `tvDist_cross_1d` /
   `tvDist_trunc_per_explicit`. The route is valid and uniform in `δ ∈ [−1/2,1/2]ⁿ`.
4. **Numeric side conditions: discharged in a concrete regime (A8).** `hsm`, `gridEps < 1`,
   the product-form `hp` and the smallness of `K·deltaMargin'` are proved for the regime
   `σ = 4√y`, `t = 8√y`, `D = 2^(2⌈log₂ y⌉+12)` (`y = m+2+K`). The general theorems keep them
   as hypotheses, and other regimes have to be checked separately (the parametric lemmas
   `smEps_le`, `gridEps_le`, `deltaMargin'_le` reduce this to elementary exponential bounds).
   The constants are not sharp: the `1/25` loss budget is a proof-convenience bound.
5. **Modelling scope.**
   - `measAvgL` is the label-averaged law of the truncated Gaussian on the signed-integer
     register, with the oracle label `x̃ + L`. Gate-level state preparation is out of scope.
   - The `K` runs are i.i.d. (product law).
   - There is no bound for a single fixed label `v₀` (only the label-averaged law).
   - The consistency `measAvgL = measAvg (latEnum …)` when `D·L* ⊆ ℤⁿ` is not formalized; the
     two routes are proved separately.
6. **The relation basis: closed for all finite-order instances (A6, A7).**
   - `relBasisGeneral` (A7) needs only `aᵢ`, `x` and `g` to have finite order. The `_general`
     recovery corollaries take `aᵢ` and `g` of finite order plus `hsol`, which gives `x`
     finite order.
   - `relBasisOfZpowers` (A6) is the cyclic special case.
   - Both bases are noncomputable, analysis-only witnesses. The PID basis and the chosen
     exponents, including `β`, appear only in the theorem statement. Neither the algorithm nor
     the oracle computes them.
   - **Still open:** groups with an element of infinite order, where `L` is not of full rank.
     That case is outside the finite-group setting of the DLP.
   - **Not proved:** basis-independence of `|det B|` for an arbitrary `R : RelBasis`. It is
     only computed for the two constructed bases.

**A5. Tightened grid mismatch `O(√n·t/D)` (`MismatchTight.lean`).**
- **Equal norms (no factor 2).** `tvDist_measPn_le_of_l2_eq`: `‖Ψ‖₂ = ‖Φ‖₂ ⇒ TV(measPn Ψ, measPn Φ) ≤
  ‖Ψ−Φ‖₂/‖Φ‖₂`, directly from `tvDist_sq_le_l2`.
- **Centering instead of the parity split (`n → √n`).**
  - A global unit phase `cPhase = e^{−2πi⟨δ,μ𝟙⟩/D}` does not change `measPn`
    (`measPn_const_mul`). Here `μ = meanT D t` is the exact mean of `ρ_t(r̃)²` over the
    `valMinAbs` box.
  - The phase error becomes `(2π/D)⟨δ, x̃ − μ𝟙⟩`, and the cross terms vanish exactly for **every**
    `D` (`cross_centered_zero`).
  - For even `D` the unpaired endpoint `r̃ = D/2` is absorbed into `μ`, so no exponentially small
    term has to be carried. For odd `D`, `μ = 0`, but this is not needed.
  - The diagonal is the 1-D variance, which is at most the second moment (`sum_centered_sq_le`,
    `diag_centered_le`, `quad_centered_le`).
- **Box mass (`t^{3/2} → t`).** `sum_wTr_ge`: `∑_{r∈ZMod D} ρ_t(r̃)² ≥ e^{−π/2}·min(t,D)/2`. It counts
  the points `0,…,⌊min(t,D)/2⌋`, each of weight `≥ e^{−π/2}`. This uses neither Poisson
  summation nor a tail bound.
- **Bound.** `tvDist_offState_le' (ht : 0 < t) δ (hδ : ∀ i, |δ i| ≤ 1/2)` gives
  `TV(measPn(offState δ Ψ_trunc), measPn Ψ_trunc) ≤ mismatchQFT' n D t`, where
  - `mismatchQFT' n D t = √(π²·n·varBoundT D t / D²)`;
  - `varBoundT D t = 2e^{π/2}·t²·ρ_t(ℤ) / (π·e·min(t, D))`.
  - There is no hypothesis beyond `t > 0`, and `D` is arbitrary.
- **Leading order.** `mismatchQFT'_le (1 ≤ t) (t ≤ D) : mismatchQFT' n D t ≤ cMis·(√n·t/D)`, with
  `cMis = π·√(2e^{π/2}θ(1)/(πe))`.
  - This uses Poisson summation `ρ_t(ℤ) = t·θ(t²)` (`tsum_gauss_eq_theta`) and `θ(t²) ≤ θ(1)`.
  - Numerically `θ(1) ≈ 1.0864` and `cMis ≈ 3.48`; these values are not formalized.
- **Wiring.** `deltaMargin' = deltaQFT + mismatchQFT' + ε/(1−ε)`, `tvDist_regLawG_measAvgL'`,
  `regev_qft_recover_margin'` (product form) and `regev_qft_recover_margin_union'` (union form).
  They have the same hypotheses as the unprimed versions; only `deltaMargin` becomes `deltaMargin'`.
- **Not done.**
  - The sharp discrete variance bound `E[x̃²] ≤ t²/(4π)` is not formalized. It is true, since
    the discrete Gaussian's variance is at most the continuous one by Poisson summation, and
    truncation to the box (−D/2, D/2] does not raise the second moment: every point outside the
    box has `x² ≥ D²/4`, which is at least `x²` anywhere inside it.
  - So `cMis` is about 4× the sharp constant `√π/2 ≈ 0.89`.

**A6. An explicit `RelBasis` for a DLP instance (`RelBasisExplicit.lean`).**
- **Setup.** Coordinates are `(a₀,…,a_{m−1}, x, g)`. Assume `aᵢ = g^{αᵢ}`, `x = g^β` and
  `r = ord(g) > 0`, and let `E = expVec α β = (α, β, 1)`.
- **Membership.** `eval_base_eq : eval (base a x g) z = g^{E·z}` and
  `mem_relationLattice_iff : z ∈ relationLattice a x g ↔ (ord g : ℤ) ∣ E·z`.
- **Basis.** `B = shearEquiv E r` acts by `(Bv)ᵢ = vᵢ` (`i ≠ last`) and
  `(Bv)_last = (r+1)v_last − E·v`.
  - Its columns are `eᵢ − αᵢe_g` (`i < m`), `e_x − βe_g` (that is, `wVec m β`) and `r·e_g`.
  - The inverse has last coordinate `(E·u)/r`, and `det_shearEquiv : det B = r` (lower triangular).
- **`relBasisOfExp α β ha hx hg : RelBasis a x g`.**
  - `maps` follows from `dot_intShear : E·(Bz) = r·z_last`.
  - `onto` solves for the last coordinate: `z_last = (E·w)/r`.
  - Also: `relBasisOfExp_B : B (intVec z) = intVec (intShear E r z)` and
    `absDet_relBasisOfExp : absDet B = ord(g)`.
- **`relBasisOfZpowers (ha : ∀ i, a i ∈ Subgroup.zpowers g) (hsol : ∃ k, x = g^k) (hg : IsOfFinOrder g)`.**
  This chooses the exponents. With it, `absDet_relBasisOfZpowers` gives `absDet B = ord(g)`, and
  `canonN_relBasisOfZpowers` gives exactly `ord(g)` classes of `L*/ℤ^{m+2}`.
- **`dlpModel R D hσ ht`.** `R.model` with grid `gridP D = D⁻¹·id`, center `0` and
  `s = dualWidthRho t`.
- **Corollaries.**
  - `regev_qft_recover_margin'_rel` and `regev_qft_recover_margin_union'_rel` hold for any
    `R : RelBasis`. The hypotheses `hP`, `hc` and `hs` are discharged by construction.
  - `regev_qft_recover_margin'_explicit` and `regev_qft_recover_margin_union'_explicit` take
    `ha`, `hsol` and `hg` instead of a `RelBasis` hypothesis, and give the same bounds as
    `regev_qft_recover_margin'` / `_union'` for `measAvgL (relBasisOfZpowers ha hsol hg).B`.
  - Their remaining hypotheses are the margin oracle `O` on `dlpModel`, `hε`, `hsm`
    (`ℤ^{m+2}`-smoothing at `σ`), `gridEps < 1` and, in product form only, `hp`.

**A7. A general-index `RelBasis`: `L = ker φ` (`RelBasisGeneral.lean`).**
- **The lattice.** `evalHom a x g : ℤ^{m+2} →+ Additive G` with `φ(z) = ∏ⱼ baseⱼ^{zⱼ}` and
  `relSub a x g = ker φ`. `mem_relSub : z ∈ relSub a x g ↔ z ∈ relationLattice a x g`.
  `imCard a x g = Nat.card (Set.range (eval (base a x g)))` is `|im φ|`.
- **Full rank.** Assume `ha : ∀ i, IsOfFinOrder (a i)`, `hx : IsOfFinOrder x` and
  `hg : IsOfFinOrder g`.
  - `range_eval_finite` (reduce each exponent mod its order) and
    `card_quot_relSub : Nat.card (ℤ^{m+2} ⧸ L) = imCard`, by the first isomorphism theorem.
  - `finite_quot_relSub` and `finrank_relSub : finrank L = m + 2` (`Submodule.finiteQuotient_iff`).
- **Basis.** `relSubBasis` is the `Submodule.basisOfPid` basis of `L`, reindexed to `Fin (m+2)`.
  `relMat` is the integer matrix whose columns are those basis vectors.
  - `natAbs_det_relMat : |det relMat| = imCard`, via `Submodule.natAbs_det_basis_change`, so
    `|det| = [ℤ^{m+2} : L] = |im φ|`.
- **`relBasisGeneral ha hx hg : RelBasis a x g`** has `B = matEquiv relMat` (`v ↦ A·v` on `ℝ^{m+2}`).
  - `absDet_relBasisGeneral : absDet B = imCard a x g`.
  - `canonN_relBasisGeneral : (canonN _ : ℝ) = imCard a x g`.
- **Cyclic case.** `range_eval_eq_zpowers` (`im φ = ⟨g⟩` when `aᵢ, x ∈ ⟨g⟩`),
  `imCard_eq_orderOf : imCard a x g = orderOf g` and `canonN_relBasisOfZpowers_eq_imCard`.
  `relBasisOfZpowers` therefore gives the same class count as the general basis.
- **Recovery.** `regev_qft_recover_margin'_general` and `regev_qft_recover_margin_union'_general`
  take `(ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k, x = g ^ k) (hg : IsOfFinOrder g)` and use
  the basis `relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg`.
  - The other hypotheses are as in `_explicit`: `hσ`, `ht`, the margin oracle `O` on
    `dlpModel`, `hε`, `hsm`, `gridEps < 1`, and `hp` (product form only).

**A8. Numeric discharge of the side conditions (`NumericDischarge.lean`).**
- **Parametric bounds.**
  - `wrapTail_le_geom : ρ_a(ℤ∖0) ≤ 2q/(1−q)`, `q = e^{−π/a²}` (from `z² ≥ |z|`), and
    `wrapTail_le_four : ρ_a(ℤ∖0) ≤ 4q` when `q ≤ 1/2`.
  - `smEps n σ = (1 + ρ_{1/σ}(ℤ∖0))ⁿ − 1`. `isSmooth_refl_smEps : IsSmooth (refl) (smEps n σ) σ`
    is exact (from `rhoSum_dualPts_scalar` with `D = 1`), and
    `smEps_le : n·e^{−πσ²} ≤ 1/8 → smEps n σ ≤ 8n·e^{−πσ²}`.
  - `gridEps_le : n·e^{−πD²/(2t²)} ≤ 1/8 → gridEps n D t ≤ 8n·e^{−πD²/(2t²)}`.
  - `theta1_one_le : θ(1) ≤ 3/2`, `tsum_gauss_le_two_mul : 1 ≤ t → ρ_t(ℤ) ≤ 2t`,
    `cMis_le : cMis ≤ 5`.
  - `deltaQFT_le` (`1 ≤ t`, `e₁ = e^{−πD²/(4t²)} ≤ 1/2`, `e₂ = e^{−πt²/4} ≤ 1/4`):
    `deltaQFT n D t ≤ 2√(16·n·t·e₁) + 12√2·n·t·e₂`.
  - `deltaMargin'_le` (also `t ≤ D`, `0 ≤ ε ≤ 1/2`): adds `5·√n·t/D + 2ε`.
- **The regime** (`y = m+2+K`): `σC = 4√y`, `tC = 8√y`, `DC = 2^(2⌈log₂ y⌉+12)` (a power of 2
  with `4096·y² ≤ D ≤ 16384·y²`, `DC_ge`), `epsC = smEps (m+2) σC`.
  - `K_mul_epsC_le : K·ε ≤ 1/144`, `epsC_le_sixth`, `factorC_ge : 49/50 ≤ ((1−ε)/(1+ε))^K`.
  - `gridEpsC_le : gridEps ≤ 1/1250`, `cosetC_le : 2^{−(m+2)}(1+γ)/(1−γ) ≤ (101/100)·2^{−(m+2)}`.
  - `K_mul_deltaMarginC_le : K·deltaMargin' ≤ 1/25` (truncation ≤ 1/1000 + 1/100, mismatch
    ≤ 1/100, smoothing `2Kε ≤ 1/72`).
- **Corollaries** (hypotheses only `ha`, `hsol`, `hg` and the margin oracle `O` on
  `dlpModel (relBasisGeneral …) (DC m K) (σC_pos m K) (tC_pos m K)`):
  - `regev_qft_recover_concrete_union`:
    `49/50·p_red − (101/100)·K·2^{−(m+2)} − 1/25 ≤ ∑_{u∈qftEventM O} ∏_k measAvgL B (psiTrunc tC) (u k)`.
  - `regev_qft_recover_concrete`:
    `49/50·p_red·(1 − (101/100)·2^{−(m+2)})^K − 1/25 ≤ …`.
  - `regev_qft_recover_concrete_pos`: the success probability is `> 0` whenever
    `p_red > (50/49)·((101/100)·K·2^{−(m+2)} + 1/25)`.
- **Numbers.** For `K ≪ 2^{m+2}` the threshold is about `0.0408`. Examples:
  `(m, K) = (20, 32)`: `D = 2^24`, `t ≈ 58.8`, threshold `≈ 0.04082`;
  `(2046, 50)`: `D = 2^36`, threshold `≈ 0.04082`; `(3, 8)`: `D = 2^20`, threshold `≈ 0.2985`
  (dominated by `K·2^{−(m+2)}`).
- **Honest caveats.** `D` is polynomial in `y` (`2⌈log₂ y⌉ + 12` qubits per coordinate), not
  astronomical. The union-form coset term `K·2^{−(m+2)}` is intrinsic to the per-sample
  Banaszczyk bound, so the threshold only becomes small when `K ≪ 2^{m+2}`; the product form
  decays like `(1 − 2^{−(m+2)})^K`. The `1/25` budget is loose (the true mismatch term at
  `(20, 32)` is about `0.0018`).

**A9. Geometric reduction: a concrete `MarginProbReductionOracle` (`GeometricReduction.lean`).**
- **Embedding lattice.** Points `(z, e) ∈ EPt n K = ℤⁿ × ℤ^K` with
  `embSq v T (z, e) = ‖z‖² + T²·∑ₖ (⟨z, v_k⟩ + e_k)²` (`K` samples `v_k`, scaling `T`).
- **Integrality.** `inner_dualVec_int : z ∈ L → ⟨z, B^{-T}w⟩ ∈ ℤ` (`R : RelBasis`).
- **Non-degeneracy.** `Sep B L λ δ₀ w`: every `z ∉ L` with `‖z‖ ≤ λ` has some `k` with
  `dist(⟨z, B^{-T}w_k⟩, ℤ) ≥ δ₀`. `Sep.of_classes`: it depends only on the classes.
  `sep_of_gen`: if the classes satisfy the rank condition (`⟨z, y_k⟩ ∈ ℤ ∀k ⇒ z ∈ L`, i.e. they
  generate `L*/ℤⁿ`) and `N·L* ⊆ ℤⁿ`, then `Sep` holds at every radius with gap `1/N`.
- **Short vectors.** With `Y_k ∈ B^{-T}w_k + ℤⁿ`, `‖v_k − Y_k‖ ≤ ρ`:
  - `embSq_canon_le`: `z ∈ L`, `‖z‖ ≤ λ` ⇒ `embSq v T (z, canonE Y z) ≤ λ²(1 + T²Kρ²)`.
  - `short_mem_canon` (**short embedding vectors project to `L`**): `Sep B L λ δ₀ w`, `T > 0`,
    `λ(1/T + ρ) < δ₀ ≤ 1`, `embSq v T p ≤ λ²` ⇒ `p.1 ∈ L` and `p.2 k = −⟨p.1, Y_k⟩`.
  - `span_of_canon`: `n` independent, primitive embedding points with canonical shifts project
    to a spanning family of `L` (rank argument via `LinearIndependent.finCons'`).
- **Solver contract.** `ApproxBasisSolver n K T γ`: `solve v : Fin n → EPt n K`, linearly
  independent, primitive, and `γ`-short relative to `λₙ` of the embedding lattice (if `n`
  independent points have `embSq ≤ μ²`, every output has `embSq ≤ γ²μ²`). LLL satisfies this
  with `γ = 2^{(n+K−1)/2}`; that is not formalized.
- **Oracle.** `geomOracle R hMB hB reps hreps Sol D λ δ₀ hT hγ hλ hδ hL hpar`, with
  `hL : ShortBasisLe a x g λ` (`λ_{m+2}(L) ≤ λ`, named hypothesis) and
  `hpar : γ·μ·(1/T + ρ) < δ₀`, `μ = muE λ T K ρ = λ√(1 + T²Kρ²)`, `ρ = M.marginRadius D`:
  - `S` = class tuples with `Sep B L (γμ) δ₀`; `p_red = |S|/|det B|^K` (exact density).
  - `reduce v = decodeW m (proj ∘ Sol.solve v)` (`geomOracle_reduce`); `decodeW` is the
    analysis-only integer linear-algebra step returning some `w_k` in the span.
  - `spec` is proved: solver output projects into `L` and spans it, so `w_{k₀} ∈ span`.
  - `geomOracle_mem_S_of_gen`: non-degenerate tuples lie in `S` when `δ₀ ≤ 1/N'`, `N'·L* ⊆ ℤⁿ`.
- **End to end.** `regev_qft_recover_geom_union` / `regev_qft_recover_geom` plug
  `geomOracleC` into the step-1 regime:
  `49/50·p_red − (101/100)·K·2^{−(m+2)} − 1/25 ≤ ∑_{u∈qftEventM O} ∏ₖ measAvgL B (psiTrunc tC) (u k)`.
- **Honest caveats.**
  - No lower bound on `p_red` is proved (the density of `Sep` tuples; Regev's argument bounds it
    by a union over short `z ∉ L`).
  - `ShortBasisLe` and `hpar` are named hypotheses. In the step-1 regime the margin radius is
    `ρ = √(m+2)·(1/(8√2·√y) + 1/(2D)) ≈ 0.056` at `(m, K) = (20, 32)`, so `hpar` forces
    `γ·λ ≲ 2` even with the best `T`: not satisfiable for realistic `γ·λ`. A regime with `t`
    (hence `D`) scaled to `t ≫ γλ√(nK)` is needed.
  - The solver contract is now met by `lllSolver` (A14).

**A10. The rescaled regime: `hpar` proved for any `γ` (`ScaledRegime.lean`).**
- **Formulas** (`n = m+2`, `y = n+K`, `K ≥ 1`, scale `M_s ≥ 1` with `γ·λ ≤ δ₀·M_s`):
  - `σ = 4√y` (unchanged), `t = tS = 16·M_s·√(nK) + 8√y`;
  - `D = DS = 2^kS`, `kS = 3⌈log₂ y⌉ + 2⌈log₂ M_s⌉ + 14` (`DS_ge : 16384·y³·M_s² ≤ D`);
  - `ρ = rhoS = √n·(1/(√2·t) + 1/(2D))` (= the model's margin radius, `marginRadius_dlpModelS`);
  - `T = TS = 1/(ρ√K)`, so `μ = √2·λ` and `γμ(1/T + ρ) = √2·γλ·ρ(√K + 1)`.
- **Budget, re-checked** (uniform in `M_s`): `gridEpsS_le : gridEps ≤ 1/1250` and
  `K_mul_deltaMarginS_le : K·deltaMargin' ≤ 1/25` (truncation `≤ 1/1000 + 1/100`, mismatch
  `≤ 1/100`, smoothing `≤ 1/72`). The truncation term `K·n·t·e^{−πD²/(4t²)}` is why `D` carries
  `M_s²` rather than `M_s`: with `D = Θ(K√n·t)` alone, `D/t` would not grow with `M_s` and the
  factor `t` would not be absorbed.
- **`hpar_scaled`**: `γλ ≤ δ₀·M_s → γ·muE λ T K ρ·(1/T + ρ) < δ₀` (in fact `≤ δ₀/2`).
- **Corollaries.** `regev_qft_recover_scaled(_union)` (any margin oracle on `modelS`), and
  `regev_qft_recover_geom_scaled(_union)` for `geomOracleS` (the geometric oracle with
  `T = TS` and `hpar` proved). Remaining hypotheses: `ShortBasisLe a x g λ`, the solver's
  `γ`-contract (`ApproxBasisSolver (m+2) K (TS m K M_s) γ`), `γλ ≤ δ₀·M_s`, `0 < δ₀ ≤ 1`;
  the `Sep`/rank condition enters through `S` and `p_red`.
- **Qubits per coordinate** `log₂ D = 3⌈log₂ y⌉ + 2⌈log₂ M_s⌉ + 14`. With LLL
  `γ = 2^{(n+K−1)/2}`: `log₂ M_s ≈ (n+K−1)/2 + log₂ λ + log₂(1/δ₀)`, so
  `log₂ D ≈ (n + K − 1) + 2log₂ λ + 2log₂(1/δ₀) + 3⌈log₂ y⌉ + 14`, total `n·log₂ D` qubits.
  Examples (`λ = 16`): `(m, K) = (20, 32)`, `δ₀ = 1/8`: `log₂ D = 100` (2200 qubits);
  same with `δ₀ = 1/N`, `N = 2^{2048}`: `log₂ D = 4190`; `(126, 16)`, `δ₀ = 1/8`: `196`;
  `(2046, 50)`, `δ₀ = 1/8`: `2162`.

**A11. A lower bound on `p_red` (`PredBound.lean`).**
- **Duality** `mem_of_inner_int`: `⟨z, B^{-T}w⟩ ∈ ℤ` for all `w` ⇒ `z ∈ L` (`L = (L*)*`).
- **Far class** `exists_far_class`: for `z ∉ L`, `⟨z,·⟩ : L*/ℤⁿ → ℝ/ℤ` is a nontrivial
  homomorphism; some multiple `h = k·w` has `dist(⟨z, B^{-T}h⟩, ℤ) ≥ 1/4` (`exists_far_multiple`).
- **Bad fraction ≤ 1/2** `two_mul_card_badSet_le`: for `δ₀ ≤ 1/8`, translation by `h` is an
  injection on classes that maps bad to good, so `2·|bad z| ≤ N`.
- **Count** `card_shortBox`: `‖z‖ ≤ r ⇒ z ∈ [−⌊r⌋, ⌊r⌋]ⁿ`, `(2⌊r⌋+1)ⁿ` points.
- **Union bound** `card_compl_sep_le` / `density_sep_ge` (generic `c`):
  if `c·|bad z| ≤ N` for every short `z ∉ L`, then `|S|/N^K ≥ 1 − (2⌊r⌋+1)ⁿ/c^K`.
- **Wired into `geomOracle`**: `geomOracle_p_red_ge_of` (named hypothesis: bad fraction `≤ 1/c`)
  and `geomOracle_p_red_ge` (`δ₀ ≤ 1/8`, `c = 2`, no hypothesis):
  `p_red ≥ 1 − (2⌊γμ⌋+1)^{m+2}/2^K`.
- **Final corollary** `regev_qft_recover_final` (`δ₀ ≤ 1/8`, `γλ ≤ δ₀·M_s`, `μ = √2·λ` via `muE_TS`):
  `49/50·(1 − (2⌊√2·γλ⌋+1)^{m+2}/2^K) − 101/100·K·2^{−(m+2)} − 1/25 ≤ P[success]`.
  Remaining hypotheses: `ShortBasisLe a x g λ` and the solver's `γ` contract. There is no `Sep`/rank hypothesis.
- **Caveat.** The `1/2` is sharp in general: if the image of `⟨z,·⟩` has order 2, half
  the classes have `⟨z, ·⟩ ∈ ℤ`. So the bound is useful only when
  `K > n·log₂(2√2γλ + 1)`. With LLL `γ = 2^{(n+K−1)/2}` this needs `K ≳ n(n+K)/2`, which never
  holds for `n ≥ 2`, so **with the LLL γ the bound is vacuous**. For polynomial `γ` it is useful.
  Example: `γ = 1`, `λ = 16`, `(m, K) = (20, 130)`, `δ₀ = 1/8`, `M_s = 128`:
  `p_red ≥ 1 − 45²²/2¹³⁰ ≈ 0.9983`, success `≥ 0.938`, `log₂ D = 52` (1144 qubits).
  A sharper bound needs a minimum image order `d_min` (the bad fraction is then about `2δ₀ + 1/d_min`). This
  is the named hypothesis `hbad` with `c = 1/β` in `geomOracle_p_red_ge_of`. *Update:* discharged in A12.

**A12. The bad fraction from `d_min` (`DminBound.lean`).**
- **Exact denominator** `exists_exact_denom`: for `z ∉ L`, some `w` has `⟨z, B^{-T}w⟩ = p/d` with
  `IsCoprime d p`, `d ∣ N`, `d ≥ 2`, hence `minFac N ≤ d` (`N = |L*/ℤⁿ|`; uses `N·L* ⊆ ℤⁿ`).
- **Grid count** `card_near_le`: for `0 ≤ δ₀`, at most `2δ₀d + 1` of the points `x + kp/d`
  (`k < d`) lie within open distance `δ₀` of `ℤ`, for any shift `x`. The proof injects `k` into the integers in an open
  interval of length `2δ₀d`.
- **Orbit averaging** `card_badSet_le_of_denom`: `d·|bad z| ≤ N·(2δ₀d + 1)` (translation by
  `k·w`, `k < d`, is a bijection on classes).
- `card_badSet_le_dmin`: `|bad z| ≤ (2δ₀ + 1/minFac N)·N` for every `z ∉ L`, `δ₀ ≥ 0`.
- `geomOracle_p_red_ge_dmin`: `p_red ≥ 1 − (2⌊γμ⌋+1)^{m+2}·(2δ₀ + 1/minFac N)^K`.
- `regev_qft_recover_dmin` (rescaled regime): hypotheses `ShortBasisLe`, the `γ` contract,
  `γλ ≤ δ₀·M_s`, `0 < δ₀ ≤ 1`, `0 < d_min ≤ minFac (imCard a x g)`:
  `49/50·(1 − (2⌊√2γλ⌋+1)^{m+2}·(2δ₀ + 1/d_min)^K) − 101/100·K·2^{−(m+2)} − 1/25 ≤ P[success]`.
- `regev_qft_recover_prime`: same with `d_min = imCard a x g` under `(imCard a x g).Prime`.

**A13. The LLL factor `γ = 2^{(n+K−1)/2}` gives a non-vacuous bound (`LLLGamma.lean`).**
- `two_pow_mul_b_sq_le`: `2^n(2δ₀)² ≤ u²`, `2^n ≤ v²d²` ⇒ `2^n(2δ₀ + 1/d)² ≤ (u+v)²`.
  `δ₀ ≤ 2^{−n/2−3}` gives `u = 1/4`. `d_min ≥ 2^{n/2+3}` gives `v = 1/8`, so `2^{n/2}b ≤ 3/8`.
  `d_min ≥ 2^{n/2+2}` gives only `v = 1/4`, so `2^{n/2}b ≤ 1/2`.
- `lll_loss_sq_le`: for `1 ≤ γ`, `γ² ≤ 2^{n+K−1}` and `2^n b² ≤ q²`,
  `((2⌊√2γλ⌋+1)^n·b^K)² ≤ (2√2λ+1)^{2n}·2^{n(n−1)}·q^{2K}`. The `2^{nK/2}` from `γ^n` cancels.
- `regev_qft_recover_lll` (parametric): add `1 ≤ γ`, `γ² ≤ 2^{n+K−1}`,
  `2^n(2δ₀+1/d_min)² ≤ q²` and `(2√2λ+1)^{2n}·2^{n(n−1)}·q^{2K} ≤ ε²`. Then
  `P[success] ≥ 49/50·(1 − ε) − 101/100·K·2^{−n} − 1/25`. The last hypothesis holds once
  `K·log₂(1/q²) ≥ 2n·log₂(2√2λ+1) + n(n−1) + 2log₂(1/ε)`, so `K = O(n² + n log λ)` suffices
  (now a theorem: `loss_Kn` / `regev_qft_recover_lllN`, A15).
- **Concrete check** (`n = 16`, `K = 160`, `λ = 16`, `γ² ≤ 2^{175}` (so `γ = 2^{87.5}` is allowed),
  `δ₀ = 2^{−11}`, `d_min = 2^{11}`, `M_s = 2^{103}`). Everything is proved with `norm_num`:
  - `loss_lll16`: `b = 3·2^{−11}` and `(2⌊16√2γ⌋+1)^{16}·b^{160} < 2^{−17}`, via `⌊16√2γ⌋ ≤ 2^{92}`.
  - `p_red_lll16`: `p_red > 1 − 2^{−17} > 0.99999`.
  - `regev_qft_recover_lll16`: `P[success] ≥ 0.937`.
  - `kS_lll16`: `log₂ D = 244`, i.e. 3904 qubits.
  - `M_s = 2^{103}` satisfies `γλ ≤ δ₀M_s` (`hM_lll16`).
- **Polynomial size.** `log₂ M_s ≈ (n+K)/2 + n/2 + log₂ λ + 3`, so
  `log₂ D = 3⌈log₂ y⌉ + 2⌈log₂ M_s⌉ + 14 = O(n² + n log λ)` when `K = O(n² + n log λ)`
  (proved for the explicit choice: `kS_le_gen`, A15).
- **Prime order.** `regev_qft_recover_prime` uses `d_min = |im φ|`, so `d_min ≥ 2^{n/2+3}` only
  asks for `|im φ| ≥ 2^{n/2+3}`.
- The `ApproxBasisSolver` contract is discharged by `lllSolver` (A14; non-executable, classical choice).

**A14. LLL in Lean (layer b, done).**
- **Done, (a) + (c), `LLLReduced.lean`** (abstract, any real inner product space; Mathlib `gramSchmidt`):
  - `gs_expand`: `b_j = b*_j + ∑_{i<j} μ_{ji} b*_i`; `norm_sq_eq_gs`: `‖b_j‖² = ‖b*_j‖² + ∑_{i<j} μ_{ji}²‖b*_i‖²`.
  - `gs_le_norm_of_coeff`: if `x = ∑ c_i b_i` (integer `c`) has top nonzero coefficient at `k`, then
    `‖b*_k‖ ≤ ‖x‖`.
  - `SizeReduced`, `Lovasz` (`δ = 3/4`), `LLLReduced`, `Siegel`; `siegel_of_lll`.
  - `lll_norm_le`: size-reduced + Siegel ⇒ `‖b_j‖² ≤ 2^k‖b*_k‖²` for `j ≤ k`.
  - **`lll_approx`**: for `n ≤ d` lattice vectors `f_i = ∑ C_{il} b_l` with `ℤ`-independent `C`
    and `‖f_i‖ ≤ μ`, every `b_j` with `j < n` has `‖b_j‖² ≤ 2^{d−1}μ²`. With `d = n+K` this is
    exactly the `approx` field's `γ² = 2^{n+K−1}`. No real independence of `b` is needed.
- **Done, (b) + (d), `LLLExists.lean`** (lattice `M` with `φ : M →ₗ[ℤ] E`):
  - `gso_unique`: `u = b*_j` iff `u − b_j ∈ span(b_{<j})` and `u ⟂ b_{<j}`. Consequences:
    `gso_tri` (triangular unimodular changes keep `b*`) and `gso_congr`.
  - Swap of `b_k, b_{k+1}`: `gso_swap_lt` and `gso_swap_gt` (`b*` unchanged off `k, k+1`), `gso_swap_k`
    (`b*'_k = b*_{k+1} + μ b*_k`), `norm_gso_swap_k`, and `norm_gso_swap_k1_le` (`‖b*'_{k+1}‖ ≤ ‖b*_k‖`).
  - `exists_row_reduce` and `exists_size_reduced`: integer triangular size reduction keeps `Spans`
    (`span_ℤ = ⊤`) and `b*`, and gives `SizeReduced`. `spans_swap`.
  - **`exists_lll_reduced`**: if `{x : ‖φ x‖² ≤ R}` is finite for every `R` and some family spans,
    an LLL-reduced (`δ = 3/4`) spanning family exists. Termination is replaced by the
    potential argument: lexicographic minimization of `(‖b*_i‖²)_i` over the *finite* set
    of size-reduced spanning families with `‖b*_i‖² ≤ R₀`. A Lovász failure gives a smaller
    swap. There is no fuel and no executable algorithm (the solver is noncomputable anyway).
- **Done, (e), `LLLSolver.lean`** (the concrete solver):
  - `embMap v T : EPt n K →ₗ[ℤ] ℓ²(Fin n ⊕ Fin K)`, `(z, e) ↦ (z, T(⟨z, v_k⟩ + e_k))`, with
    `embMap_norm_sq : ‖embMap v T p‖² = embSq v T p`; `embMap_finite` (`T > 0`): every
    `embSq`-ball has finitely many points.
  - `stdBasis`, `linInd_of_spans` (a spanning `d`-family in `ℤ^d` is a basis, via the Orzech
    property), `primitive_castAdd` (the first `n` vectors of a basis are primitive).
  - **`lllSolver (hT : 0 < T) : ApproxBasisSolver n K T (√(2^{n+K−1}))`**: `solve v` = the first
    `n` vectors of an LLL-reduced basis of `ℤ^{n+K}` under `embSq v T` (classical choice from
    `exists_lll_reduced`). `γ² = 2^{n+K−1}` exactly (`lllSolver_gamma_sq`), `1 ≤ γ`. The contract
    is met as stated; no field was changed.
  - **`regev_qft_recover_lllC`** and **`regev_qft_recover_lll16C`**: `regev_qft_recover_lll(16)`
    with `Sol := lllSolS` (`lllSolver` at `T = TS m K Ms`). No solver hypothesis is left; the
    `n = 16` result needs only `ShortBasisLe a x g 16` and `2^11 ≤ minFac |im φ|`.
- **Caveat (not a gap in the proofs):** the solver is not executable. It is defined by
  classical choice, and "termination" is the finite-set potential argument above, not a
  run-time bound on an algorithm. A polynomial-time step count is not formalized.

**A15. End-to-end corollaries with the concrete LLL solver (`LLLCorollaries.lean`).**
- **Prime order + LLL.** `regev_qft_recover_prime_lll`: `regev_qft_recover_lllC` with
  `d_min = |im φ|` (from `|im φ|` prime). `regev_qft_recover_prime_lll16` (`n = 16`, `K = 160`,
  `λ = 16`, `δ₀ = 2^{−11}`, `M_s = 2^{103}`): `P[success] ≥ 0.937` from only `|im φ|` prime,
  `2^{11} ≤ |im φ|` and `ShortBasisLe a x g 16` (plus finite order of `aᵢ`, `g` and `x ∈ ⟨g⟩`).
- **Cyclic DLP + LLL.** `regev_qft_recover_cyclic_lll(16)`: hypotheses `aᵢ ∈ ⟨g⟩`, `x ∈ ⟨g⟩`,
  `ord g` prime (and, for `n = 16`, `2^{11} ≤ ord g` and `ShortBasisLe a x g 16`). Finite order
  of `aᵢ`, `g` is derived; `|im φ| = ord g` is `imCard_eq_orderOf`. The oracle still runs on
  `modelS = dlpModel (relC …)` (the general basis); `canonN_relBasisOfZpowers_eq_relC` shows
  the cyclic basis `relBasisOfZpowers` has the same `ord g` classes, but the pipeline is not
  re-instantiated on it (not needed: the lattice and the class count are the same).
- **General `n` (`LLLGeneral.lean`).** Explicit parameters for `n = m + 2`, `λ ≤ 2^l`, target
  `ε = 2^{−r}`: `K = Kn n l r = n(l+2) + n² + r`, `δ₀ = 2^{−(n+3)}`, `q = 1/2`,
  `M_s = 2^{sMs}`, `sMs = 2n + K + l + 3`.
  - `loss_Kn`: `(2√2λ+1)^{2n}·2^{n(n−1)}·(1/4)^K ≤ 2^{−2r}`, i.e. `K = O(n² + n log λ)` is a theorem.
  - `hM_gen` (`γλ ≤ δ₀M_s` with `γ = √(2^{n+K−1})`), `hbq_gen` (`2^n(2δ₀+1/d)² ≤ 1/4` from
    `16·2^n ≤ d²`, i.e. `d ≥ 2^{n/2+2}`).
  - `kS_gen_eq`: `log₂ D = kS = 3⌈log₂(n+K)⌉ + 2·sMs + 14`; `kS_le_gen`: `≤ 7n + 5K + 2l + 20`.
  - **`regev_qft_recover_lllN`**: `P[success] ≥ 49/50·(1 − 2^{−r}) − 101/100·K·2^{−n} − 1/25` from
    `ShortBasisLe a x g λ`, `λ ≤ 2^l`, `0 < d_min ≤ minFac |im φ|`, `16·2^n ≤ d_min²`.
    `regev_qft_recover_prime_lllN` (`|im φ|` prime, `16·2^n ≤ |im φ|²`) and
    `regev_qft_recover_cyclic_lllN` (`aᵢ ∈ ⟨g⟩`, `ord g` prime, `16·2^n ≤ (ord g)²`).
  - Non-vacuity: `lllN_example_bound` (`n = 16`, `l = 4`, `r = 10`, `K = 362`): bound `≥ 0.93`;
    `lllN_example_kS`: `log₂ D ≤ 1950` (the hand-tuned `n = 16` route has `244`).
  - **Caveat:** the `K·2^{−n}` term is not absorbed. The bound is non-trivial only while
    `K = n(l+2) + n² + r ≪ 2^n`, so large `λ` relative to `2^n/n` makes it vacuous.
- **Remaining hypotheses** for the end-to-end results: `ShortBasisLe` (a short basis of the relation
  lattice exists, `λ` bound), the `d_min` / primality condition, finite order (or `aᵢ ∈ ⟨g⟩`),
  `x ∈ ⟨g⟩`. The solver is non-executable (A14).

## Semaev summation-polynomial degree wall (`Semaev/`, library `Semaev`)

A separate library formalizing the **exact per-variable degree** of Semaev's summation
polynomials `S_n` for a short Weierstrass curve `y² = x³ + A x + B`, the degree wall behind
Barrier 2 of the ECDLP index-calculus analysis (`ecdlp-barriers`). It imports only Lean core
(no Mathlib): multivariate polynomials (`Semaev/MvPoly.lean`) and the Sylvester resultant
(`Semaev/Resultant.lean`) are built from scratch on `Lean.Grind.CommRing`.

- **Setting.** Over any integral domain `R` (`Semaev.IsDomain R`). `S₂(X₀,X₁) = X₀ − X₁`,
  `S₃` is the standard short-Weierstrass formula, and for `n ≥ 3`,
  `S_{n+1} = Res_U(S_n(…, U), S₃(X_{n-1}, X_n, U))`.
- **Leading coefficient.** `S_degInLe_and_topCoeff`: for `n ≥ 3`, `i < n`,
  `deg_{X_i}(S_n) ≤ 2^(n−2)` and `[X_i^(2^(n−2))] S_n = (S_{n−1} with X_i omitted)²`.
- **Exact degree wall.** `S_degIn_eq`: `deg_{X_i}(S_n) = 2^(n − 2)` for all `n ≥ 3`, `i < n`;
  concrete cases `S3_degIn_eq` (2), `S4_degIn_eq` (4), `S5_degIn_eq` (8).
- **Barrier 2 corollaries (`Semaev/DegreeWall.lean`).** `decomposition_var_deg_eq`,
  `semaev_degree_doubling` (`deg(S_{n+1}) = 2·deg(S_n)`), `semaev_degree_strict_mono`,
  `bezout_degree_wall` (`= 2^(m−1)·fbSize^m`) and `macaulay_degree_wall`
  (`= 2^(m−1) + m·(fbSize − 1)`).
- **Non-claims.** This proves the degree statement only. It does not prove anything about the
  solvability, complexity, or hardness of ECDLP, nor that the Semaev system is solved by
  Gröbner/XL methods at the Bézout or Macaulay bounds (those bounds are stated as definitions).
- **Check.** `lake build` builds both `QWEEG` and `Semaev` (both are default targets);
  `lake env lean scripts/Axioms.lean` now also prints the 20 `Semaev.*` theorems, which CI's
  axiom check covers. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
