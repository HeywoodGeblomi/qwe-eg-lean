module

public import QWEEG.Basic
public import QWEEG.EncodingSoundness
public import QWEEG.Examples.Witness
public import QWEEG.ResourceBudget
public import QWEEG.Recovery
public import QWEEG.SuccessProbability
public import QWEEG.DualLattice
public import QWEEG.DiscreteGaussian
public import QWEEG.Sampling
public import QWEEG.Rounding
public import QWEEG.Poisson
public import QWEEG.Banaszczyk
public import QWEEG.LatticeGaussian
public import QWEEG.PoissonZn
public import QWEEG.LatticeSampling
public import QWEEG.RealDecoder
public import QWEEG.RegevCoset
public import QWEEG.Smoothing
public import QWEEG.PoissonDiag
public import QWEEG.PoissonGeneral
public import QWEEG.DualCoset
public import QWEEG.MultiSample
public import QWEEG.IntegralBasis
public import QWEEG.DualCosetFin
public import QWEEG.ProbOracle
public import QWEEG.QFT
public import QWEEG.QFTWrap
public import QWEEG.QFTRecover
public import QWEEG.QFTCoset
public import QWEEG.PoissonMod
public import QWEEG.Discharge
public import QWEEG.Margin
public import QWEEG.AvgL
public import QWEEG.Mismatch
public import QWEEG.RecoverG
public import QWEEG.MismatchTight
public import QWEEG.RelBasisExplicit
public import QWEEG.RelBasisGeneral
public import QWEEG.NumericDischarge
public import QWEEG.GeometricReduction
public import QWEEG.ScaledRegime
public import QWEEG.PredBound
public import QWEEG.DminBound
public import QWEEG.LLLGamma
public import QWEEG.LLLReduced
public import QWEEG.LLLExists
public import QWEEG.LLLSolver
public import QWEEG.LLLCorollaries
public import QWEEG.LLLGeneral

/-!
# QWEEG — Ekerå–Gärtner / Regev lattice-assisted quantum DLP: Lean 4 verification track

Scaffold (M0) + M1 (**T5**, encoding soundness) + M2 (**T4**, resource & error-budget
inequalities) + M3 (**T1**, recovery correctness relative to the oracle)
+ M4 (**T2** success-probability lower bound + **T3** robust post-processing)
+ M5 (**dual-lattice API** + **discrete-Gaussian discharge** of `GoodSample`)
+ frontier (**real `rhoSum` ρ_s(L)** + smoothing parameter, shrinking the `GoodSample` assumption)
+ rounding (**`hdecode` discharged**: nearest-integer rounding + decoding uniqueness)
+ Poisson (**Gaussian Poisson summation on ℤⁿ**: `ρ_{2s}(ℤⁿ) ≤ 2ⁿ ρ_s(ℤⁿ)`, full-lattice summability)
+ Banaszczyk (**tail bound `ρ_s(ℤⁿ \ √n·s·B) ≤ 2⁻ⁿ ρ_s(ℤⁿ)` proved**; `SamplingModel.close` proved for the
  Gaussian-error model; general lattices reduce to the named `MassDoubling` inequality)
+ general lattices (**`ρ_s(L+c) ≤ ρ_s(L)`, `ρ_{2s}(L) ≤ 2ⁿρ_s(L)` and Banaszczyk proved for every `L = B·ℤⁿ`**)
+ shifted Poisson on ℤⁿ (**`ρ_s(ℤⁿ+c) = sⁿ Σ_w e^{2πi⟨w,c⟩} ρ_{1/s}(w)`**)
+ lattice sampling (**probability layer over `D_{L+c,s}` for every `L = B·ℤⁿ`**; ℤⁿ layer is a specialization)
+ real-valued decoding (**bounded-distance decoder, correctness under `2·√n·s < λ`, end-to-end recovery bound**)
+ the Regev/EG coset instance (**embedded relation lattice, spacing `‖B⁻¹‖⁻¹`, readout `round(B⁻¹(v−t))`**)
+ smoothing over the dual lattice (**`ρ_s(L+c) ≥ (1−ε)/(1+ε)·ρ_s(L)` from the Poisson identity `PoissonFor B`; proved for **every** invertible `B` (`poissonFor_general`)**).
See `README.md` for scope and non-claims, and `../qwe-eg-lean-scope/SCOPING.md`
for the full plan. This is a *verification* track for the classical half of the
pipeline; it is NOT a classical DLP solver and does NOT model quantum execution.
-/
