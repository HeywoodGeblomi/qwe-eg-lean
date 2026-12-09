module

public import QWEEG.Discharge

/-!
# QWEEG.Margin — the radius-margin reduction contract (Option A)

A **margin oracle** must succeed on every `K`-tuple of real inputs `v k` whose latent dual points
`B^{-T} w_k` have coset classes in the success set `S` and which lie within the **margin radius**
`r + √n/(2D)` (`r = √n·s` the Banaszczyk radius) of `B^{-T} w_k + ℤⁿ`. On the recovery path
(`n = m + 2`) the margin radius is `√(m+2)·(s + 1/(2D))` (`marginRadius_eq`).

The extra `√n/(2D)` absorbs the quantization error of reading an off-grid dual point
`B^{-T}w ∉ (1/D)ℤⁿ` on a `D`-ary register (rounding error `≤ 1/2` per coordinate), so that the
`hD`-free transfer needs no `D·L* ⊆ ℤⁿ` and no separate `ℤⁿ`-invariance hypothesis: the `ℤⁿ`
slack `∃ z, ‖v k − (B^{-T}w_k + z)‖ ≤ …` is part of the contract. `DualCosetModel`,
`ProbReductionOracle` and `InvProbReductionOracle` are unchanged.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real

/-- The **margin radius** `r + √n/(2D)`, `r = √n·s` (Banaszczyk radius of the model). -/
noncomputable def DualCosetModel.marginRadius {n : ℕ} (M : DualCosetModel n) (D : ℕ) : ℝ :=
  M.radius + √(n : ℝ) / (2 * D)

theorem DualCosetModel.marginRadius_eq {n : ℕ} (M : DualCosetModel n) (D : ℕ) :
    M.marginRadius D = √(n : ℝ) * (M.s + 1 / (2 * D)) := by
  rw [DualCosetModel.marginRadius, DualCosetModel.radius]; ring

theorem DualCosetModel.radius_le_marginRadius {n : ℕ} (M : DualCosetModel n) (D : ℕ) :
    M.radius ≤ M.marginRadius D := by
  rw [DualCosetModel.marginRadius]
  have : 0 ≤ √(n : ℝ) / (2 * D) := by positivity
  linarith

variable {G : Type*} [CommGroup G] {m : ℕ}

/-- **Margin reduction oracle (Option A).** Same success set / density data as
`ProbReductionOracle`, but the contract is noise-tolerant at the margin radius `r + √n/(2D)`:
for every latent class tuple `w` with classes in `S` and every real input `v` with each `v k`
within `marginRadius D` of `B^{-T} w_k + ℤⁿ`, `reduce v` returns a valid relation vector. -/
structure MarginProbReductionOracle (M : DualCosetModel (m + 2)) (hB : IsIntegral M.B) {N : ℕ}
    (reps : Fin N → (Fin (m + 2) → ℤ)) (hreps : M.IsReps hB reps) (a : Fin m → G) (x g : G)
    (K D : ℕ) where
  /-- The success set of coset-class tuples. -/
  S : Finset (Fin K → Fin N)
  /-- Its density lower bound. -/
  p_red : ℝ
  /-- `p_red ≥ 0`. -/
  p_red_nonneg : 0 ≤ p_red
  /-- **Density `≥ p_red`:** `|S| ≥ p_red · |det B|^K`. -/
  density : p_red * absDet M.B ^ K ≤ (S.card : ℝ)
  /-- The classical post-processing on `K` real inputs. -/
  reduce : (Fin K → Euc (m + 2)) → Option (Fin (m + 2) → ℤ)
  /-- **Margin contract:** success within radius `r + √(m+2)/(2D)` of `L*`-points mod `ℤ^{m+2}`
  whose classes lie in `S`. -/
  spec : (∃ k : ℤ, x = g ^ k) →
    ∀ (w : Fin K → (Fin (m + 2) → ℤ)) (v : Fin K → Euc (m + 2)),
      (fun k => M.classIdx hreps (w k)) ∈ S →
      (∀ k, ∃ z : Fin (m + 2) → ℤ, ‖v k - (dualVec M.B (w k) + intVec z)‖ ≤ M.marginRadius D) →
      ∃ k₀ : ℤ, reduce v = some (wVec m k₀) ∧ wVec m k₀ ∈ relationLattice a x g

namespace MarginProbReductionOracle

variable {M : DualCosetModel (m + 2)} {hB : IsIntegral M.B} {N : ℕ}
  {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps} {a : Fin m → G} {x g : G}
  {K D : ℕ} (O : MarginProbReductionOracle M hB reps hreps a x g K D)

/-- Recovery: run the reduction, then read `k₀` off the structured vector. -/
def recover (u : Fin K → Euc (m + 2)) : Option ℤ := (O.reduce u).bind (recoverVec m)

/-- The contract yields a valid discrete log. -/
theorem recover_of_spec (hsol : ∃ k : ℤ, x = g ^ k) (w : Fin K → (Fin (m + 2) → ℤ))
    (v : Fin K → Euc (m + 2)) (hcl : (fun k => M.classIdx hreps (w k)) ∈ O.S)
    (hv : ∀ k, ∃ z : Fin (m + 2) → ℤ, ‖v k - (dualVec M.B (w k) + intVec z)‖ ≤ M.marginRadius D) :
    ∃ k₀ : ℤ, O.recover v = some k₀ ∧ x = g ^ k₀ := by
  obtain ⟨k₀, hred, hmem⟩ := O.spec hsol w v hcl hv
  exact ⟨k₀, by rw [recover, hred, Option.bind_some, recoverVec_wVec],
    (T5_encoding_soundness a x g k₀).mp hmem⟩

/-- **The margin contract covers the exact model samples:** a typical perturbation keeps
`M.sample (w, z)` within `r ≤ r + √n/(2D)` of `B^{-T}w`, so the reduction succeeds on the
model's own samples (any `D`). -/
theorem recover_sample (hsol : ∃ k : ℤ, x = g ^ k)
    (ω : Fin K → (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ))
    (hcl : (fun k => M.classIdx hreps (ω k).1) ∈ O.S)
    (htyp : ∀ k, (ω k).2 ∈ (M.grid.farIdx M.s M.c)ᶜ) :
    ∃ k₀ : ℤ, O.recover (fun k => M.sample (ω k)) = some k₀ ∧ x = g ^ k₀ := by
  refine O.recover_of_spec hsol (fun k => (ω k).1) _ hcl (fun k => ⟨0, ?_⟩)
  rw [intVec_zero, add_zero, DualCosetModel.sample, add_sub_cancel_left]
  exact (M.grid.norm_err_le_of_not_far M.s_pos (htyp k)).trans (M.radius_le_marginRadius D)

end MarginProbReductionOracle

section QFTEventM

open QFT

variable {D : ℕ} [NeZero D] {M : DualCosetModel (m + 2)} {hB : IsIntegral M.B} {N : ℕ}
  {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps} {a : Fin m → G} {x g : G}
  {K : ℕ}

/-- **The QFT recovery event for a margin oracle** on `K` register outcomes: post-processing the
centered lifts `ũₖ/D` recovers a valid discrete log. -/
noncomputable def qftEventM (O : MarginProbReductionOracle M hB reps hreps a x g K D) :
    Finset (Fin K → Fin (m + 2) → ZMod D) := by
  classical
  exact Finset.univ.filter
    (fun u => ∃ k₀ : ℤ, O.recover (fun k => liftReg (u k)) = some k₀ ∧ x = g ^ k₀)

theorem mem_qftEventM (O : MarginProbReductionOracle M hB reps hreps a x g K D)
    (u : Fin K → Fin (m + 2) → ZMod D) :
    u ∈ qftEventM O ↔ ∃ k₀ : ℤ, O.recover (fun k => liftReg (u k)) = some k₀ ∧ x = g ^ k₀ := by
  classical
  unfold qftEventM
  simp

end QFTEventM

end QWEEG
