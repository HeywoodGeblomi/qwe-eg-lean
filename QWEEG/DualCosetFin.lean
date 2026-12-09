module

public import QWEEG.IntegralBasis

/-!
# QWEEG.DualCosetFin — integral `B`, the relation-lattice basis, finite coset uniformity

* `DualCosetModel.classProb_sum`: for a **complete set of coset representatives** `reps` of
  `ℤⁿ / range(Bᵀ)` (i.e. `L*/ℤⁿ` in dual coordinates), the class probabilities sum to `1`.
* `card_reps_eq_det`: such a family has exactly `|det B|` members.
* `classProb_uniform`: with `σ` `ε`-smoothing for `ℤⁿ`, **each class of `L*/ℤⁿ` carries
  probability in `[(1−ε)/(1+ε)·1/|det B|, (1+ε)/(1−ε)·1/|det B|]`**.
* `RelBasis a x g`: a structure whose `B` maps `ℤ^{m+2}` **onto `relationLattice a x g`**; it is
  integral (`RelBasis.isIntegral`), so `ℤⁿ ⊆ L*` (`RelBasis.hZ`) is derived. `regevDualModel`
  builds a `DualCosetModel` whose primal lattice is this relation lattice, and
  `regev_dual_closeMod` / `regev_dual_uniform` instantiate stage-1 (a)/(b) with `hZ` discharged.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real

variable {n : ℕ}

namespace DualCosetModel

variable (M : DualCosetModel n)

/-- A family `reps` is a **complete, irredundant set of coset representatives** of `L*/ℤⁿ`
(in dual coordinates: `ℤⁿ / range(Bᵀ)`) when every index is equivalent to exactly one `reps j`. -/
def IsReps {N : ℕ} (hB : IsIntegral M.B) (reps : Fin N → (Fin n → ℤ)) : Prop :=
  ∀ w : Fin n → ℤ, ∃! j, w - reps j ∈ LinearMap.range hB.dualIdx

/-- **Class probabilities sum to `1`** over a complete set of representatives. -/
theorem classProb_sum {N : ℕ} (hB : IsIntegral M.B) {reps : Fin N → (Fin n → ℤ)}
    (hreps : M.IsReps hB reps) :
    ∑ j, M.classProb (dualVec M.B (reps j)) = 1 := by
  have hd := (dualLat M.B).mass_pos M.σ_pos.ne' 0
  have hsum := (dualLat M.B).summable_mass M.σ_pos.ne' 0
  simp only [classProb, GLattice.cosetProb]
  rw [← Finset.sum_div, div_eq_one_iff_eq hd.ne']
  rw [← Summable.tsum_finsetSum (fun j _ => hsum.indicator _)]
  rw [GLattice.mass]
  congr 1; funext w
  obtain ⟨j0, hj0, hun⟩ := hreps w
  rw [Finset.sum_eq_single j0]
  · rw [Set.indicator_of_mem ((hB.classes_iff w (reps j0)).2 hj0)]
  · intro j _ hj
    rw [Set.indicator_of_notMem]
    intro hmem
    exact hj (hun j ((hB.classes_iff w (reps j)).1 hmem))
  · intro h; exact absurd (Finset.mem_univ j0) h

end DualCosetModel

/-- A complete set of representatives of `L*/ℤⁿ` has exactly `|det B|` members. -/
theorem card_reps_eq_det {N : ℕ} {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B)
    {reps : Fin N → (Fin n → ℤ)}
    (hreps : ∀ w : Fin n → ℤ, ∃! j, w - reps j ∈ LinearMap.range hB.dualIdx) :
    (N : ℝ) = absDet B := by
  have hequiv : Fin N ≃ ((Fin n → ℤ) ⧸ LinearMap.range hB.dualIdx) := by
    refine Equiv.ofBijective (fun j => Submodule.Quotient.mk (reps j)) ⟨?_, ?_⟩
    · intro j j' h
      rw [Submodule.Quotient.eq] at h
      obtain ⟨i, _, hun⟩ := hreps (reps j')
      have e1 : j = i := hun j (by
        have hn := (LinearMap.range hB.dualIdx).neg_mem h
        rw [neg_sub] at hn; exact hn)
      have e2 : j' = i := hun j' (by simp)
      rw [e1, e2]
    · intro q
      induction q using Submodule.Quotient.induction_on with
      | _ w =>
        obtain ⟨j, hj, _⟩ := hreps w
        exact ⟨j, by rw [Submodule.Quotient.eq]; simpa using (LinearMap.range hB.dualIdx).neg_mem hj⟩
  have : Nat.card (Fin N) = Nat.card ((Fin n → ℤ) ⧸ LinearMap.range hB.dualIdx) :=
    Nat.card_congr hequiv
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  rw [← hB.card_dual_quot, this]

namespace DualCosetModel

variable (M : DualCosetModel n)

/-- **(b) Finite coset uniformity.** With `ℤⁿ ⊆ L*` integral and `σ` `ε`-smoothing for `ℤⁿ`,
each of the `|det B|` classes of `L*/ℤⁿ` carries probability within
`[(1−ε)/(1+ε), (1+ε)/(1−ε)]` of `1/|det B|`. -/
theorem classProb_uniform {N : ℕ} (hB : IsIntegral M.B) {reps : Fin N → (Fin n → ℤ)}
    (hreps : M.IsReps hB reps) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) (i : Fin N) :
    (1 - ε) / (1 + ε) * (1 / absDet M.B) ≤ M.classProb (dualVec M.B (reps i)) ∧
      M.classProb (dualVec M.B (reps i)) ≤ (1 + ε) / (1 - ε) * (1 / absDet M.B) := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd (hreps 0).choose.elim0 (fun x => x)
    · exact h
  have hdet : (N : ℝ) = absDet M.B := card_reps_eq_det hB hreps
  have havg := M.classProb_avg hB.int_sub_dual hε hsm hN reps i
  rw [M.classProb_sum hB hreps] at havg
  rw [hdet] at havg
  exact havg

end DualCosetModel

/-! ## The relation-lattice basis: `B` tied to `relationLattice a x g` -/

variable {G : Type*} [CommGroup G] {m : ℕ}

/-- **Integral basis of the relation lattice.** `B` maps `ℤ^{m+2}` onto the (image under `intVec`
of the) DLP relation lattice `relationLattice a x g`. -/
structure RelBasis (a : Fin m → G) (x g : G) where
  /-- The basis map `L = B·ℤ^{m+2}`. -/
  B : Euc (m + 2) ≃L[ℝ] Euc (m + 2)
  /-- Columns are integer relation vectors: `B·ℤ^{m+2} ⊆ intVec '' relationLattice`. -/
  maps : ∀ z : Fin (m + 2) → ℤ, ∃ w ∈ relationLattice a x g, B (intVec z) = intVec w
  /-- Onto: every relation vector is hit. -/
  onto : ∀ w ∈ relationLattice a x g, ∃ z : Fin (m + 2) → ℤ, B (intVec z) = intVec w

namespace RelBasis

variable {a : Fin m → G} {x g : G} (R : RelBasis a x g)

/-- `R.B` is integral. -/
theorem isIntegral : IsIntegral R.B := fun z =>
  let ⟨w, _, hw⟩ := R.maps z; ⟨w, hw⟩

/-- `ℤ^{m+2} ⊆ L*`, derived (discharges `hZ`). -/
theorem hZ : ∀ z : Fin (m + 2) → ℤ, ∃ w, dualVec R.B w = intVec z :=
  R.isIntegral.int_sub_dual

/-- A dual-coset sampling model whose **primal lattice is the relation lattice** `L = B·ℤ^{m+2}`,
with grid `P` and width data supplied. -/
noncomputable def model (R : RelBasis a x g) (σ : ℝ) (hσ : 0 < σ) (P : Euc (m + 2) ≃L[ℝ] Euc (m + 2))
    (c : Euc (m + 2)) (s : ℝ) (hs : 0 < s) : DualCosetModel (m + 2) :=
  ⟨R.B, σ, hσ, P, c, s, hs⟩

/-- **(b) for the relation lattice**, `hZ` discharged: with `σ` `ε`-smoothing for `ℤ^{m+2}`, every
class of `L*/ℤ^{m+2}` has probability within `[(1−ε)/(1+ε), (1+ε)/(1−ε)]` of `1/|det B|`. -/
theorem model_uniform (R : RelBasis a x g) {σ : ℝ} (hσ : 0 < σ)
    (P : Euc (m + 2) ≃L[ℝ] Euc (m + 2)) (c : Euc (m + 2)) {s : ℝ} (hs : 0 < s)
    {N : ℕ} {reps : Fin N → (Fin (m + 2) → ℤ)}
    (hreps : (R.model σ hσ P c s hs).IsReps R.isIntegral reps) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε σ) (i : Fin N) :
    (1 - ε) / (1 + ε) * (1 / absDet R.B) ≤
        (R.model σ hσ P c s hs).classProb (dualVec R.B (reps i)) ∧
      (R.model σ hσ P c s hs).classProb (dualVec R.B (reps i)) ≤
        (1 + ε) / (1 - ε) * (1 / absDet R.B) :=
  (R.model σ hσ P c s hs).classProb_uniform R.isIntegral hreps hε hsm i

/-- **(a) for the relation lattice:** the dual-coset concentration bound, with the primal lattice
tied to `relationLattice a x g` and `hZ` available from `R`. -/
theorem model_closeMod (R : RelBasis a x g) {σ : ℝ} (hσ : 0 < σ)
    (P : Euc (m + 2) ≃L[ℝ] Euc (m + 2)) (c : Euc (m + 2)) {s : ℝ} (hs : 0 < s)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth P ε s) :
    1 - (1 / 2) ^ (m + 2) * ((1 + ε) / (1 - ε)) ≤
      (R.model σ hσ P c s hs).prob
        {p | CloseMod (dualSet R.B) (R.model σ hσ P c s hs).radius
          ((R.model σ hσ P c s hs).sample p)} :=
  (R.model σ hσ P c s hs).closeMod_prob_ge hε hsm

/-- **Rewired end to end (union-bound form):** `K` i.i.d. dual-coset samples whose primal lattice
is `relationLattice a x g` (`R : RelBasis`), a reduction oracle on `L*`, grid `ε`-smoothing:
`Pr[recover returns a discrete log of x] ≥ 1 − K·2^{-(m+2)}·(1+ε)/(1−ε)`. The `B`-to-relation
link is `R`; `hZ` is derived. -/
theorem regev_dual_multi_recover (R : RelBasis a x g) {σ : ℝ} (hσ : 0 < σ)
    (P : Euc (m + 2) ≃L[ℝ] Euc (m + 2)) (cc : Euc (m + 2)) {s : ℝ} (hs : 0 < s)
    {K : ℕ} (O : ReductionOracle m K a x g (dualSet R.B) (R.model σ hσ P cc s hs).radius)
    (hsol : ∃ k : ℤ, x = g ^ k) {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth P ε s) :
    1 - K * ((1 / 2) ^ (m + 2) * ((1 + ε) / (1 - ε))) ≤
      (R.model σ hσ P cc s hs).jointProb K (dlogEvent (R.model σ hσ P cc s hs) a x g O) :=
  regev_multi_recover_union (R.model σ hσ P cc s hs) a x g O hsol hε hsm

end RelBasis

end QWEEG
