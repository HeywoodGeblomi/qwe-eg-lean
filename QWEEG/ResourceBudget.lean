module

public import Mathlib

/-!
# QWEEG.ResourceBudget — M2 / T4: resource & error-budget inequalities

Pure `ℕ`/`ℝ` arithmetic plus a finite-probability union bound. No lattice or
analytic machinery, no `axiom`s, no `native_decide`. Every modelling assumption
(independence of runs, the per-run success model, the cost model) is an explicit
theorem hypothesis or `structure` parameter.

* **(i) Run count.** `sqrtCeil n = ⌈√n⌉₊` (`Nat.ceil` of the real square root; it is
  sandwiched between `Nat.sqrt n` and `Nat.sqrt n + 1`), `runCount n = sqrtCeil n + 4`,
  and the cardinality facts "enough runs ⇒ enough good runs".
* **(ii) Error budget.** `(1-η)^(1/m) ≤ p ↔ 1-η ≤ p^m` (forward direction is the
  inequality asked for; the converse shows the threshold is *necessary* too), the
  union-bound tail `P(more than t failures) ≤ C(m,t+1)·q^(t+1)`, its complement
  (robust relaxation), and the i.i.d. Bernoulli instance that *discharges* the
  independence hypothesis.
* **(iii) Gate/qubit bookkeeping.** *Stated* asymptotic bounds as explicit functions,
  with finite arithmetic facts for fixed constants. **These are stated bounds, not
  a physical-realization claim.**
-/

@[expose] public section

namespace QWEEG

open scoped BigOperators
open Finset

/-! ## (i) Run count -/

/-- `sqrtCeil n = ⌈√n⌉₊`: the `ℕ`-valued ceiling of the *real* square root
(Regev/Ekerå–Gärtner's `d = ⌈√n⌉`). -/
noncomputable def sqrtCeil (n : ℕ) : ℕ := ⌈Real.sqrt n⌉₊

/-- Number of circuit runs `d + 4` with `d = ⌈√n⌉`. -/
noncomputable def runCount (n : ℕ) : ℕ := sqrtCeil n + 4

theorem le_sqrtCeil (n : ℕ) : Real.sqrt n ≤ (sqrtCeil n : ℝ) := Nat.le_ceil _

theorem sqrtCeil_lt (n : ℕ) : (sqrtCeil n : ℝ) < Real.sqrt n + 1 :=
  Nat.ceil_lt_add_one (Real.sqrt_nonneg _)

theorem sqrtCeil_mono : Monotone sqrtCeil := fun _ _ h =>
  Nat.ceil_mono (Real.sqrt_le_sqrt (Nat.cast_le.mpr h))

theorem le_sqrtCeil_sq (n : ℕ) : n ≤ sqrtCeil n ^ 2 := by
  have h : (n : ℝ) ≤ (sqrtCeil n : ℝ) ^ 2 := by
    calc (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
      _ ≤ (sqrtCeil n : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_sqrtCeil n) 2
  exact_mod_cast h

/-- `⌈√n⌉₊` is sandwiched between `Nat.sqrt n` and `Nat.sqrt n + 1`. -/
theorem nat_sqrt_le_sqrtCeil (n : ℕ) : Nat.sqrt n ≤ sqrtCeil n := by
  have h : ((Nat.sqrt n : ℕ) : ℝ) ≤ (sqrtCeil n : ℝ) :=
    le_trans Real.nat_sqrt_le_real_sqrt (le_sqrtCeil n)
  exact_mod_cast h

theorem sqrtCeil_le_nat_sqrt_succ (n : ℕ) : sqrtCeil n ≤ Nat.sqrt n + 1 := by
  apply Nat.ceil_le.mpr
  exact_mod_cast Real.real_sqrt_le_nat_sqrt_succ

theorem runCount_mono : Monotone runCount := fun _ _ h => by
  unfold runCount; have := sqrtCeil_mono h; omega

/-- Cardinality fact: at most `t` bad runs among `m` leaves at least `m - t` good ones. -/
theorem good_card_ge {m : ℕ} (good : Fin m → Prop) [DecidablePred good] (t : ℕ)
    (hbad : (univ.filter fun i => ¬ good i).card ≤ t) :
    m - t ≤ (univ.filter good).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) good
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- **Run count suffices (robust form).** If `m ≥ d + 4 + t` and at most `t` runs are
bad, then at least `d + 4` runs are good (the downstream cardinality hypothesis). -/
theorem run_count_suffices (n m t : ℕ) (good : Fin m → Prop) [DecidablePred good]
    (hm : sqrtCeil n + 4 + t ≤ m)
    (hbad : (univ.filter fun i => ¬ good i).card ≤ t) :
    sqrtCeil n + 4 ≤ (univ.filter good).card := by
  have := good_card_ge good t hbad
  omega

/-- **Run count suffices (`m ≥ d + 4`, at most 4 failures).** At least `d` runs are good. -/
theorem run_count_suffices_four (n m : ℕ) (good : Fin m → Prop) [DecidablePred good]
    (hm : runCount n ≤ m)
    (hbad : (univ.filter fun i => ¬ good i).card ≤ 4) :
    sqrtCeil n ≤ (univ.filter good).card := by
  have := good_card_ge good 4 hbad
  unfold runCount at hm
  omega

/-! ## (ii) Error budget -/

/-- **Error budget (forward).** If the per-run success probability `p` satisfies
`p ≥ (1-η)^(1/m)` then `p^m ≥ 1-η`: all `m` runs succeeding clears the bound. -/
theorem pow_ge_of_rpow_le {p η : ℝ} {m : ℕ} (hm : 1 ≤ m) (hη1 : η ≤ 1)
    (h : (1 - η) ^ (1 / (m : ℝ)) ≤ p) : 1 - η ≤ p ^ m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h0 : 0 ≤ 1 - η := by linarith
  calc 1 - η = ((1 - η) ^ (1 / (m : ℝ))) ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div, inv_mul_cancel₀ hm0, Real.rpow_one]
    _ ≤ p ^ m := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h m

/-- **Error budget (converse).** If `p^m ≥ 1-η` (with `0 ≤ p`, `η ≤ 1`) then
`p ≥ (1-η)^(1/m)`: the threshold is also necessary. -/
theorem rpow_le_of_pow_ge {p η : ℝ} {m : ℕ} (hm : 1 ≤ m) (hη1 : η ≤ 1) (hp : 0 ≤ p)
    (h : 1 - η ≤ p ^ m) : (1 - η) ^ (1 / (m : ℝ)) ≤ p := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h0 : 0 ≤ 1 - η := by linarith
  calc (1 - η) ^ (1 / (m : ℝ)) ≤ (p ^ m) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow h0 h (by positivity)
    _ = p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp, mul_one_div_cancel hm0, Real.rpow_one]

/-- **Error budget (iff).** For `0 ≤ p`, `η ≤ 1`, `m ≥ 1`:
`(1-η)^(1/m) ≤ p ↔ 1-η ≤ p^m`. -/
theorem error_budget_iff {p η : ℝ} {m : ℕ} (hm : 1 ≤ m) (hη1 : η ≤ 1) (hp : 0 ≤ p) :
    (1 - η) ^ (1 / (m : ℝ)) ≤ p ↔ 1 - η ≤ p ^ m :=
  ⟨pow_ge_of_rpow_le hm hη1, rpow_le_of_pow_ge hm hη1 hp⟩

/-- Error budget at the paper's run count `m = runCount n = ⌈√n⌉ + 4`. -/
theorem error_budget_runCount {p η : ℝ} (n : ℕ) (hη1 : η ≤ 1)
    (h : (1 - η) ^ (1 / (runCount n : ℝ)) ≤ p) : 1 - η ≤ p ^ runCount n :=
  pow_ge_of_rpow_le (by unfold runCount; omega) hη1 h

/-! ### Finite probability spaces and the union bound -/

/-- A finite probability space: nonnegative weights summing to `1`. -/
structure FiniteProb (Ω : Type*) [Fintype Ω] where
  μ : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ μ ω
  sum_one : ∑ ω, μ ω = 1

namespace FiniteProb

variable {Ω : Type*} [Fintype Ω] (P : FiniteProb Ω)

open Classical in
/-- Probability of an event `A`. -/
noncomputable def prob (A : Ω → Prop) : ℝ := ∑ ω, if A ω then P.μ ω else 0

theorem prob_nonneg (A : Ω → Prop) : 0 ≤ P.prob A := by
  unfold prob
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [P.nonneg ω]

theorem prob_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : P.prob A ≤ P.prob B := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hA : A ω
  · simp [hA, h ω hA]
  · simp only [hA, ↓reduceIte]; split_ifs <;> simp [P.nonneg ω]

theorem prob_add_not (A : Ω → Prop) : P.prob A + P.prob (fun ω => ¬ A ω) = 1 := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib, ← P.sum_one]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω <;> simp [hA]

/-- **Union bound.** `P(⋃_{i∈S} A_i) ≤ ∑_{i∈S} P(A_i)`. -/
theorem prob_union_le {ι : Type*} (S : Finset ι) (A : ι → Ω → Prop) :
    P.prob (fun ω => ∃ i ∈ S, A i ω) ≤ ∑ i ∈ S, P.prob (A i) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ i ∈ S, A i ω
  · have hex := h
    obtain ⟨i0, hi0, hA0⟩ := hex
    simp only [h, ↓reduceIte]
    calc P.μ ω = (fun i => if A i ω then P.μ ω else 0) i0 := by simp [hA0]
      _ ≤ ∑ i ∈ S, if A i ω then P.μ ω else 0 :=
        Finset.single_le_sum (f := fun i => if A i ω then P.μ ω else 0)
          (fun i _ => by split_ifs <;> simp [P.nonneg ω]) hi0
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [P.nonneg ω]

open Classical in
/-- Number of failed runs at outcome `ω`. -/
noncomputable def numFail {m : ℕ} (fail : Fin m → Ω → Prop) (ω : Ω) : ℕ :=
  (univ.filter fun i => fail i ω).card

/-- **Union-bound tail.** If every `(t+1)`-subset of runs fails jointly with
probability `≤ q^(t+1)` (an explicit hypothesis, implied by independence — see
`bernoulliProd_prob_all`), then `P(more than t failures) ≤ C(m,t+1)·q^(t+1)`. -/
theorem tail_le_choose_mul {m : ℕ} (fail : Fin m → Ω → Prop) (t : ℕ) (q : ℝ)
    (hjoint : ∀ T : Finset (Fin m), T.card = t + 1 →
      P.prob (fun ω => ∀ i ∈ T, fail i ω) ≤ q ^ (t + 1)) :
    P.prob (fun ω => t < numFail fail ω) ≤ (m.choose (t + 1) : ℝ) * q ^ (t + 1) := by
  classical
  have hsub : ∀ ω, t < numFail fail ω →
      ∃ T ∈ powersetCard (t + 1) (univ : Finset (Fin m)), ∀ i ∈ T, fail i ω := by
    intro ω hω
    unfold numFail at hω
    obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hω)
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, fun i hi => ?_⟩
    exact (Finset.mem_filter.mp (hT hi)).2
  calc P.prob (fun ω => t < numFail fail ω)
      ≤ P.prob (fun ω => ∃ T ∈ powersetCard (t + 1) (univ : Finset (Fin m)), ∀ i ∈ T, fail i ω) :=
        P.prob_mono hsub
    _ ≤ ∑ T ∈ powersetCard (t + 1) (univ : Finset (Fin m)), P.prob (fun ω => ∀ i ∈ T, fail i ω) :=
        P.prob_union_le _ _
    _ ≤ ∑ _T ∈ powersetCard (t + 1) (univ : Finset (Fin m)), q ^ (t + 1) :=
        Finset.sum_le_sum fun T hT => hjoint T (Finset.mem_powersetCard.mp hT).2
    _ = (m.choose (t + 1) : ℝ) * q ^ (t + 1) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- **Robust relaxation.** Under the same hypothesis,
`P(at most t failures) ≥ 1 − C(m,t+1)·q^(t+1)`. -/
theorem robust_success_ge {m : ℕ} (fail : Fin m → Ω → Prop) (t : ℕ) (q : ℝ)
    (hjoint : ∀ T : Finset (Fin m), T.card = t + 1 →
      P.prob (fun ω => ∀ i ∈ T, fail i ω) ≤ q ^ (t + 1)) :
    1 - (m.choose (t + 1) : ℝ) * q ^ (t + 1) ≤ P.prob (fun ω => numFail fail ω ≤ t) := by
  have h1 := P.tail_le_choose_mul fail t q hjoint
  have h2 := P.prob_add_not (fun ω => t < numFail fail ω)
  have h3 : P.prob (fun ω => ¬ t < numFail fail ω) = P.prob (fun ω => numFail fail ω ≤ t) := by
    congr 1; funext ω; simp
  linarith

open Classical in
/-- **Robust relaxation tied to the run count.** With `m ≥ d + 4 + t`, at least `d + 4`
runs are good with probability `≥ 1 − C(m,t+1)·q^(t+1)`. -/
theorem robust_good_count_ge (n m t : ℕ) (fail : Fin m → Ω → Prop) (q : ℝ)
    (hm : sqrtCeil n + 4 + t ≤ m)
    (hjoint : ∀ T : Finset (Fin m), T.card = t + 1 →
      P.prob (fun ω => ∀ i ∈ T, fail i ω) ≤ q ^ (t + 1)) :
    1 - (m.choose (t + 1) : ℝ) * q ^ (t + 1) ≤
      P.prob (fun ω => sqrtCeil n + 4 ≤ (univ.filter fun i => ¬ fail i ω).card) := by
  refine le_trans (P.robust_success_ge fail t q hjoint) (P.prob_mono fun ω hω => ?_)
  refine run_count_suffices n m t (fun i => ¬ fail i ω) hm ?_
  simpa [FiniteProb.numFail] using hω

end FiniteProb

/-! ### The i.i.d. Bernoulli instance (discharges independence) -/

/-- `m` independent runs, each succeeding (`ω i = true`) with probability `p`. -/
noncomputable def bernoulliProd (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteProb (Fin m → Bool) where
  μ ω := ∏ i, (if ω i then p else 1 - p)
  nonneg ω := Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  sum_one := by
    have h := Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset Bool))
      (fun _ b => if b then p else 1 - p)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    simp

/-- **Independence, proved.** For i.i.d. runs, every set `S` of runs jointly takes the
value `b` with probability `(if b then p else 1-p)^|S|`. -/
theorem bernoulliProd_prob_all (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin m)) (b : Bool) :
    (bernoulliProd m p hp0 hp1).prob (fun ω => ∀ i ∈ S, ω i = b) =
      (if b then p else 1 - p) ^ S.card := by
  classical
  set w : Bool → ℝ := fun c => if c then p else 1 - p with hw
  set g : Fin m → Bool → ℝ := fun i c => if i ∈ S ∧ c ≠ b then 0 else w c with hg
  have hterm : ∀ ω : Fin m → Bool,
      (if ∀ i ∈ S, ω i = b then ∏ i, w (ω i) else 0) = ∏ i, g i (ω i) := by
    intro ω
    by_cases h : ∀ i ∈ S, ω i = b
    · simp only [eq_true h, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : ¬ (i ∈ S ∧ ω i ≠ b) := fun ⟨hi, hne⟩ => hne (h i hi)
      simp [hg, this]
    · simp only [eq_false h, ↓reduceIte]
      obtain ⟨i0, hi0, hne⟩ : ∃ i ∈ S, ω i ≠ b := by
        by_contra hc
        exact h fun i hi => by
          by_contra hne
          exact hc ⟨i, hi, hne⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      simp [hg, hi0, hne]
  have hsum : ∑ ω : Fin m → Bool, ∏ i, g i (ω i) = ∏ i, ∑ c : Bool, g i c := by
    have h := Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset Bool)) g
    rw [Fintype.piFinset_univ] at h
    exact h.symm
  have hfac : ∀ i, ∑ c : Bool, g i c = if i ∈ S then w b else 1 := by
    intro i
    by_cases hi : i ∈ S
    · cases b <;> simp [hg, hw, hi]
    · simp [hg, hi, hw]
  unfold FiniteProb.prob bernoulliProd
  simp only
  calc (∑ ω : Fin m → Bool, if ∀ i ∈ S, ω i = b then ∏ i, (if ω i then p else 1 - p) else 0)
      = ∑ ω : Fin m → Bool, ∏ i, g i (ω i) := Finset.sum_congr rfl fun ω _ => hterm ω
    _ = ∏ i, ∑ c : Bool, g i c := hsum
    _ = ∏ i : Fin m, (if i ∈ S then w b else 1) := Finset.prod_congr rfl fun i _ => hfac i
    _ = (if b then p else 1 - p) ^ S.card := by
        rw [Finset.prod_ite_mem univ S (fun _ => w b)]
        simp [hw]

/-- All `m` i.i.d. runs succeed with probability exactly `p^m`. -/
theorem bernoulliProd_prob_all_succeed (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliProd m p hp0 hp1).prob (fun ω => ∀ i, ω i = true) = p ^ m := by
  have h := bernoulliProd_prob_all m p hp0 hp1 univ true
  simpa using h

/-- **Error budget, end to end (i.i.d.).** If `p ≥ (1-η)^(1/m)` then the probability
that all `m` independent runs succeed is `≥ 1-η`. -/
theorem iid_error_budget {m : ℕ} (hm : 1 ≤ m) {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hη1 : η ≤ 1) (h : (1 - η) ^ (1 / (m : ℝ)) ≤ p) :
    1 - η ≤ (bernoulliProd m p hp0 hp1).prob (fun ω => ∀ i, ω i = true) := by
  rw [bernoulliProd_prob_all_succeed]
  exact pow_ge_of_rpow_le hm hη1 h

/-- **Robust relaxation, end to end (i.i.d.).** With per-run failure probability
`1 - p`, `P(at most t of m runs fail) ≥ 1 − C(m,t+1)(1-p)^(t+1)`; the independence
hypothesis of `robust_success_ge` is *proved*, not assumed. -/
theorem iid_robust_success_ge (m t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (m.choose (t + 1) : ℝ) * (1 - p) ^ (t + 1) ≤
      (bernoulliProd m p hp0 hp1).prob
        (fun ω => FiniteProb.numFail (fun i (ω : Fin m → Bool) => ω i = false) ω ≤ t) := by
  refine (bernoulliProd m p hp0 hp1).robust_success_ge
    (fun i (ω : Fin m → Bool) => ω i = false) t (1 - p) fun T hT => ?_
  have h := bernoulliProd_prob_all m p hp0 hp1 T false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [h, hT]

/-! ## (iii) Gate/qubit bookkeeping — STATED bounds, not physical claims -/

/-- `n^{3/2}` as `n · √n` (equal to `n ^ (3/2 : ℝ)` for `n > 0`; see `n32_eq_rpow`). -/
noncomputable def n32 (n : ℕ) : ℝ := n * Real.sqrt n

theorem n32_eq_rpow {n : ℕ} (hn : 0 < n) : n32 n = (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  rfl

/-- STATED bound: Regev's gate count is `O(n^{3/2} log n)`. -/
noncomputable def gateBound (n : ℕ) : ℝ := n32 n * Real.log n

/-- STATED bound: Regev's qubit count is `O(n^{3/2})`. -/
noncomputable def regevQubitBound (n : ℕ) : ℝ := n32 n

/-- STATED bound: Ragavan–Vaikuntanathan's qubit count is `O(n log n)`. -/
noncomputable def rvQubitBound (n : ℕ) : ℝ := n * Real.log n

/-- STATED bound: total gates over all runs, comparable to Shor's `Õ(n²)`. -/
noncomputable def totalGateBound (n : ℕ) : ℝ := (n : ℝ) ^ 2 * Real.log n

theorem n32_mono : Monotone n32 := fun a b h => by
  unfold n32
  have h' : (a : ℝ) ≤ b := Nat.cast_le.mpr h
  exact mul_le_mul h' (Real.sqrt_le_sqrt h') (Real.sqrt_nonneg _) (Nat.cast_nonneg b)

theorem n32_nonneg (n : ℕ) : 0 ≤ n32 n := mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)

theorem log_nonneg_nat {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Real.log n :=
  Real.log_nonneg (by exact_mod_cast hn)

theorem gateBound_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : gateBound a ≤ gateBound b := by
  unfold gateBound
  have hlog : Real.log a ≤ Real.log b :=
    Real.log_le_log (by exact_mod_cast ha) (Nat.cast_le.mpr hab)
  exact mul_le_mul (n32_mono hab) hlog (log_nonneg_nat ha) (n32_nonneg b)

theorem regevQubitBound_mono : Monotone regevQubitBound := n32_mono

theorem rvQubitBound_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    rvQubitBound a ≤ rvQubitBound b := by
  unfold rvQubitBound
  have hlog : Real.log a ≤ Real.log b :=
    Real.log_le_log (by exact_mod_cast ha) (Nat.cast_le.mpr hab)
  exact mul_le_mul (Nat.cast_le.mpr hab) hlog (log_nonneg_nat ha) (Nat.cast_nonneg b)

/-- With the fixed constant `2`, the RV qubit bound is within `2×` Regev's, for all `n ≥ 1`
(from `log n ≤ 2(√n - 1)`). This only relates the two *stated* functions. -/
theorem rvQubitBound_le_two_regev {n : ℕ} (hn : 1 ≤ n) :
    rvQubitBound n ≤ 2 * regevQubitBound n := by
  unfold rvQubitBound regevQubitBound n32
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log n ≤ 2 * Real.sqrt n := by
    have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 := Real.log_le_sub_one_of_pos hs
    have h2 : Real.log n = 2 * Real.log (Real.sqrt n) := by
      conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [sq, Real.log_mul hs.ne' hs.ne']; ring
    linarith
  calc (n : ℝ) * Real.log n ≤ n * (2 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
    _ = 2 * (n * Real.sqrt n) := by ring

/-- For `n ≥ 25`, the run count is at most `2√n`. -/
theorem runCount_le_two_sqrt {n : ℕ} (hn : 25 ≤ n) : (runCount n : ℝ) ≤ 2 * Real.sqrt n := by
  have h5 : (5 : ℝ) ≤ Real.sqrt n := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have := sqrtCeil_lt n
  unfold runCount
  push_cast
  linarith

/-- "`cost ≤ C · bound` for all `n ≥ n₀`": the finite form of a stated `O(·)` bound. -/
def BoundedBy (cost bound : ℕ → ℝ) (C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n, n₀ ≤ n → cost n ≤ C * bound n

/-- **Total gates over all runs** is `≤ 2 · n² log n` for `n ≥ 25`
when each run costs exactly the stated `gateBound`. -/
theorem total_gates_le {n : ℕ} (hn : 25 ≤ n) :
    (runCount n : ℝ) * gateBound n ≤ 2 * totalGateBound n := by
  have hn1 : 1 ≤ n := by omega
  have hrun := runCount_le_two_sqrt hn
  have hg : 0 ≤ gateBound n := mul_nonneg (n32_nonneg n) (log_nonneg_nat hn1)
  calc (runCount n : ℝ) * gateBound n ≤ (2 * Real.sqrt n) * gateBound n :=
        mul_le_mul_of_nonneg_right hrun hg
    _ = 2 * ((n : ℝ) ^ 2 * Real.log n) := by
        unfold gateBound n32
        have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
        calc 2 * Real.sqrt n * (↑n * Real.sqrt n * Real.log ↑n)
            = 2 * (Real.sqrt n * Real.sqrt n) * n * Real.log n := by ring
          _ = 2 * ((n : ℝ) ^ 2 * Real.log n) := by rw [hs]; ring

/-- A cost model whose *stated* asymptotic bounds are carried as hypotheses (fields),
never as `axiom`s. The constants and thresholds are explicit. -/
structure CircuitCostModel where
  gates : ℕ → ℝ
  qubits : ℕ → ℝ
  Cg : ℝ
  Cq : ℝ
  n₀ : ℕ
  Cg_nonneg : 0 ≤ Cg
  gates_bound : BoundedBy gates gateBound Cg n₀
  qubits_bound : BoundedBy qubits regevQubitBound Cq n₀

/-- Under a cost model with stated bounds, all `runCount n` runs together cost at most
`2·Cg·n²·log n` gates, for `n ≥ max 25 n₀`. A finite consequence of the *stated*
bounds; not a claim that any circuit achieves them. -/
theorem CircuitCostModel.total_gates_le (M : CircuitCostModel) {n : ℕ}
    (hn : 25 ≤ n) (hn₀ : M.n₀ ≤ n) :
    (runCount n : ℝ) * M.gates n ≤ 2 * M.Cg * totalGateBound n := by
  have hn1 : 1 ≤ n := by omega
  have hrun : (0 : ℝ) ≤ runCount n := Nat.cast_nonneg _
  have h1 : (runCount n : ℝ) * M.gates n ≤ runCount n * (M.Cg * gateBound n) :=
    mul_le_mul_of_nonneg_left (M.gates_bound n hn₀) hrun
  have h2 := QWEEG.total_gates_le hn
  calc (runCount n : ℝ) * M.gates n ≤ runCount n * (M.Cg * gateBound n) := h1
    _ = M.Cg * ((runCount n : ℝ) * gateBound n) := by ring
    _ ≤ M.Cg * (2 * totalGateBound n) := mul_le_mul_of_nonneg_left h2 M.Cg_nonneg
    _ = 2 * M.Cg * totalGateBound n := by ring

end QWEEG
