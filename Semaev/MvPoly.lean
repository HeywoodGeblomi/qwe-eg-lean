import Semaev.Algebra

/-!
# Multivariate Polynomials `MvPoly R`

Zero-dependency multivariate polynomials over any `Lean.Grind.CommRing R` with
`Nat`-indexed variables `X 0, X 1, ...`.

Provides:
- `Lean.Grind.CommRing (MvPoly R)` (enabling `grind` on polynomials!)
- `IsDomain (MvPoly R)` whenever `IsDomain R`
- Univariate coefficient extraction `coeffIn v k p`, degree bounds `degInLe v d p`,
  exact degree predicate `hasDegIn v d p`, and `degIn v p`
- Injective variable renaming `rename` and single-variable substitution `evalAt`
-/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace Semaev

/-- A monomial in variables `X 0, X 1, ...`: a finitely supported exponent vector `Nat → Nat`. -/
structure Monom where
  exp : Nat → Nat
  finSupp : ∃ N, ∀ i, N ≤ i → exp i = 0

namespace Monom

theorem ext {m1 m2 : Monom} (h : ∀ i, m1.exp i = m2.exp i) : m1 = m2 := by
  cases m1; cases m2; simp only [mk.injEq]; exact funext h

def zero : Monom where
  exp := fun _ => 0
  finSupp := ⟨0, fun _ _ => rfl⟩

def single (v k : Nat) : Monom where
  exp := fun i => if i = v then k else 0
  finSupp := ⟨v + 1, fun i hi => by
    have : i ≠ v := by omega
    simp [this]⟩

def add (m1 m2 : Monom) : Monom where
  exp := fun i => m1.exp i + m2.exp i
  finSupp := by
    rcases m1.finSupp with ⟨N1, h1⟩
    rcases m2.finSupp with ⟨N2, h2⟩
    refine ⟨max N1 N2, fun i hi => ?_⟩
    rw [h1 i (by omega), h2 i (by omega)]

def sub (m1 m2 : Monom) : Monom where
  exp := fun i => m1.exp i - m2.exp i
  finSupp := by
    rcases m1.finSupp with ⟨N1, h1⟩
    refine ⟨N1, fun i hi => ?_⟩
    rw [h1 i hi]; exact Nat.zero_sub _

def le (m1 m2 : Monom) : Prop := ∀ i, m1.exp i ≤ m2.exp i

def set (v k : Nat) (m : Monom) : Monom where
  exp := fun i => if i = v then k else m.exp i
  finSupp := by
    rcases m.finSupp with ⟨N, hN⟩
    refine ⟨max N (v + 1), fun i hi => ?_⟩
    have hv : i ≠ v := by omega
    simp [hv, hN i (by omega)]

def erase (v : Nat) (m : Monom) : Monom := set v 0 m

instance : Zero Monom := ⟨zero⟩
instance : Add Monom := ⟨add⟩
instance : Sub Monom := ⟨sub⟩
instance : LE Monom := ⟨le⟩

theorem zero_exp (i : Nat) : (0 : Monom).exp i = 0 := rfl
theorem single_exp (v k i : Nat) : (single v k).exp i = if i = v then k else 0 := rfl
theorem add_exp (m1 m2 : Monom) (i : Nat) : (m1 + m2).exp i = m1.exp i + m2.exp i := rfl
theorem sub_exp (m1 m2 : Monom) (i : Nat) : (m1 - m2).exp i = m1.exp i - m2.exp i := rfl
theorem set_exp (v k : Nat) (m : Monom) (i : Nat) :
    (m.set v k).exp i = if i = v then k else m.exp i := rfl
theorem erase_exp (v : Nat) (m : Monom) (i : Nat) :
    (m.erase v).exp i = if i = v then 0 else m.exp i := rfl

theorem add_comm (m1 m2 : Monom) : m1 + m2 = m2 + m1 :=
  ext (fun _ => Nat.add_comm _ _)

theorem add_assoc (m1 m2 m3 : Monom) : m1 + m2 + m3 = m1 + (m2 + m3) :=
  ext (fun _ => Nat.add_assoc _ _ _)

theorem add_zero (m : Monom) : m + 0 = m :=
  ext (fun _ => Nat.add_zero _)

theorem zero_add (m : Monom) : 0 + m = m :=
  ext (fun _ => Nat.zero_add _)

theorem le_refl (m : Monom) : m ≤ m := fun _ => Nat.le_refl _

theorem le_add_left (m1 m2 : Monom) : m1 ≤ m1 + m2 := fun _ => Nat.le_add_right _ _

theorem le_add_right (m1 m2 : Monom) : m2 ≤ m1 + m2 := fun _ => Nat.le_add_left _ _

theorem add_sub_cancel_left (m1 m2 : Monom) : m1 + m2 - m1 = m2 :=
  ext (fun i => by simp [add_exp, sub_exp])

theorem add_sub_cancel_right (m1 m2 : Monom) : m1 + m2 - m2 = m1 :=
  ext (fun i => by simp [add_exp, sub_exp])

theorem sub_add_cancel {m1 m2 : Monom} (h : m2 ≤ m1) : (m1 - m2) + m2 = m1 :=
  ext (fun i => Nat.sub_add_cancel (h i))

theorem add_sub_cancel_of_le {m1 m2 : Monom} (h : m2 ≤ m1) : m2 + (m1 - m2) = m1 := by
  rw [add_comm, sub_add_cancel h]

theorem set_self (v : Nat) (m : Monom) : m.set v (m.exp v) = m :=
  ext (fun i => by
    simp only [set_exp]
    by_cases h : i = v
    · subst h; simp
    · simp [h])

theorem set_set (v k1 k2 : Nat) (m : Monom) : (m.set v k1).set v k2 = m.set v k2 :=
  ext (fun i => by
    simp only [set_exp]
    by_cases h : i = v <;> simp [h])

theorem set_comm {v w : Nat} (hvw : v ≠ w) (kv kw : Nat) (m : Monom) :
    (m.set v kv).set w kw = (m.set w kw).set v kv :=
  ext (fun i => by
    simp only [set_exp]
    by_cases hiw : i = w
    · subst hiw; simp [Ne.symm hvw]
    · by_cases hiv : i = v
      · subst hiv; simp [hiw]
      · simp [hiw, hiv])

theorem erase_set (v k : Nat) (m : Monom) : (m.set v k).erase v = m.erase v :=
  set_set v k 0 m

theorem set_erase (v k : Nat) (m : Monom) : (m.erase v).set v k = m.set v k :=
  set_set v 0 k m

/-- Strict colexicographic order on monomials: compare at the largest differing variable. -/
def lt (m1 m2 : Monom) : Prop :=
  ∃ k, m1.exp k < m2.exp k ∧ ∀ j, k < j → m1.exp j = m2.exp j

theorem lt_irrefl (m : Monom) : ¬ lt m m := by
  rintro ⟨k, hk, _⟩; exact Nat.lt_irrefl _ hk

theorem lt_trans {m1 m2 m3 : Monom} (h12 : lt m1 m2) (h23 : lt m2 m3) : lt m1 m3 := by
  rcases h12 with ⟨k1, hk1, heq1⟩
  rcases h23 with ⟨k2, hk2, heq2⟩
  by_cases h : k1 < k2
  · refine ⟨k2, ?_, fun j hj => by rw [heq1 j (by omega), heq2 j hj]⟩
    rw [heq1 k2 h]; exact hk2
  · by_cases h' : k2 < k1
    · refine ⟨k1, ?_, fun j hj => by rw [heq1 j hj, heq2 j (by omega)]⟩
      rw [← heq2 k1 h']; exact hk1
    · have hk : k1 = k2 := by omega
      subst hk
      exact ⟨k1, Nat.lt_trans hk1 hk2, fun j hj => by rw [heq1 j hj, heq2 j hj]⟩

theorem lt_trichotomy (m1 m2 : Monom) : lt m1 m2 ∨ m1 = m2 ∨ lt m2 m1 := by
  rcases m1.finSupp with ⟨N1, h1⟩
  rcases m2.finSupp with ⟨N2, h2⟩
  have aux : ∀ N, (∀ j, N ≤ j → m1.exp j = m2.exp j) → lt m1 m2 ∨ m1 = m2 ∨ lt m2 m1 := by
    intro N
    induction N with
    | zero =>
      intro hN
      exact Or.inr (Or.inl (ext (fun i => hN i (Nat.zero_le i))))
    | succ n ih =>
      intro hN
      by_cases hn : m1.exp n = m2.exp n
      · apply ih
        intro j hj
        by_cases hj' : j = n
        · subst hj'; exact hn
        · exact hN j (by omega)
      · by_cases hlt : m1.exp n < m2.exp n
        · exact Or.inl ⟨n, hlt, fun j hj => hN j (by omega)⟩
        · exact Or.inr (Or.inr ⟨n, by omega, fun j hj => (hN j (by omega)).symm⟩)
  exact aux (max N1 N2) (fun j hj => by rw [h1 j (by omega), h2 j (by omega)])

theorem lt_add_right {m1 m2 : Monom} (h : lt m1 m2) (m3 : Monom) : lt (m1 + m3) (m2 + m3) := by
  rcases h with ⟨k, hk, heq⟩
  refine ⟨k, ?_, fun j hj => ?_⟩
  · simp only [add_exp]; omega
  · simp only [add_exp, heq j hj]

theorem lt_add_left (m3 : Monom) {m1 m2 : Monom} (h : lt m1 m2) : lt (m3 + m1) (m3 + m2) := by
  rw [add_comm m3 m1, add_comm m3 m2]; exact lt_add_right h m3

theorem exists_max_of_nonempty (L : List Monom) (hne : L ≠ []) :
    ∃ m ∈ L, ∀ x ∈ L, x = m ∨ lt x m := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a L ih =>
    cases L with
    | nil => exact ⟨a, List.mem_cons_self, fun x hx => Or.inl (List.mem_singleton.mp hx)⟩
    | cons b L' =>
      rcases ih (List.cons_ne_nil b L') with ⟨m, hm, hmax⟩
      rcases lt_trichotomy a m with hlt | heq | hgt
      · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr hlt
        · exact hmax x hx'
      · subst heq
        refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · exact hmax x hx'
      · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rcases hmax x hx' with rfl | hxm
          · exact Or.inr hgt
          · exact Or.inr (lt_trans hxm hgt)

/-- Rename variables in a monomial along a map `σ : Nat → Nat`. -/
def mapVar (σ : Nat → Nat) (m : Monom) : Monom where
  exp := fun j => if h : ∃ i, σ i = j then m.exp (Classical.choose h) else 0
  finSupp := by
    rcases m.finSupp with ⟨N, hN⟩
    let B := ((List.range N).map σ).foldr max 0 + 1
    refine ⟨B, fun j hj => ?_⟩
    by_cases hex : ∃ i, σ i = j
    · simp only [hex, dite_true]
      have hspec : σ (Classical.choose hex) = j := Classical.choose_spec hex
      have hge : N ≤ Classical.choose hex := by
        apply Classical.byContradiction
        intro hlt
        have hi : Classical.choose hex ∈ List.range N := List.mem_range.mpr (Nat.lt_of_not_le hlt)
        have hmem : j ∈ (List.range N).map σ := List.mem_map.mpr ⟨Classical.choose hex, hi, hspec⟩
        have hle : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ L.foldr max 0 := by
          intro L
          induction L with
          | nil => intro x hx; cases hx
          | cons a L ih =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Nat.le_max_left _ _
            · exact Nat.le_trans (ih x hx') (Nat.le_max_right _ _)
        have hjb : j ≤ ((List.range N).map σ).foldr max 0 := hle _ j hmem
        exact Nat.not_le_of_lt (Nat.lt_succ_of_le hjb) hj
      exact hN _ hge
    · simp only [hex, dite_false]

theorem mapVar_exp_apply {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j)
    (m : Monom) (i : Nat) : (m.mapVar σ).exp (σ i) = m.exp i := by
  have hex : ∃ k, σ k = σ i := ⟨i, rfl⟩
  simp only [mapVar, hex, dite_true]
  have heq : Classical.choose hex = i := hσ _ _ (Classical.choose_spec hex)
  rw [heq]

theorem mapVar_exp_of_not_mem {σ : Nat → Nat} (m : Monom) (j : Nat)
    (h : ¬ ∃ i, σ i = j) : (m.mapVar σ).exp j = 0 := by
  simp only [mapVar, h, dite_false]

theorem mapVar_inj {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j)
    {m1 m2 : Monom} (h : m1.mapVar σ = m2.mapVar σ) : m1 = m2 := by
  apply ext
  intro i
  have := congrArg (fun m => m.exp (σ i)) h
  simpa [mapVar_exp_apply hσ] using this

theorem mapVar_zero (σ : Nat → Nat) : (0 : Monom).mapVar σ = 0 := by
  apply ext; intro j; simp only [mapVar, zero_exp]; split <;> rfl

theorem mapVar_single {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (v k : Nat) :
    (single v k).mapVar σ = single (σ v) k := by
  apply ext; intro j
  simp only [mapVar, single_exp]
  by_cases hex : ∃ i, σ i = j
  · simp only [hex, dite_true]
    have hspec : σ (Classical.choose hex) = j := Classical.choose_spec hex
    by_cases hj : j = σ v
    · subst hj
      have hc : Classical.choose hex = v := hσ _ _ hspec
      simp [hc]
    · have hc : Classical.choose hex ≠ v := fun hcv => hj (by rw [← hspec, hcv])
      simp [hj, hc]
  · simp only [hex, dite_false]
    have hj : j ≠ σ v := fun hj => hex ⟨v, hj.symm⟩
    simp [hj]

theorem mapVar_add (σ : Nat → Nat) (m1 m2 : Monom) :
    (m1 + m2).mapVar σ = m1.mapVar σ + m2.mapVar σ := by
  apply ext; intro j
  simp only [add_exp, mapVar]
  by_cases hex : ∃ i, σ i = j
  · simp [hex]
  · simp [hex]

end Monom

/-- Multivariate polynomials over a `Lean.Grind.CommRing R`. -/
structure MvPoly (R : Type) [Lean.Grind.CommRing R] where
  coeff : Monom → R
  finSupp : HasFinSupp coeff

namespace MvPoly

section CommRingSection

variable {R : Type} [Lean.Grind.CommRing R]

theorem ext {p q : MvPoly R} (h : ∀ m, p.coeff m = q.coeff m) : p = q := by
  cases p; cases q; simp only [mk.injEq]; exact funext h

def zero : MvPoly R where
  coeff := fun _ => 0
  finSupp := ⟨[], fun _ h => absurd rfl h⟩

def C (r : R) : MvPoly R where
  coeff := fun m => if m = 0 then r else 0
  finSupp := ⟨[0], fun m hm => by
    by_cases h : m = 0
    · simp [h]
    · simp [h] at hm⟩

def one : MvPoly R := C 1

def X (v : Nat) : MvPoly R where
  coeff := fun m => if m = Monom.single v 1 then 1 else 0
  finSupp := ⟨[Monom.single v 1], fun m hm => by
    by_cases h : m = Monom.single v 1
    · simp [h]
    · simp [h] at hm⟩

def add (p q : MvPoly R) : MvPoly R where
  coeff := fun m => p.coeff m + q.coeff m
  finSupp := by
    rcases p.finSupp with ⟨L1, h1⟩
    rcases q.finSupp with ⟨L2, h2⟩
    refine ⟨L1 ++ L2, fun m hm => ?_⟩
    dsimp only at hm
    by_cases hp : p.coeff m = 0
    · apply List.mem_append_right
      apply h2; intro hq; apply hm; rw [hp, hq]; grind
    · exact List.mem_append_left _ (h1 m hp)

def neg (p : MvPoly R) : MvPoly R where
  coeff := fun m => -p.coeff m
  finSupp := by
    rcases p.finSupp with ⟨L, hL⟩
    refine ⟨L, fun m hm => hL m (fun hp => by dsimp only at hm; apply hm; rw [hp]; grind)⟩

def sub (p q : MvPoly R) : MvPoly R := add p (neg q)

def mul (p q : MvPoly R) : MvPoly R where
  coeff := fun m =>
    finSum (fun m1 => if m1 ≤ m then p.coeff m1 * q.coeff (m - m1) else 0)
  finSupp := by
    rcases p.finSupp with ⟨L1, h1⟩
    rcases q.finSupp with ⟨L2, h2⟩
    let L := L1.flatMap (fun m1 => L2.map (fun m2 => m1 + m2))
    refine ⟨L, fun m hm => ?_⟩
    dsimp only at hm
    have hex : ∃ m1, (if m1 ≤ m then p.coeff m1 * q.coeff (m - m1) else 0) ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      apply hm
      have hzero : ∀ m1, (if m1 ≤ m then p.coeff m1 * q.coeff (m - m1) else 0) = 0 :=
        fun m1 => Classical.byContradiction (fun hne => hall ⟨m1, hne⟩)
      rw [finSum_congr hzero]
      exact finSum_zero
    rcases hex with ⟨m1, hm1⟩
    by_cases hle : m1 ≤ m
    · simp only [hle, ite_true] at hm1
      have hp1 : p.coeff m1 ≠ 0 := fun h0 => hm1 (by rw [h0]; grind)
      have hq2 : q.coeff (m - m1) ≠ 0 := fun h0 => hm1 (by rw [h0]; grind)
      have hmem1 : m1 ∈ L1 := h1 m1 hp1
      have hmem2 : m - m1 ∈ L2 := h2 (m - m1) hq2
      simp only [L, List.mem_flatMap, List.mem_map]
      exact ⟨m1, hmem1, m - m1, hmem2, Monom.add_sub_cancel_of_le hle⟩
    · simp only [hle, ite_false] at hm1
      exact absurd rfl hm1

def natCast (n : Nat) : MvPoly R := C (@NatCast.natCast R Lean.Grind.Semiring.natCast n)
def intCast (i : Int) : MvPoly R := C (@IntCast.intCast R Lean.Grind.Ring.intCast i)

def pow (p : MvPoly R) : Nat → MvPoly R
  | 0 => one
  | n + 1 => mul (pow p n) p

instance : Zero (MvPoly R) := ⟨zero⟩
instance : One (MvPoly R) := ⟨one⟩
instance : Add (MvPoly R) := ⟨add⟩
instance : Neg (MvPoly R) := ⟨neg⟩
instance : Sub (MvPoly R) := ⟨sub⟩
instance : Mul (MvPoly R) := ⟨mul⟩
instance : NatCast (MvPoly R) := ⟨natCast⟩
instance : IntCast (MvPoly R) := ⟨intCast⟩
instance (n : Nat) : OfNat (MvPoly R) n := ⟨natCast n⟩
instance : SMul Nat (MvPoly R) := ⟨fun n p => mul (natCast n) p⟩
instance : SMul Int (MvPoly R) := ⟨fun i p => mul (intCast i) p⟩
instance : HPow (MvPoly R) Nat (MvPoly R) := ⟨pow⟩

theorem zero_coeff (m : Monom) : (0 : MvPoly R).coeff m = 0 := by
  change (if m = 0 then (@NatCast.natCast R Lean.Grind.Semiring.natCast 0) else 0) = 0
  by_cases hm : m = 0 <;> simp [hm] <;> grind

theorem add_coeff (p q : MvPoly R) (m : Monom) : (p + q).coeff m = p.coeff m + q.coeff m := rfl
theorem neg_coeff (p : MvPoly R) (m : Monom) : (-p).coeff m = -p.coeff m := rfl
theorem sub_coeff (p q : MvPoly R) (m : Monom) : (p - q).coeff m = p.coeff m + -q.coeff m := rfl
theorem C_coeff (r : R) (m : Monom) : (C r).coeff m = if m = 0 then r else 0 := rfl

theorem one_coeff (m : Monom) : (1 : MvPoly R).coeff m = if m = 0 then 1 else 0 := by
  change (if m = 0 then (@NatCast.natCast R Lean.Grind.Semiring.natCast 1) else 0) = if m = 0 then 1 else 0
  by_cases hm : m = 0 <;> simp [hm] <;> grind

theorem X_coeff (v : Nat) (m : Monom) :
    (X v : MvPoly R).coeff m = if m = Monom.single v 1 then 1 else 0 := rfl

theorem mul_coeff (p q : MvPoly R) (m : Monom) :
    (p * q).coeff m = finSum (fun m1 => if m1 ≤ m then p.coeff m1 * q.coeff (m - m1) else 0) := rfl

private theorem mul_term_finSupp (p q : MvPoly R) (m : Monom) :
    HasFinSupp (fun m1 => if m1 ≤ m then p.coeff m1 * q.coeff (m - m1) else 0) := by
  rcases p.finSupp with ⟨L, hL⟩
  refine ⟨L, fun m1 hm1 => ?_⟩
  by_cases hle : m1 ≤ m
  · simp only [hle, ite_true] at hm1
    exact hL m1 (fun h0 => hm1 (by rw [h0]; grind))
  · simp only [hle, ite_false] at hm1
    exact absurd rfl hm1

theorem mul_comm (p q : MvPoly R) : p * q = q * p := by
  apply ext; intro m
  simp only [mul_coeff]
  apply finSum_bij
    (fun m1 => if m1 ≤ m then p.coeff m1 * q.coeff (m - m1) else 0)
    (fun m2 => if m2 ≤ m then q.coeff m2 * p.coeff (m - m2) else 0)
    (fun m1 => m - m1) (fun m2 => m - m2)
    (mul_term_finSupp p q m)
  · intro m1 hm1
    have hle : m1 ≤ m := Classical.byContradiction (fun h => by simp [h] at hm1)
    apply Monom.ext; intro i; simp only [Monom.sub_exp]; exact Nat.sub_sub_self (hle i)
  · intro m2 hm2
    have hle : m2 ≤ m := Classical.byContradiction (fun h => by simp [h] at hm2)
    apply Monom.ext; intro i; simp only [Monom.sub_exp]; exact Nat.sub_sub_self (hle i)
  · intro m1 hm1
    have hle : m1 ≤ m := Classical.byContradiction (fun h => by simp [h] at hm1)
    have hle2 : m - m1 ≤ m := fun i => Nat.sub_le _ _
    have hsub : m - (m - m1) = m1 := Monom.ext (fun i => Nat.sub_sub_self (hle i))
    simp only [hle, hle2, hsub, ite_true]; grind
  · intro m2 hm2
    have hle : m2 ≤ m := Classical.byContradiction (fun h => by simp [h] at hm2)
    have hle2 : m - m2 ≤ m := fun i => Nat.sub_le _ _
    have hsub : m - (m - m2) = m2 := Monom.ext (fun i => Nat.sub_sub_self (hle i))
    simp only [hle, hle2, hsub, ite_true]; grind

theorem mul_one (p : MvPoly R) : p * 1 = p := by
  apply ext; intro m
  rw [mul_coeff]
  have hcongr : ∀ m1, (if m1 ≤ m then p.coeff m1 * (1 : MvPoly R).coeff (m - m1) else 0) =
      (if m1 = m then p.coeff m else 0) := by
    intro m1
    by_cases heq : m1 = m
    · rw [heq]
      have hsub : m - m = 0 := Monom.ext (fun _ => Nat.sub_self _)
      simp only [Monom.le_refl, hsub, one_coeff, ite_true]; grind
    · simp only [heq, ite_false]
      by_cases hle : m1 ≤ m
      · have hne0 : m - m1 ≠ 0 := by
          intro h0
          apply heq
          have := Monom.add_sub_cancel_of_le hle
          rw [h0, Monom.add_zero] at this
          exact this
        simp only [hle, one_coeff, hne0, ite_true, ite_false]; grind
      · simp [hle]
  rw [finSum_congr hcongr, finSum_single]

theorem zero_mul (p : MvPoly R) : 0 * p = 0 := by
  apply ext; intro m
  rw [mul_coeff, zero_coeff]
  have hcongr : ∀ m1, (if m1 ≤ m then (0 : MvPoly R).coeff m1 * p.coeff (m - m1) else 0) = 0 := by
    intro m1
    simp only [zero_coeff]
    by_cases hle : m1 ≤ m
    · simp only [hle, ite_true]; grind
    · simp [hle]
  rw [finSum_congr hcongr]
  exact finSum_zero

theorem left_distrib (p q s : MvPoly R) : p * (q + s) = p * q + p * s := by
  apply ext; intro m
  simp only [mul_coeff, add_coeff]
  rw [← finSum_add (mul_term_finSupp p q m) (mul_term_finSupp p s m)]
  apply finSum_congr; intro m1
  by_cases hle : m1 ≤ m <;> simp [hle] <;> grind

theorem mul_assoc (p q s : MvPoly R) : p * q * s = p * (q * s) := by
  apply ext; intro m
  rcases p.finSupp with ⟨Lp, hLp⟩
  rcases q.finSupp with ⟨Lq, hLq⟩
  simp only [mul_coeff]
  have lhs_eq : finSum (fun m12 => if m12 ≤ m then
      finSum (fun m1 => if m1 ≤ m12 then p.coeff m1 * q.coeff (m12 - m1) else 0) * s.coeff (m - m12) else 0) =
    finSum (fun m12 => finSum (fun m1 =>
      if m1 ≤ m12 ∧ m12 ≤ m then p.coeff m1 * q.coeff (m12 - m1) * s.coeff (m - m12) else 0)) := by
    apply finSum_congr; intro m12
    by_cases h12 : m12 ≤ m
    · simp only [h12, ite_true, and_true]
      rw [← finSum_mul_right (s.coeff (m - m12)) (mul_term_finSupp p q m12)]
      apply finSum_congr; intro m1
      by_cases h1 : m1 ≤ m12 <;> simp [h1] <;> grind
    · simp only [h12, ite_false, and_false]; exact finSum_zero.symm
  rw [lhs_eq]
  have hL12 : ∀ m12 m1, (if m1 ≤ m12 ∧ m12 ≤ m then p.coeff m1 * q.coeff (m12 - m1) * s.coeff (m - m12) else 0) ≠ 0 →
      m12 ∈ Lp.flatMap (fun a => Lq.map (fun b => a + b)) := by
    intro m12 m1 hne
    by_cases h : m1 ≤ m12 ∧ m12 ≤ m
    · simp only [h] at hne
      have hp1 : p.coeff m1 ≠ 0 := fun h0 => hne (by rw [h0]; grind)
      have hq2 : q.coeff (m12 - m1) ≠ 0 := fun h0 => hne (by rw [h0]; grind)
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨m1, hLp m1 hp1, m12 - m1, hLq _ hq2, Monom.add_sub_cancel_of_le h.1⟩
    · simp [h] at hne
  have hL1 : ∀ m12 m1, (if m1 ≤ m12 ∧ m12 ≤ m then p.coeff m1 * q.coeff (m12 - m1) * s.coeff (m - m12) else 0) ≠ 0 →
      m1 ∈ Lp := by
    intro m12 m1 hne
    by_cases h : m1 ≤ m12 ∧ m12 ≤ m
    · simp only [h] at hne
      exact hLp m1 (fun h0 => hne (by rw [h0]; grind))
    · simp [h] at hne
  rw [finSum_comm _ (Lp.flatMap (fun a => Lq.map (fun b => a + b))) Lp hL12 hL1]
  apply finSum_congr; intro m1
  by_cases h1 : m1 ≤ m
  · simp only [h1, ite_true]
    rw [← finSum_mul_left (p.coeff m1) (mul_term_finSupp q s (m - m1))]
    apply finSum_bij
      (fun m12 => if m1 ≤ m12 ∧ m12 ≤ m then p.coeff m1 * q.coeff (m12 - m1) * s.coeff (m - m12) else 0)
      (fun m2 => p.coeff m1 * (if m2 ≤ m - m1 then q.coeff m2 * s.coeff (m - m1 - m2) else 0))
      (fun m12 => m12 - m1) (fun m2 => m1 + m2)
      ⟨Lp.flatMap (fun a => Lq.map (fun b => a + b)), fun m12 hne => hL12 m12 m1 hne⟩
    · intro m12 hm12
      have h : m1 ≤ m12 ∧ m12 ≤ m := Classical.byContradiction (fun hn => by simp [hn] at hm12)
      exact Monom.add_sub_cancel_of_le h.1
    · intro m2 _
      exact Monom.add_sub_cancel_left m1 m2
    · intro m12 hm12
      have h : m1 ≤ m12 ∧ m12 ≤ m := Classical.byContradiction (fun hn => by simp [hn] at hm12)
      have h2 : m12 - m1 ≤ m - m1 := fun i => Nat.sub_le_sub_right (h.2 i) (m1.exp i)
      have hsub : m - m1 - (m12 - m1) = m - m12 := Monom.ext (fun i => by
        simp only [Monom.sub_exp]; have := h.1 i; have := h.2 i; omega)
      simp only [h, h2, hsub, ite_true]; grind
    · intro m2 hm2
      have h2 : m2 ≤ m - m1 := Classical.byContradiction (fun hn => by
        simp only [hn, ite_false] at hm2; exact hm2 (by grind))
      have h12 : m1 ≤ m1 + m2 ∧ m1 + m2 ≤ m := ⟨Monom.le_add_left m1 m2, fun i => by
        simp only [Monom.add_exp]; have := h1 i; have := h2 i; simp only [Monom.sub_exp] at this; omega⟩
      have hsub1 : m1 + m2 - m1 = m2 := Monom.add_sub_cancel_left m1 m2
      have hsub2 : m - (m1 + m2) = m - m1 - m2 := Monom.ext (fun i => by
        simp only [Monom.sub_exp, Monom.add_exp]; omega)
      simp only [h2, h12, hsub1, hsub2, ite_true]; grind
  · simp only [h1, ite_false]
    have hcongr : ∀ m12, (if m1 ≤ m12 ∧ m12 ≤ m then p.coeff m1 * q.coeff (m12 - m1) * s.coeff (m - m12) else 0) = 0 := by
      intro m12
      have hnot : ¬ (m1 ≤ m12 ∧ m12 ≤ m) := fun ⟨ha, hb⟩ => h1 (fun i => Nat.le_trans (ha i) (hb i))
      simp [hnot]
    rw [finSum_congr hcongr]
    exact @finSum_zero Monom R _

theorem C_add (r s : R) : C (r + s) = C r + C s := by
  apply ext; intro m; simp only [C_coeff, add_coeff]; by_cases hm : m = 0 <;> simp [hm] <;> grind

theorem C_neg (r : R) : C (-r) = -C r := by
  apply ext; intro m; simp only [C_coeff, neg_coeff]; by_cases hm : m = 0 <;> simp [hm] <;> grind

theorem C_zero : C (0 : R) = 0 := by
  apply ext; intro m; simp only [C_coeff, zero_coeff]; by_cases hm : m = 0 <;> simp [hm]

theorem C_mul (r s : R) : C (r * s) = C r * C s := by
  apply ext; intro m
  rw [C_coeff, mul_coeff]
  by_cases hm : m = 0
  · subst hm
    have hcongr : ∀ m1, (if m1 ≤ 0 then (C r).coeff m1 * (C s).coeff (0 - m1) else 0) =
        (if m1 = 0 then r * s else 0) := by
      intro m1
      by_cases h1 : m1 = 0
      · subst h1
        have hsub : (0 : Monom) - 0 = 0 := Monom.ext (fun _ => rfl)
        simp [Monom.le_refl, hsub, C_coeff]
      · simp only [h1, C_coeff, ite_false]
        by_cases hle : m1 ≤ 0
        · simp only [hle, ite_true]; grind
        · simp [hle]
    simp only [ite_true]
    rw [finSum_congr hcongr, finSum_single]
  · simp only [hm, ite_false]
    have hcongr : ∀ m1, (if m1 ≤ m then (C r).coeff m1 * (C s).coeff (m - m1) else 0) = 0 := by
      intro m1
      by_cases h1 : m1 = 0
      · subst h1
        have hsub : m - 0 = m := Monom.ext (fun _ => Nat.sub_zero _)
        simp only [C_coeff, hsub, hm, ite_false]
        by_cases hle : (0 : Monom) ≤ m
        · simp only [hle, ite_true]; grind
        · simp [hle]
      · simp only [C_coeff, h1, ite_false]
        by_cases hle : m1 ≤ m
        · simp only [hle, ite_true]; grind
        · simp [hle]
    rw [finSum_congr hcongr]
    exact (@finSum_zero Monom R _).symm

instance : Lean.Grind.CommRing (MvPoly R) where
  add_zero := fun p => ext (fun m => by simp [add_coeff, zero_coeff]; grind)
  add_comm := fun p q => ext (fun m => by simp [add_coeff]; grind)
  add_assoc := fun p q s => ext (fun m => by simp [add_coeff]; grind)
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := fun p => by rw [mul_comm, mul_one]
  left_distrib := left_distrib
  right_distrib := fun p q s => by rw [mul_comm, left_distrib, mul_comm s p, mul_comm s q]
  zero_mul := zero_mul
  mul_zero := fun p => by rw [mul_comm, zero_mul]
  pow_zero := fun _ => by
    change C (1 : R) = C (@NatCast.natCast R Lean.Grind.Semiring.natCast 1)
    congr 1; grind
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => by
    change C (@NatCast.natCast R Lean.Grind.Semiring.natCast (n + 1)) =
      C (@NatCast.natCast R Lean.Grind.Semiring.natCast n) + C (@NatCast.natCast R Lean.Grind.Semiring.natCast 1)
    rw [← C_add]; congr 1; grind
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := fun p => ext (fun m => by simp [add_coeff, neg_coeff, zero_coeff]; grind)
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i p => by
    change C (@IntCast.intCast R Lean.Grind.Ring.intCast (-i)) * p =
      -(C (@IntCast.intCast R Lean.Grind.Ring.intCast i) * p)
    have hneg : @IntCast.intCast R Lean.Grind.Ring.intCast (-i) = -@IntCast.intCast R Lean.Grind.Ring.intCast i := by grind
    rw [hneg, C_neg]
    apply ext; intro m
    simp only [mul_coeff, neg_coeff]
    have h1 : ∀ m1, (if m1 ≤ m then -(C (@IntCast.intCast R Lean.Grind.Ring.intCast i)).coeff m1 * p.coeff (m - m1) else 0) =
        (-1 : R) * (if m1 ≤ m then (C (@IntCast.intCast R Lean.Grind.Ring.intCast i)).coeff m1 * p.coeff (m - m1) else 0) := by
      intro m1; by_cases hle : m1 ≤ m <;> simp [hle] <;> grind
    rw [finSum_congr h1, finSum_mul_left (-1) (mul_term_finSupp (C (@IntCast.intCast R Lean.Grind.Ring.intCast i)) p m)]
    grind
  zsmul_natCast_eq_nsmul := fun n p => by
    change C (@IntCast.intCast R Lean.Grind.Ring.intCast (n : Int)) * p =
      C (@NatCast.natCast R Lean.Grind.Semiring.natCast n) * p
    have h : @IntCast.intCast R Lean.Grind.Ring.intCast (n : Int) =
      @NatCast.natCast R Lean.Grind.Semiring.natCast n :=
      (Lean.Grind.Ring.intCast_ofNat n).trans (Lean.Grind.Semiring.ofNat_eq_natCast n)
    rw [h]
  intCast_ofNat := fun n => by
    change C (@IntCast.intCast R Lean.Grind.Ring.intCast (OfNat.ofNat n)) =
      C (@NatCast.natCast R Lean.Grind.Semiring.natCast n)
    congr 1
    exact (Lean.Grind.Ring.intCast_ofNat n).trans (Lean.Grind.Semiring.ofNat_eq_natCast n)
  intCast_neg := fun i => by
    change C (@IntCast.intCast R Lean.Grind.Ring.intCast (-i)) =
      -C (@IntCast.intCast R Lean.Grind.Ring.intCast i)
    rw [← C_neg]; congr 1; grind
  mul_comm := mul_comm

/-! ### Univariate view in a chosen variable `v : Nat` -/

/-- Extract the coefficient of `X v ^ k` in `p` (as a polynomial independent of `v`). -/
def coeffIn (v k : Nat) (p : MvPoly R) : MvPoly R where
  coeff := fun m => if m.exp v = 0 then p.coeff (m.set v k) else 0
  finSupp := by
    rcases p.finSupp with ⟨L, hL⟩
    refine ⟨L.map (Monom.erase v), fun m hm => ?_⟩
    by_cases hv : m.exp v = 0
    · simp only [hv, ite_true] at hm
      rw [List.mem_map]
      refine ⟨m.set v k, hL _ hm, ?_⟩
      apply Monom.ext; intro i
      simp only [Monom.erase_exp, Monom.set_exp]
      by_cases hiv : i = v
      · subst hiv; simp [hv]
      · simp [hiv]
    · simp [hv] at hm

/-- `p` does not depend on variable `v`. -/
def isIndepOf (v : Nat) (p : MvPoly R) : Prop :=
  ∀ m, p.coeff m ≠ 0 → m.exp v = 0

/-- `p` has degree at most `d` in variable `v`. -/
def degInLe (v d : Nat) (p : MvPoly R) : Prop :=
  ∀ k, d < k → coeffIn v k p = 0

/-- `p` has exact degree `d` in variable `v`: degree ≤ `d` and `d`-th coefficient non-zero. -/
def hasDegIn (v d : Nat) (p : MvPoly R) : Prop :=
  degInLe v d p ∧ coeffIn v d p ≠ 0

/-- The exact degree of `p` in variable `v` (0 if `p = 0`). -/
def degIn (v : Nat) (p : MvPoly R) : Nat :=
  let L := Classical.choose p.finSupp
  (L.filter (fun m => decide (p.coeff m ≠ 0))).foldr (fun m acc => max (m.exp v) acc) 0

theorem coeffIn_coeff (v k : Nat) (p : MvPoly R) (m : Monom) :
    (coeffIn v k p).coeff m = if m.exp v = 0 then p.coeff (m.set v k) else 0 := rfl

theorem coeffIn_isIndepOf (v k : Nat) (p : MvPoly R) : isIndepOf v (coeffIn v k p) := by
  intro m hm
  apply Classical.byContradiction; intro hne
  simp [coeffIn_coeff, hne] at hm

theorem coeffIn_eq_zero_iff (v k : Nat) (p : MvPoly R) :
    coeffIn v k p = 0 ↔ ∀ m, m.exp v = k → p.coeff m = 0 := by
  constructor
  · intro h m hm
    have h0 := congrArg (fun q : MvPoly R => q.coeff (m.erase v)) h
    have her : (m.erase v).exp v = 0 := by simp [Monom.erase_exp]
    have hset : (m.erase v).set v k = m := by
      rw [Monom.set_erase, ← hm, Monom.set_self]
    simpa [coeffIn_coeff, her, hset, zero_coeff] using h0
  · intro h
    apply ext; intro m
    simp only [coeffIn_coeff, zero_coeff]
    by_cases hv : m.exp v = 0
    · simp only [hv, ite_true]
      exact h (m.set v k) (by simp [Monom.set_exp])
    · simp [hv]

theorem eq_of_coeffIn_eq (v : Nat) {p q : MvPoly R} (h : ∀ k, coeffIn v k p = coeffIn v k q) : p = q := by
  apply ext; intro m
  have hk := congrArg (fun f : MvPoly R => f.coeff (m.erase v)) (h (m.exp v))
  have her : (m.erase v).exp v = 0 := by simp [Monom.erase_exp]
  have hset : (m.erase v).set v (m.exp v) = m := by rw [Monom.set_erase, Monom.set_self]
  simpa [coeffIn_coeff, her, hset] using hk

theorem degInLe_iff (v d : Nat) (p : MvPoly R) :
    degInLe v d p ↔ ∀ m, p.coeff m ≠ 0 → m.exp v ≤ d := by
  constructor
  · intro h m hm
    apply Classical.byContradiction; intro hgt
    have := (coeffIn_eq_zero_iff v (m.exp v) p).mp (h (m.exp v) (Nat.lt_of_not_le hgt)) m rfl
    exact hm this
  · intro h k hk
    rw [coeffIn_eq_zero_iff]
    intro m hm
    apply Classical.byContradiction; intro hne
    have := h m hne
    omega

theorem hasDegIn.degIn_eq {v d : Nat} {p : MvPoly R} (h : hasDegIn v d p) : degIn v p = d := by
  unfold degIn
  have hspec := Classical.choose_spec p.finSupp
  let L := Classical.choose p.finSupp
  let S := L.filter (fun m => decide (p.coeff m ≠ 0))
  have hle : ∀ x ∈ S, x.exp v ≤ d := by
    intro x hx
    have hne : p.coeff x ≠ 0 := of_decide_eq_true (List.mem_filter.mp hx).2
    exact (degInLe_iff v d p).mp h.1 x hne
  have hex : ∃ m ∈ S, m.exp v = d := by
    have hne : ¬ ∀ m, m.exp v = d → p.coeff m = 0 := by
      intro hall; exact h.2 ((coeffIn_eq_zero_iff v d p).mpr hall)
    have hne' : ∃ m, m.exp v = d ∧ p.coeff m ≠ 0 := by
      apply Classical.byContradiction; intro hno
      apply hne; intro m hm
      exact Classical.byContradiction (fun hc => hno ⟨m, hm, hc⟩)
    rcases hne' with ⟨m, hmd, hmc⟩
    exact ⟨m, List.mem_filter.mpr ⟨hspec m hmc, decide_eq_true hmc⟩, hmd⟩
  have hfold_le : ∀ (M : List Monom), (∀ x ∈ M, x.exp v ≤ d) →
      M.foldr (fun m acc => max (m.exp v) acc) 0 ≤ d := by
    intro M
    induction M with
    | nil => intro _; exact Nat.zero_le d
    | cons a M ih =>
      intro hM
      simp only [List.foldr]
      exact Nat.max_le.mpr ⟨hM a List.mem_cons_self, ih (fun x hx => hM x (List.mem_cons_of_mem a hx))⟩
  have hfold_ge : ∀ (M : List Monom) (m : Monom), m ∈ M →
      m.exp v ≤ M.foldr (fun m acc => max (m.exp v) acc) 0 := by
    intro M m
    induction M with
    | nil => intro h; cases h
    | cons a M ih =>
      intro hm
      simp only [List.foldr]
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hm') (Nat.le_max_right _ _)
  rcases hex with ⟨m, hmS, hmd⟩
  have h1 := hfold_le S hle
  have h2 := hfold_ge S m hmS
  change S.foldr (fun m acc => max (m.exp v) acc) 0 = d
  omega

theorem hasDegIn.ne_zero {v d : Nat} {p : MvPoly R} (h : hasDegIn v d p) : p ≠ 0 := by
  intro hp; subst hp
  apply h.2
  rw [coeffIn_eq_zero_iff]; intro _ _; exact zero_coeff _

theorem coeffIn_zero (v k : Nat) : coeffIn v k (0 : MvPoly R) = 0 := by
  rw [coeffIn_eq_zero_iff]; intro _ _; exact zero_coeff _

theorem coeffIn_add (v k : Nat) (p q : MvPoly R) :
    coeffIn v k (p + q) = coeffIn v k p + coeffIn v k q := by
  apply ext; intro m; simp only [coeffIn_coeff, add_coeff]; by_cases h : m.exp v = 0 <;> simp [h] <;> grind

theorem coeffIn_neg (v k : Nat) (p : MvPoly R) :
    coeffIn v k (-p) = -coeffIn v k p := by
  apply ext; intro m; simp only [coeffIn_coeff, neg_coeff]; by_cases h : m.exp v = 0 <;> simp [h] <;> grind

theorem coeffIn_sub (v k : Nat) (p q : MvPoly R) :
    coeffIn v k (p - q) = coeffIn v k p - coeffIn v k q := by
  change coeffIn v k (p + -q) = coeffIn v k p + -coeffIn v k q
  rw [coeffIn_add, coeffIn_neg]

theorem coeffIn_of_isIndepOf {v : Nat} {p : MvPoly R} (hp : isIndepOf v p) (k : Nat) :
    coeffIn v k p = if k = 0 then p else 0 := by
  apply ext; intro m
  simp only [coeffIn_coeff]
  by_cases hk : k = 0
  · subst hk; simp only [ite_true]
    by_cases hv : m.exp v = 0
    · simp only [hv, ite_true]
      have hset : m.set v 0 = m := by rw [← hv, Monom.set_self]
      rw [hset]
    · simp only [hv, ite_false]
      have h0 : p.coeff m = 0 := Classical.byContradiction (fun hne => hv (hp m hne))
      exact h0.symm
  · simp only [hk, ite_false, zero_coeff]
    by_cases hv : m.exp v = 0
    · simp only [hv, ite_true]
      exact Classical.byContradiction (fun hne => hk (by have := hp (m.set v k) hne; simp [Monom.set_exp] at this; exact this))
    · simp [hv]

theorem coeffIn_C (v k : Nat) (r : R) :
    coeffIn v k (C r) = if k = 0 then C r else 0 := by
  apply coeffIn_of_isIndepOf
  intro m hm
  have hm0 : m = 0 := Classical.byContradiction (fun h => by simp [C_coeff, h] at hm)
  rw [hm0]; rfl

theorem coeffIn_X (v w k : Nat) :
    coeffIn v k (X w : MvPoly R) =
      if w = v then (if k = 1 then 1 else 0) else (if k = 0 then X w else 0) := by
  apply ext; intro m
  by_cases hwv : w = v
  · subst hwv
    simp only [ite_true, coeffIn_coeff]
    by_cases hk : k = 1
    · subst hk; simp only [ite_true, X_coeff, one_coeff]
      by_cases hm0 : m = 0
      · subst hm0
        have h0 : (0 : Monom).exp w = 0 := rfl
        have hset : (0 : Monom).set w 1 = Monom.single w 1 :=
          Monom.ext (fun i => by simp [Monom.set_exp, Monom.single_exp, Monom.zero_exp])
        simp [h0, hset]
      · simp only [hm0, ite_false]
        by_cases hv0 : m.exp w = 0
        · simp only [hv0, ite_true]
          have hne : m.set w 1 ≠ Monom.single w 1 := by
            intro heq; apply hm0; apply Monom.ext; intro i
            rw [Monom.zero_exp]
            by_cases hi : i = w
            · subst hi; exact hv0
            · have := congrArg (fun x => x.exp i) heq
              simpa [Monom.set_exp, Monom.single_exp, hi] using this
          simp [hne]
        · simp [hv0]
    · simp only [hk, ite_false, zero_coeff, X_coeff]
      by_cases hv0 : m.exp w = 0
      · simp only [hv0, ite_true]
        have hne : m.set w k ≠ Monom.single w 1 := by
          intro heq
          have := congrArg (fun x => x.exp w) heq
          simp [Monom.set_exp, Monom.single_exp] at this
          exact hk this
        simp [hne]
      · simp [hv0]
  · simp only [hwv, ite_false]
    have hind : isIndepOf v (X w : MvPoly R) := by
      intro m hm
      have hmw : m = Monom.single w 1 := Classical.byContradiction (fun h => by simp [X_coeff, h] at hm)
      rw [hmw]; simp [Monom.single_exp, Ne.symm hwv]
    rw [coeffIn_of_isIndepOf hind k]

theorem coeffIn_comm {v w : Nat} (hvw : v ≠ w) (kv kw : Nat) (p : MvPoly R) :
    coeffIn v kv (coeffIn w kw p) = coeffIn w kw (coeffIn v kv p) := by
  apply ext; intro m
  simp only [coeffIn_coeff]
  by_cases hmv : m.exp v = 0 <;> by_cases hmw : m.exp w = 0
  · have h1 : (m.set v kv).exp w = 0 := by simp [Monom.set_exp, Ne.symm hvw, hmw]
    have h2 : (m.set w kw).exp v = 0 := by simp [Monom.set_exp, hvw, hmv]
    simp only [hmv, hmw, h1, h2, ite_true, Monom.set_comm hvw]
  · have h1 : (m.set v kv).exp w ≠ 0 := by simp [Monom.set_exp, Ne.symm hvw, hmw]
    simp [hmv, hmw, h1]
  · have h2 : (m.set w kw).exp v ≠ 0 := by simp [Monom.set_exp, hvw, hmv]
    simp [hmv, hmw, h2]
  · simp [hmv, hmw]

theorem listSum_coeff (L : List Nat) (f : Nat → MvPoly R) (m : Monom) :
    (listSum L f).coeff m = listSum L (fun i => (f i).coeff m) := by
  induction L with
  | nil => exact zero_coeff m
  | cons a L ih => simp [listSum_cons, add_coeff, ih]

theorem coeffIn_mul (v k : Nat) (p q : MvPoly R) :
    coeffIn v k (p * q) =
      listSum (List.range (k + 1)) (fun i => coeffIn v i p * coeffIn v (k - i) q) := by
  apply ext; intro m
  rw [coeffIn_coeff, listSum_coeff]
  by_cases hmv : m.exp v = 0
  · simp only [hmv, ite_true, mul_coeff]
    have hinner : ∀ i, i ∈ List.range (k + 1) →
        finSum (fun m1 => if m1 ≤ m then (coeffIn v i p).coeff m1 * (coeffIn v (k - i) q).coeff (m - m1) else 0) =
        finSum (fun m1 => if m1 ≤ m.set v k ∧ m1.exp v = i then p.coeff m1 * q.coeff (m.set v k - m1) else 0) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      apply finSum_bij
        (fun m1 => if m1 ≤ m then (coeffIn v i p).coeff m1 * (coeffIn v (k - i) q).coeff (m - m1) else 0)
        (fun m1 => if m1 ≤ m.set v k ∧ m1.exp v = i then p.coeff m1 * q.coeff (m.set v k - m1) else 0)
        (fun m1 => m1.set v i) (fun m1 => m1.erase v)
        (mul_term_finSupp (coeffIn v i p) (coeffIn v (k - i) q) m)
      · intro m1 hm1
        have hle : m1 ≤ m := Classical.byContradiction (fun h => by simp [h] at hm1)
        have hm1v : m1.exp v = 0 := by have := hle v; omega
        rw [Monom.erase_set]; exact Monom.ext (fun j => by
          simp only [Monom.erase_exp]; by_cases hjv : j = v
          · subst hjv; simp [hm1v]
          · simp [hjv])
      · intro m1 hm1
        have h : m1 ≤ m.set v k ∧ m1.exp v = i := Classical.byContradiction (fun hn => by simp [hn] at hm1)
        rw [Monom.set_erase, ← h.2, Monom.set_self]
      · intro m1 hm1
        have hle : m1 ≤ m := Classical.byContradiction (fun h => by simp [h] at hm1)
        have hm1v : m1.exp v = 0 := by have := hle v; omega
        have hmv2 : (m - m1).exp v = 0 := by simp [Monom.sub_exp, hmv, hm1v]
        have hle' : m1.set v i ≤ m.set v k := fun j => by
          simp only [Monom.set_exp]; by_cases hjv : j = v <;> simp [hjv, hik, hle j]
        have hexp' : (m1.set v i).exp v = i := by simp [Monom.set_exp]
        have hsub' : (m - m1).set v (k - i) = m.set v k - m1.set v i := Monom.ext (fun j => by
          simp only [Monom.set_exp, Monom.sub_exp]; by_cases hjv : j = v <;> simp [hjv])
        simp only [hle, hle', hexp', and_self, ite_true, coeffIn_coeff, hm1v, hmv2, hsub']
      · intro m1 hm1
        have h : m1 ≤ m.set v k ∧ m1.exp v = i := Classical.byContradiction (fun hn => by simp [hn] at hm1)
        have hle' : m1.erase v ≤ m := fun j => by
          simp only [Monom.erase_exp]
          by_cases hjv : j = v
          · simp [hjv]
          · simp only [hjv, ite_false]; have := h.1 j; simpa [Monom.set_exp, hjv] using this
        have herv : (m1.erase v).exp v = 0 := by simp [Monom.erase_exp]
        have hsubv : (m - m1.erase v).exp v = 0 := by simp [Monom.sub_exp, hmv]
        have hset1 : (m1.erase v).set v i = m1 := by rw [Monom.set_erase, ← h.2, Monom.set_self]
        have hset2 : (m - m1.erase v).set v (k - i) = m.set v k - m1 := Monom.ext (fun j => by
          simp only [Monom.set_exp, Monom.sub_exp, Monom.erase_exp]
          by_cases hjv : j = v
          · subst hjv; simp [h.2]
          · simp [hjv])
        simp only [h, hle', and_self, ite_true, coeffIn_coeff, herv, hsubv, hset1, hset2]
    rw [listSum_congr (List.range (k + 1)) _ _ hinner]
    rcases p.finSupp with ⟨Lp, hLp⟩
    let D := dedupList Lp
    have hndD : D.Nodup := nodup_dedupList Lp
    have hsupp_lhs : ∀ m1, (if m1 ≤ m.set v k then p.coeff m1 * q.coeff (m.set v k - m1) else 0) ≠ 0 → m1 ∈ D := by
      intro m1 hm1
      by_cases hle : m1 ≤ m.set v k
      · simp only [hle, ite_true] at hm1
        exact (mem_dedupList _ _).mpr (hLp m1 (fun h0 => hm1 (by rw [h0]; grind)))
      · simp [hle] at hm1
    have hsupp_i : ∀ i, ∀ m1, (if m1 ≤ m.set v k ∧ m1.exp v = i then p.coeff m1 * q.coeff (m.set v k - m1) else 0) ≠ 0 → m1 ∈ D := by
      intro i m1 hm1
      by_cases h : m1 ≤ m.set v k ∧ m1.exp v = i
      · simp only [h] at hm1
        exact (mem_dedupList _ _).mpr (hLp m1 (fun h0 => hm1 (by rw [h0]; grind)))
      · simp [h] at hm1
    rw [finSum_eq_listSum hndD hsupp_lhs]
    have hrhs : listSum (List.range (k + 1)) (fun i => finSum (fun m1 =>
        if m1 ≤ m.set v k ∧ m1.exp v = i then p.coeff m1 * q.coeff (m.set v k - m1) else 0)) =
      listSum (List.range (k + 1)) (fun i => listSum D (fun m1 =>
        if m1 ≤ m.set v k ∧ m1.exp v = i then p.coeff m1 * q.coeff (m.set v k - m1) else 0)) :=
      listSum_congr _ _ _ (fun i _ => finSum_eq_listSum hndD (hsupp_i i))
    rw [hrhs, listSum_comm]
    apply listSum_congr D
    intro m1 _
    by_cases hle : m1 ≤ m.set v k
    · simp only [hle, ite_true, true_and]
      have hle_k : m1.exp v ≤ k := by have := hle v; simpa [Monom.set_exp] using this
      have hmem : m1.exp v ∈ List.range (k + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hle_k)
      rw [listSum_erase_add List.nodup_range hmem]
      simp only [ite_true]
      have hrest : listSum ((List.range (k + 1)).erase (m1.exp v))
          (fun i => if m1.exp v = i then p.coeff m1 * q.coeff (m.set v k - m1) else 0) = 0 := by
        apply listSum_zero
        intro i hi
        have hne : i ≠ m1.exp v := fun heq => by
          subst heq; exact List.nodup_range.not_mem_erase hi
        simp [Ne.symm hne]
      rw [hrest]; grind
    · simp only [hle, ite_false, false_and]
      symm; exact listSum_zero _ _ (fun _ _ => rfl)
  · simp only [hmv, ite_false]
    symm
    apply listSum_zero
    intro i _
    rw [mul_coeff]
    have hcongr : ∀ m1, (if m1 ≤ m then (coeffIn v i p).coeff m1 * (coeffIn v (k - i) q).coeff (m - m1) else 0) = 0 := by
      intro m1
      by_cases hle : m1 ≤ m
      · simp only [hle, ite_true]
        by_cases h1 : m1.exp v = 0
        · have h2 : (m - m1).exp v ≠ 0 := by simp [Monom.sub_exp, h1, hmv]
          simp only [coeffIn_coeff, h2, ite_false]; grind
        · simp only [coeffIn_coeff, h1, ite_false]; grind
      · simp [hle]
    rw [finSum_congr hcongr]
    exact finSum_zero

theorem degInLe_zero (v d : Nat) : degInLe v d (0 : MvPoly R) :=
  fun k _ => coeffIn_zero v k

theorem degInLe_of_isIndepOf {v : Nat} {p : MvPoly R} (hp : isIndepOf v p) (d : Nat) :
    degInLe v d p := by
  intro k hk
  rw [coeffIn_of_isIndepOf hp k]
  have : k ≠ 0 := by omega
  simp [this]

theorem degInLe_mono {v d1 d2 : Nat} {p : MvPoly R} (h : d1 ≤ d2) (hp : degInLe v d1 p) :
    degInLe v d2 p := fun k hk => hp k (by omega)

theorem degInLe_add {v d : Nat} {p q : MvPoly R} (hp : degInLe v d p) (hq : degInLe v d q) :
    degInLe v d (p + q) := by
  intro k hk; rw [coeffIn_add, hp k hk, hq k hk]; grind

theorem degInLe_neg {v d : Nat} {p : MvPoly R} (hp : degInLe v d p) :
    degInLe v d (-p) := by
  intro k hk; rw [coeffIn_neg, hp k hk]; grind

theorem degInLe_sub {v d : Nat} {p q : MvPoly R} (hp : degInLe v d p) (hq : degInLe v d q) :
    degInLe v d (p - q) := degInLe_add hp (degInLe_neg hq)

theorem degInLe_mul {v d1 d2 : Nat} {p q : MvPoly R} (hp : degInLe v d1 p) (hq : degInLe v d2 q) :
    degInLe v (d1 + d2) (p * q) := by
  intro k hk
  rw [coeffIn_mul]
  apply listSum_zero
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  by_cases h1 : d1 < i
  · rw [hp i h1]; grind
  · have h2 : d2 < k - i := by omega
    rw [hq (k - i) h2]; grind

theorem coeffIn_mul_top {v d1 d2 : Nat} {p q : MvPoly R} (hp : degInLe v d1 p) (hq : degInLe v d2 q) :
    coeffIn v (d1 + d2) (p * q) = coeffIn v d1 p * coeffIn v d2 q := by
  rw [coeffIn_mul]
  have hmem : d1 ∈ List.range (d1 + d2 + 1) := List.mem_range.mpr (by omega)
  rw [listSum_erase_add List.nodup_range hmem]
  have hsub : d1 + d2 - d1 = d2 := by omega
  rw [hsub]
  have hrest : listSum ((List.range (d1 + d2 + 1)).erase d1)
      (fun i => coeffIn v i p * coeffIn v (d1 + d2 - i) q) = 0 := by
    apply listSum_zero
    intro i hi
    have hne : i ≠ d1 := fun heq => by subst heq; exact List.nodup_range.not_mem_erase hi
    by_cases h1 : d1 < i
    · rw [hp i h1]; grind
    · have h2 : d2 < d1 + d2 - i := by omega
      rw [hq (d1 + d2 - i) h2]; grind
  rw [hrest]; grind

theorem degInLe_coeffIn {v w m : Nat} (hvw : v ≠ w) (k : Nat) {p : MvPoly R} (hp : degInLe w m p) :
    degInLe w m (coeffIn v k p) := by
  intro j hj
  rw [coeffIn_comm (Ne.symm hvw), hp j hj, coeffIn_zero]

/-! ### Injective variable renaming -/

/-- Rename variables of `p` along an injective function `σ : Nat → Nat`. -/
def rename (σ : Nat → Nat) (_hσ : ∀ i j, σ i = σ j → i = j) (p : MvPoly R) : MvPoly R where
  coeff := fun m =>
    if h : ∃ m0 : Monom, m0.mapVar σ = m then p.coeff (Classical.choose h) else 0
  finSupp := by
    rcases p.finSupp with ⟨L, hL⟩
    refine ⟨L.map (Monom.mapVar σ), fun m hm => ?_⟩
    by_cases hex : ∃ m0 : Monom, m0.mapVar σ = m
    · simp only [hex, dite_true] at hm
      rw [List.mem_map]
      exact ⟨Classical.choose hex, hL _ hm, Classical.choose_spec hex⟩
    · simp [hex] at hm

theorem rename_coeff_mapVar {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j)
    (p : MvPoly R) (m : Monom) :
    (rename σ hσ p).coeff (m.mapVar σ) = p.coeff m := by
  have hex : ∃ m0 : Monom, m0.mapVar σ = m.mapVar σ := ⟨m, rfl⟩
  simp only [rename, hex, dite_true]
  have heq : Classical.choose hex = m := Monom.mapVar_inj hσ (Classical.choose_spec hex)
  rw [heq]

theorem rename_coeff_of_not_mem {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j)
    (p : MvPoly R) (m : Monom) (h : ¬ ∃ m0 : Monom, m0.mapVar σ = m) :
    (rename σ hσ p).coeff m = 0 := by
  simp only [rename, h, dite_false]

theorem rename_zero {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) :
    rename σ hσ (0 : MvPoly R) = 0 := by
  apply ext; intro m; simp only [rename, zero_coeff]; split <;> rfl

theorem rename_C {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (r : R) :
    rename σ hσ (C r) = C r := by
  apply ext; intro m
  by_cases hm : m = 0
  · subst hm
    have h0 : (0 : Monom).mapVar σ = 0 := Monom.mapVar_zero σ
    rw [← h0, rename_coeff_mapVar]; simp [C_coeff, h0]
  · simp only [C_coeff, hm, ite_false]
    by_cases hex : ∃ m0 : Monom, m0.mapVar σ = m
    · rcases hex with ⟨m0, rfl⟩
      rw [rename_coeff_mapVar]
      have hm0 : m0 ≠ 0 := fun h0 => hm (by rw [h0, Monom.mapVar_zero])
      simp [C_coeff, hm0]
    · exact rename_coeff_of_not_mem hσ (C r) m hex

theorem rename_one {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) :
    rename σ hσ (1 : MvPoly R) = 1 := by
  change rename σ hσ (natCast 1) = natCast 1
  exact rename_C hσ _

theorem rename_X {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (v : Nat) :
    rename σ hσ (X v : MvPoly R) = X (σ v) := by
  apply ext; intro m
  by_cases hm : m = Monom.single (σ v) 1
  · subst hm
    rw [← Monom.mapVar_single hσ, rename_coeff_mapVar]
    simp [X_coeff, Monom.mapVar_single hσ]
  · simp only [X_coeff, hm, ite_false]
    by_cases hex : ∃ m0 : Monom, m0.mapVar σ = m
    · rcases hex with ⟨m0, rfl⟩
      rw [rename_coeff_mapVar]
      have hm0 : m0 ≠ Monom.single v 1 := fun h => hm (by rw [h, Monom.mapVar_single hσ])
      simp [X_coeff, hm0]
    · exact rename_coeff_of_not_mem hσ (X v) m hex

theorem rename_add {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (p q : MvPoly R) :
    rename σ hσ (p + q) = rename σ hσ p + rename σ hσ q := by
  apply ext; intro m
  by_cases hex : ∃ m0 : Monom, m0.mapVar σ = m
  · rcases hex with ⟨m0, rfl⟩
    simp only [add_coeff, rename_coeff_mapVar]
  · simp only [add_coeff, rename_coeff_of_not_mem hσ _ m hex]; grind

theorem rename_neg {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (p : MvPoly R) :
    rename σ hσ (-p) = -rename σ hσ p := by
  apply ext; intro m
  by_cases hex : ∃ m0 : Monom, m0.mapVar σ = m
  · rcases hex with ⟨m0, rfl⟩
    simp only [neg_coeff, rename_coeff_mapVar]
  · simp only [neg_coeff, rename_coeff_of_not_mem hσ _ m hex]; grind

theorem rename_sub {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (p q : MvPoly R) :
    rename σ hσ (p - q) = rename σ hσ p - rename σ hσ q := by
  change rename σ hσ (p + -q) = rename σ hσ p + -rename σ hσ q
  rw [rename_add, rename_neg]

theorem rename_mul {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (p q : MvPoly R) :
    rename σ hσ (p * q) = rename σ hσ p * rename σ hσ q := by
  apply ext; intro m
  by_cases hex : ∃ m0 : Monom, m0.mapVar σ = m
  · rcases hex with ⟨m0, rfl⟩
    rw [rename_coeff_mapVar, mul_coeff, mul_coeff]
    apply finSum_bij
      (fun m1 => if m1 ≤ m0 then p.coeff m1 * q.coeff (m0 - m1) else 0)
      (fun m1' => if m1' ≤ m0.mapVar σ then (rename σ hσ p).coeff m1' * (rename σ hσ q).coeff (m0.mapVar σ - m1') else 0)
      (Monom.mapVar σ)
      (fun m1' => if h : ∃ a : Monom, a.mapVar σ = m1' then Classical.choose h else 0)
      (mul_term_finSupp p q m0)
    · intro m1 _
      have h : ∃ a : Monom, a.mapVar σ = m1.mapVar σ := ⟨m1, rfl⟩
      simp only [h, dite_true]
      exact Monom.mapVar_inj hσ (Classical.choose_spec h)
    · intro m1' hm1'
      have hex1 : ∃ a : Monom, a.mapVar σ = m1' := by
        apply Classical.byContradiction; intro hno
        have h0 : (rename σ hσ p).coeff m1' = 0 := rename_coeff_of_not_mem hσ p m1' hno
        by_cases hle : m1' ≤ m0.mapVar σ
        · simp only [hle, ite_true, h0] at hm1'; exact hm1' (by grind)
        · simp [hle] at hm1'
      simp only [hex1, dite_true]
      exact Classical.choose_spec hex1
    · intro m1 hm1
      have hle : m1 ≤ m0 := Classical.byContradiction (fun h => by simp [h] at hm1)
      have hle' : m1.mapVar σ ≤ m0.mapVar σ := fun j => by
        by_cases hj : ∃ i, σ i = j
        · rcases hj with ⟨i, rfl⟩
          simp only [Monom.mapVar_exp_apply hσ]; exact hle i
        · simp [Monom.mapVar_exp_of_not_mem _ j hj]
      have hsub : m0.mapVar σ - m1.mapVar σ = (m0 - m1).mapVar σ := by
        have := Monom.mapVar_add σ m1 (m0 - m1)
        rw [Monom.add_sub_cancel_of_le hle] at this
        rw [this, Monom.add_sub_cancel_left]
      simp only [hle, hle', ite_true, hsub, rename_coeff_mapVar]
    · intro m1' hm1'
      have hle' : m1' ≤ m0.mapVar σ := Classical.byContradiction (fun h => by simp [h] at hm1')
      have hex1 : ∃ a : Monom, a.mapVar σ = m1' := by
        apply Classical.byContradiction; intro hno
        have h0 : (rename σ hσ p).coeff m1' = 0 := rename_coeff_of_not_mem hσ p m1' hno
        simp only [hle', ite_true, h0] at hm1'; exact hm1' (by grind)
      simp only [hex1, dite_true]
      let a := Classical.choose hex1
      have ha : a.mapVar σ = m1' := Classical.choose_spec hex1
      have hle : a ≤ m0 := fun i => by
        have := hle' (σ i)
        rw [← ha, Monom.mapVar_exp_apply hσ, Monom.mapVar_exp_apply hσ] at this
        exact this
      have hsub : m0.mapVar σ - m1' = (m0 - a).mapVar σ := by
        rw [← ha]
        have := Monom.mapVar_add σ a (m0 - a)
        rw [Monom.add_sub_cancel_of_le hle] at this
        rw [this, Monom.add_sub_cancel_left]
      change (if a ≤ m0 then p.coeff a * q.coeff (m0 - a) else 0) = _
      rw [hsub, ← ha, rename_coeff_mapVar, rename_coeff_mapVar]
      simp only [hle, ite_true]
      have hle'' : a.mapVar σ ≤ m0.mapVar σ := by rw [ha]; exact hle'
      simp only [hle'', ite_true]
  · rw [rename_coeff_of_not_mem hσ _ m hex, mul_coeff]
    symm
    have hcongr : ∀ m1', (if m1' ≤ m then (rename σ hσ p).coeff m1' * (rename σ hσ q).coeff (m - m1') else 0) = 0 := by
      intro m1'
      by_cases hle' : m1' ≤ m
      · simp only [hle', ite_true]
        by_cases hex1 : ∃ a : Monom, a.mapVar σ = m1'
        · rcases hex1 with ⟨a, rfl⟩
          by_cases hex2 : ∃ b : Monom, b.mapVar σ = m - a.mapVar σ
          · rcases hex2 with ⟨b, hb⟩
            have : False := hex ⟨a + b, by rw [Monom.mapVar_add σ, hb, Monom.add_sub_cancel_of_le hle']⟩
            exact False.elim this
          · rw [rename_coeff_of_not_mem hσ q _ hex2]; grind
        · rw [rename_coeff_of_not_mem hσ p _ hex1]; grind
      · simp [hle']
    rw [finSum_congr hcongr]
    exact finSum_zero

theorem rename_pow {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (p : MvPoly R) :
    ∀ n : Nat, rename σ hσ (p ^ n) = (rename σ hσ p) ^ n
  | 0 => by rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero, rename_one]
  | n + 1 => by
    rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, rename_mul, rename_pow hσ p n]

theorem rename_coeffIn {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (v k : Nat) (p : MvPoly R) :
    coeffIn (σ v) k (rename σ hσ p) = rename σ hσ (coeffIn v k p) := by
  apply ext; intro m
  simp only [coeffIn_coeff]
  by_cases hmv : m.exp (σ v) = 0
  · simp only [hmv, ite_true]
    by_cases hex : ∃ m0 : Monom, m0.mapVar σ = m
    · rcases hex with ⟨m0, rfl⟩
      have hm0v : m0.exp v = 0 := by
        simpa [Monom.mapVar_exp_apply hσ] using hmv
      have hset : (m0.mapVar σ).set (σ v) k = (m0.set v k).mapVar σ := by
        apply Monom.ext; intro j
        by_cases hj : ∃ i, σ i = j
        · rcases hj with ⟨i, rfl⟩
          simp only [Monom.set_exp, Monom.mapVar_exp_apply hσ]
          by_cases hiv : i = v
          · subst hiv; simp
          · have hne : σ i ≠ σ v := fun h => hiv (hσ _ _ h)
            simp [hiv, hne]
        · have hne : j ≠ σ v := fun h => hj ⟨v, h.symm⟩
          simp [Monom.set_exp, hne, Monom.mapVar_exp_of_not_mem _ j hj]
      rw [hset, rename_coeff_mapVar, rename_coeff_mapVar, coeffIn_coeff]
      simp [hm0v]
    · rw [rename_coeff_of_not_mem hσ _ m hex]
      have hno2 : ¬ ∃ m0 : Monom, m0.mapVar σ = m.set (σ v) k := by
        rintro ⟨m0, hm0⟩
        apply hex
        refine ⟨m0.erase v, ?_⟩
        apply Monom.ext; intro j
        by_cases hj : ∃ i, σ i = j
        · rcases hj with ⟨i, rfl⟩
          rw [Monom.mapVar_exp_apply hσ, Monom.erase_exp]
          have := congrArg (fun x => x.exp (σ i)) hm0
          rw [Monom.mapVar_exp_apply hσ, Monom.set_exp] at this
          by_cases hiv : i = v
          · subst hiv; simp [hmv]
          · have hne : σ i ≠ σ v := fun h => hiv (hσ _ _ h)
            simp [hiv, hne] at this ⊢; exact this
        · rw [Monom.mapVar_exp_of_not_mem _ j hj]
          have := congrArg (fun x => x.exp j) hm0
          have hne : j ≠ σ v := fun h => hj ⟨v, h.symm⟩
          rw [Monom.mapVar_exp_of_not_mem _ j hj, Monom.set_exp] at this
          simp [hne] at this; exact this
      exact rename_coeff_of_not_mem hσ p _ hno2
  · simp only [hmv, ite_false]
    symm
    by_cases hex : ∃ m0 : Monom, m0.mapVar σ = m
    · rcases hex with ⟨m0, rfl⟩
      rw [rename_coeff_mapVar, coeffIn_coeff]
      have hm0v : m0.exp v ≠ 0 := by simpa [Monom.mapVar_exp_apply hσ] using hmv
      simp [hm0v]
    · exact rename_coeff_of_not_mem hσ _ m hex

theorem rename_isIndepOf {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j)
    {p : MvPoly R} {w : Nat} (hw : ∀ i, σ i = w → isIndepOf i p) :
    isIndepOf w (rename σ hσ p) := by
  intro m hm
  by_cases hex : ∃ m0 : Monom, m0.mapVar σ = m
  · rcases hex with ⟨m0, rfl⟩
    rw [rename_coeff_mapVar] at hm
    by_cases hw' : ∃ i, σ i = w
    · rcases hw' with ⟨i, rfl⟩
      rw [Monom.mapVar_exp_apply hσ]
      exact hw i rfl m0 hm
    · exact Monom.mapVar_exp_of_not_mem m0 w hw'
  · exact absurd (rename_coeff_of_not_mem hσ p m hex) hm

theorem rename_congr_on_supp {σ1 σ2 : Nat → Nat}
    (h1 : ∀ i j, σ1 i = σ1 j → i = j) (h2 : ∀ i j, σ2 i = σ2 j → i = j)
    {p : MvPoly R} (hagree : ∀ i, (¬ isIndepOf i p) → σ1 i = σ2 i) :
    rename σ1 h1 p = rename σ2 h2 p := by
  have hmv : ∀ m, p.coeff m ≠ 0 → m.mapVar σ1 = m.mapVar σ2 := by
    intro m hm
    apply Monom.ext; intro j
    by_cases h1j : ∃ i, σ1 i = j
    · rcases h1j with ⟨i, rfl⟩
      rw [Monom.mapVar_exp_apply h1]
      by_cases hexp : m.exp i = 0
      · rw [hexp]
        by_cases h2j : ∃ i', σ2 i' = σ1 i
        · rcases h2j with ⟨i', hi'⟩
          rw [← hi', Monom.mapVar_exp_apply h2]
          by_cases h2exp : m.exp i' = 0
          · exact h2exp.symm
          · exfalso
            have hni : ¬ isIndepOf i' p := fun hind => h2exp (hind m hm)
            have heq : σ1 i' = σ2 i' := hagree i' hni
            have hii' : i' = i := h1 i' i (heq.trans hi')
            subst hii'; exact h2exp hexp
        · exact (Monom.mapVar_exp_of_not_mem m (σ1 i) h2j).symm
      · have hni : ¬ isIndepOf i p := fun hind => hexp (hind m hm)
        have heq : σ1 i = σ2 i := hagree i hni
        rw [heq, Monom.mapVar_exp_apply h2]
    · rw [Monom.mapVar_exp_of_not_mem m j h1j]
      by_cases h2j : ∃ i', σ2 i' = j
      · rcases h2j with ⟨i', rfl⟩
        rw [Monom.mapVar_exp_apply h2]
        by_cases h2exp : m.exp i' = 0
        · exact h2exp.symm
        · exfalso
          have hni : ¬ isIndepOf i' p := fun hind => h2exp (hind m hm)
          exact h1j ⟨i', hagree i' hni⟩
      · exact (Monom.mapVar_exp_of_not_mem m j h2j).symm
  apply ext; intro m
  by_cases hex1 : ∃ m0 : Monom, m0.mapVar σ1 = m
  · rcases hex1 with ⟨m0, rfl⟩
    rw [rename_coeff_mapVar]
    by_cases hp0 : p.coeff m0 = 0
    · rw [hp0]
      by_cases hex2 : ∃ m2 : Monom, m2.mapVar σ2 = m0.mapVar σ1
      · rcases hex2 with ⟨m2, hm2⟩
        rw [← hm2, rename_coeff_mapVar]
        apply Classical.byContradiction; intro hne
        have := hmv m2 (Ne.symm hne)
        rw [← this] at hm2
        have heq := Monom.mapVar_inj h1 hm2
        subst heq; exact hne hp0.symm
      · exact (rename_coeff_of_not_mem h2 p _ hex2).symm
    · rw [hmv m0 hp0, rename_coeff_mapVar]
  · rw [rename_coeff_of_not_mem h1 p m hex1]
    by_cases hex2 : ∃ m2 : Monom, m2.mapVar σ2 = m
    · rcases hex2 with ⟨m2, rfl⟩
      rw [rename_coeff_mapVar]
      apply Classical.byContradiction; intro hne
      exact hex1 ⟨m2, hmv m2 (Ne.symm hne)⟩
    · exact (rename_coeff_of_not_mem h2 p m hex2).symm

theorem rename_comp {σ1 σ2 : Nat → Nat}
    (h1 : ∀ i j, σ1 i = σ1 j → i = j) (h2 : ∀ i j, σ2 i = σ2 j → i = j)
    (p : MvPoly R) :
    rename σ1 h1 (rename σ2 h2 p) = rename (fun i => σ1 (σ2 i)) (fun i j h => h2 i j (h1 _ _ h)) p := by
  have h12 : ∀ i j, σ1 (σ2 i) = σ1 (σ2 j) → i = j := fun i j h => h2 i j (h1 _ _ h)
  have hmv : ∀ m : Monom, (m.mapVar σ2).mapVar σ1 = m.mapVar (fun i => σ1 (σ2 i)) := by
    intro m; apply Monom.ext; intro j
    by_cases hj : ∃ i, σ1 (σ2 i) = j
    · rcases hj with ⟨i, rfl⟩
      rw [Monom.mapVar_exp_apply h1, Monom.mapVar_exp_apply h2, Monom.mapVar_exp_apply h12]
    · rw [Monom.mapVar_exp_of_not_mem m j hj]
      by_cases hj1 : ∃ k, σ1 k = j
      · rcases hj1 with ⟨k, rfl⟩
        rw [Monom.mapVar_exp_apply h1]
        have hno2 : ¬ ∃ i, σ2 i = k := fun ⟨i, hi⟩ => hj ⟨i, congrArg σ1 hi⟩
        exact Monom.mapVar_exp_of_not_mem m k hno2
      · exact Monom.mapVar_exp_of_not_mem _ j hj1
  apply ext; intro m
  by_cases hex : ∃ m0 : Monom, m0.mapVar (fun i => σ1 (σ2 i)) = m
  · rcases hex with ⟨m0, rfl⟩
    rw [← hmv m0, rename_coeff_mapVar, rename_coeff_mapVar, hmv m0, rename_coeff_mapVar]
  · rw [rename_coeff_of_not_mem h12 p m hex]
    by_cases hex1 : ∃ m1 : Monom, m1.mapVar σ1 = m
    · rcases hex1 with ⟨m1, rfl⟩
      rw [rename_coeff_mapVar]
      have hno2 : ¬ ∃ m0 : Monom, m0.mapVar σ2 = m1 := fun ⟨m0, hm0⟩ =>
        hex ⟨m0, by rw [← hmv m0, hm0]⟩
      exact rename_coeff_of_not_mem h2 p m1 hno2
    · exact rename_coeff_of_not_mem h1 _ m hex1

theorem rename_id (p : MvPoly R) : rename id (fun _ _ h => h) p = p := by
  have hmv : ∀ m : Monom, m.mapVar id = m := fun m => Monom.ext (fun i => Monom.mapVar_exp_apply (fun _ _ h => h) m i)
  apply ext; intro m
  have := rename_coeff_mapVar (fun _ _ (h : id _ = id _) => h) p m
  rw [hmv] at this; exact this

/-! ### Single-variable evaluation `evalAt` -/

/-- Evaluate variable `v` of `p` at polynomial `val`. -/
def evalAt (v : Nat) (val : MvPoly R) (p : MvPoly R) : MvPoly R :=
  listSum (List.range (degIn v p + 1)) (fun k => coeffIn v k p * val ^ k)

theorem evalAt_eq_of_degInLe {v d : Nat} {val p : MvPoly R} (h : degInLe v d p) :
    evalAt v val p = listSum (List.range (d + 1)) (fun k => coeffIn v k p * val ^ k) := by
  have hle : degIn v p ≤ d := by
    unfold degIn
    let S := (Classical.choose p.finSupp).filter (fun m => decide (p.coeff m ≠ 0))
    have hS : ∀ x ∈ S, x.exp v ≤ d := fun x hx =>
      (degInLe_iff v d p).mp h x (of_decide_eq_true (List.mem_filter.mp hx).2)
    have aux : ∀ (M : List Monom), (∀ x ∈ M, x.exp v ≤ d) →
        M.foldr (fun m acc => max (m.exp v) acc) 0 ≤ d := by
      intro M
      induction M with
      | nil => intro _; exact Nat.zero_le d
      | cons a M ih =>
        intro hM; simp only [List.foldr]
        exact Nat.max_le.mpr ⟨hM a List.mem_cons_self, ih (fun x hx => hM x (List.mem_cons_of_mem a hx))⟩
    exact aux S hS
  have hrange : ∀ a b, a ≤ b → (∀ k, a ≤ k → coeffIn v k p = 0) →
      listSum (List.range a) (fun k => coeffIn v k p * val ^ k) =
      listSum (List.range b) (fun k => coeffIn v k p * val ^ k) := by
    intro a b hab hzero
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; rfl
    | succ n ih =>
      by_cases han : a = n + 1
      · subst han; rfl
      · rw [List.range_succ, listSum_append, ih (by omega), listSum_cons, listSum_nil]
        rw [hzero n (by omega)]; grind
  unfold evalAt
  apply hrange (degIn v p + 1) (d + 1) (by omega)
  intro k hk
  rw [coeffIn_eq_zero_iff]
  intro m hm
  apply Classical.byContradiction; intro hne
  have hspec := Classical.choose_spec p.finSupp
  have hmem : m ∈ (Classical.choose p.finSupp).filter (fun m => decide (p.coeff m ≠ 0)) :=
    List.mem_filter.mpr ⟨hspec m hne, decide_eq_true hne⟩
  have hge : ∀ (M : List Monom), m ∈ M → m.exp v ≤ M.foldr (fun m acc => max (m.exp v) acc) 0 := by
    intro M
    induction M with
    | nil => intro h; cases h
    | cons a M ih =>
      intro hm'; simp only [List.foldr]
      rcases List.mem_cons.mp hm' with rfl | hm''
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hm'') (Nat.le_max_right _ _)
  have : m.exp v ≤ degIn v p := hge _ hmem
  omega

/-- Evaluating `v` at `X w` when `p` is independent of `w` (or `w = v`) is variable renaming. -/
theorem evalAt_X_of_isIndepOf {v w : Nat} {p : MvPoly R} (hw : v = w ∨ isIndepOf w p) :
    evalAt v (X w) p =
      rename (fun i => if i = v then w else if i = w then v else i)
        (fun i j h => by
          by_cases hi1 : i = v <;> by_cases hi2 : i = w <;>
          by_cases hj1 : j = v <;> by_cases hj2 : j = w <;> simp_all) p := by
  let σ : Nat → Nat := fun i => if i = v then w else if i = w then v else i
  have hσ : ∀ i j, σ i = σ j → i = j := fun i j h => by
    simp only [σ] at h
    by_cases hi1 : i = v <;> by_cases hi2 : i = w <;>
    by_cases hj1 : j = v <;> by_cases hj2 : j = w <;> simp_all
  have X_pow_coeff : ∀ (k : Nat) (m : Monom),
      ((X w : MvPoly R) ^ k).coeff m = if m = Monom.single w k then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro m
      have hs0 : Monom.single w 0 = 0 := Monom.ext (fun i => by simp [Monom.single_exp, Monom.zero_exp])
      rw [Lean.Grind.Semiring.pow_zero, one_coeff, hs0]
    | succ k ih =>
      intro m
      rw [Lean.Grind.Semiring.pow_succ, mul_coeff]
      have hcongr : ∀ m1, (if m1 ≤ m then ((X w : MvPoly R) ^ k).coeff m1 * (X w : MvPoly R).coeff (m - m1) else 0) =
          (if m1 = Monom.single w k ∧ m = Monom.single w (k + 1) then 1 else 0) := by
        intro m1
        rw [ih m1, X_coeff]
        by_cases h1 : m1 = Monom.single w k
        · subst h1
          by_cases hm : m = Monom.single w (k + 1)
          · subst hm
            have hle : Monom.single w k ≤ Monom.single w (k + 1) := fun i => by
              simp only [Monom.single_exp]; by_cases hi : i = w <;> simp [hi]
            have hsub : Monom.single w (k + 1) - Monom.single w k = Monom.single w 1 :=
              Monom.ext (fun i => by simp only [Monom.sub_exp, Monom.single_exp]; by_cases hi : i = w <;> simp [hi])
            simp only [hle, hsub, ite_true]; grind
          · simp only [hm, and_false, ite_false]
            by_cases hle : Monom.single w k ≤ m
            · have hsub : m - Monom.single w k ≠ Monom.single w 1 := by
                intro heq; apply hm
                have := Monom.add_sub_cancel_of_le hle
                rw [heq] at this; rw [← this]
                exact Monom.ext (fun i => by simp only [Monom.add_exp, Monom.single_exp]; by_cases hi : i = w <;> simp [hi])
              simp only [hle, hsub, ite_true, ite_false]; grind
            · simp [hle]
        · simp only [h1, false_and, ite_false]
          by_cases hle : m1 ≤ m <;> simp [hle] <;> grind
      rw [finSum_congr hcongr]
      by_cases hm : m = Monom.single w (k + 1)
      · simp only [hm, and_true, ite_true]; exact finSum_single _ _
      · simp only [hm, and_false, ite_false]; exact finSum_zero
  have term_coeff : ∀ (k : Nat) (m : Monom),
      (coeffIn v k p * (X w : MvPoly R) ^ k).coeff m =
      if m.exp v = (if v = w then k else 0) ∧ m.exp w = k then p.coeff ((m.erase w).set v k) else 0 := by
    intro k m
    rw [mul_coeff]
    have hcongr : ∀ m1, (if m1 ≤ m then (coeffIn v k p).coeff m1 * ((X w : MvPoly R) ^ k).coeff (m - m1) else 0) =
        (if m1 = m - Monom.single w k ∧ Monom.single w k ≤ m ∧ (m - Monom.single w k).exp v = 0 then
          p.coeff ((m - Monom.single w k).set v k) else 0) := by
      intro m1
      rw [X_pow_coeff k (m - m1)]
      by_cases hcond : m1 = m - Monom.single w k ∧ Monom.single w k ≤ m ∧ (m - Monom.single w k).exp v = 0
      · rcases hcond with ⟨rfl, hle_s, hv0⟩
        have hle1 : m - Monom.single w k ≤ m := fun i => Nat.sub_le _ _
        have hsub : m - (m - Monom.single w k) = Monom.single w k :=
          Monom.ext (fun i => Nat.sub_sub_self (hle_s i))
        simp only [hle1, hsub, ite_true, coeffIn_coeff, hv0]; grind
      · simp only [hcond, ite_false]
        by_cases hle1 : m1 ≤ m
        · simp only [hle1, ite_true]
          by_cases hsub : m - m1 = Monom.single w k
          · have hle_s : Monom.single w k ≤ m := by rw [← hsub]; exact fun i => Nat.sub_le _ _
            have hm1 : m1 = m - Monom.single w k := by
              rw [← hsub]
              exact Monom.ext (fun i => (Nat.sub_sub_self (hle1 i)).symm)
            have hvne : (m - Monom.single w k).exp v ≠ 0 := fun hv0 => hcond ⟨hm1, hle_s, hv0⟩
            rw [hm1]; simp only [coeffIn_coeff, hvne, ite_false]; grind
          · simp only [hsub, ite_false]; grind
        · simp [hle1]
    rw [finSum_congr hcongr]
    by_cases h1 : Monom.single w k ≤ m ∧ (m - Monom.single w k).exp v = 0
    · have hsing : finSum (fun m1 => if m1 = m - Monom.single w k ∧ Monom.single w k ≤ m ∧ (m - Monom.single w k).exp v = 0
          then p.coeff ((m - Monom.single w k).set v k) else 0) = p.coeff ((m - Monom.single w k).set v k) := by
        have hcongr2 : ∀ m1, (if m1 = m - Monom.single w k ∧ Monom.single w k ≤ m ∧ (m - Monom.single w k).exp v = 0
            then p.coeff ((m - Monom.single w k).set v k) else 0) =
            (if m1 = m - Monom.single w k then p.coeff ((m - Monom.single w k).set v k) else 0) :=
          fun m1 => by simp [h1.1, h1.2]
        rw [finSum_congr hcongr2]
        exact finSum_single _ _
      rw [hsing]
      have hge_w : k ≤ m.exp w := by have := h1.1 w; simpa [Monom.single_exp] using this
      by_cases heq_w : m.exp w = k
      · have hv_eq : m.exp v = if v = w then k else 0 := by
          have := h1.2; simp only [Monom.sub_exp, Monom.single_exp] at this
          by_cases hvw : v = w
          · subst hvw; simp [heq_w]
          · simp only [hvw, ite_false, Nat.sub_zero] at this ⊢; exact this
        have hset_eq : (m - Monom.single w k).set v k = (m.erase w).set v k := Monom.ext (fun i => by
          simp only [Monom.set_exp, Monom.sub_exp, Monom.single_exp, Monom.erase_exp]
          by_cases hiv : i = v
          · simp [hiv]
          · by_cases hiw : i = w
            · subst hiw; simp [hiv, heq_w]
            · simp [hiv, hiw])
        simp [hv_eq, heq_w, hset_eq]
      · simp only [heq_w, and_false, ite_false]
        rcases hw with rfl | hind
        · exfalso
          have := h1.2; simp [Monom.sub_exp, Monom.single_exp] at this; omega
        · apply Classical.byContradiction; intro hne
          have := hind _ hne
          simp only [Monom.set_exp, Monom.sub_exp, Monom.single_exp] at this
          by_cases hvw : w = v
          · subst hvw; simp at this; have := h1.2; simp [Monom.sub_exp, Monom.single_exp] at this; omega
          · simp [hvw] at this; omega
    · have hcongr3 : ∀ m1, (if m1 = m - Monom.single w k ∧ Monom.single w k ≤ m ∧ (m - Monom.single w k).exp v = 0
          then p.coeff ((m - Monom.single w k).set v k) else 0) = 0 := by
        intro m1
        have : ¬ (m1 = m - Monom.single w k ∧ Monom.single w k ≤ m ∧ (m - Monom.single w k).exp v = 0) :=
          fun ⟨_, ha, hb⟩ => h1 ⟨ha, hb⟩
        simp [this]
      rw [finSum_congr hcongr3, finSum_zero]
      symm
      by_cases hcond : m.exp v = (if v = w then k else 0) ∧ m.exp w = k
      · exfalso; apply h1
        refine ⟨fun i => by
          simp only [Monom.single_exp]
          by_cases hi : i = w
          · subst hi; simp [hcond.2]
          · simp [hi], ?_⟩
        simp only [Monom.sub_exp, Monom.single_exp]
        by_cases hvw : v = w
        · subst hvw; simp [hcond.2]
        · simp [hvw, hcond.1]
      · simp [hcond]
  apply ext; intro m
  have hdeg : degInLe v (max (degIn v p) (m.exp w)) p := by
    intro k hk
    rw [coeffIn_eq_zero_iff]
    intro m0 hm0
    apply Classical.byContradiction; intro hne
    have hspec := Classical.choose_spec p.finSupp
    have hmem : m0 ∈ (Classical.choose p.finSupp).filter (fun m => decide (p.coeff m ≠ 0)) :=
      List.mem_filter.mpr ⟨hspec m0 hne, decide_eq_true hne⟩
    have hge : ∀ (M : List Monom), m0 ∈ M → m0.exp v ≤ M.foldr (fun m acc => max (m.exp v) acc) 0 := by
      intro M
      induction M with
      | nil => intro h; cases h
      | cons a M ih =>
        intro hm'; simp only [List.foldr]
        rcases List.mem_cons.mp hm' with rfl | hm''
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hm'') (Nat.le_max_right _ _)
    have : m0.exp v ≤ degIn v p := hge _ hmem
    omega
  rw [evalAt_eq_of_degInLe hdeg, listSum_coeff]
  have hmem : m.exp w ∈ List.range (max (degIn v p) (m.exp w) + 1) :=
    List.mem_range.mpr (by omega)
  rw [listSum_erase_add List.nodup_range hmem]
  have hrest : listSum ((List.range (max (degIn v p) (m.exp w) + 1)).erase (m.exp w))
      (fun k => (coeffIn v k p * (X w : MvPoly R) ^ k).coeff m) = 0 := by
    apply listSum_zero; intro k hk
    have hne : k ≠ m.exp w := fun heq => by subst heq; exact List.nodup_range.not_mem_erase hk
    rw [term_coeff]; simp [Ne.symm hne]
  rw [hrest, term_coeff]
  have hadd0 : (if m.exp v = (if v = w then m.exp w else 0) ∧ m.exp w = m.exp w
      then p.coeff ((m.erase w).set v (m.exp w)) else 0) + 0 =
      (if m.exp v = (if v = w then m.exp w else 0)
      then p.coeff ((m.erase w).set v (m.exp w)) else 0) := by simp; grind
  rw [hadd0]
  have hσ_inv : ∀ i, σ (σ i) = i := fun i => by
    simp only [σ]
    by_cases h1 : i = v <;> by_cases h2 : i = w <;> simp_all
  have hmap_eq : (m.mapVar σ).mapVar σ = m := by
    apply Monom.ext; intro i
    have := Monom.mapVar_exp_apply hσ (m.mapVar σ) (σ i)
    rw [hσ_inv i, Monom.mapVar_exp_apply hσ] at this
    exact this
  have hren : (rename σ hσ p).coeff m = p.coeff (m.mapVar σ) := by
    have h := rename_coeff_mapVar hσ p (m.mapVar σ)
    rw [hmap_eq] at h
    exact h
  change _ = (rename σ hσ p).coeff m
  rw [hren]
  by_cases hvw : v = w
  · subst hvw
    simp only [ite_true]
    have hσid : ∀ i, σ i = i := fun i => by simp only [σ]; by_cases h : i = v <;> simp [h]
    have h1 : (m.erase v).set v (m.exp v) = m := by rw [Monom.set_erase, Monom.set_self]
    have h2 : m.mapVar σ = m := Monom.ext (fun i => by
      have := Monom.mapVar_exp_apply hσ m i
      rw [hσid] at this; exact this)
    rw [h1, h2]
  · simp only [hvw, ite_false]
    have hind : isIndepOf w p := hw.resolve_left hvw
    by_cases hmv : m.exp v = 0
    · simp only [hmv, ite_true]
      congr 1
      apply Monom.ext; intro i
      have hmi := Monom.mapVar_exp_apply hσ m (σ i)
      rw [hσ_inv i] at hmi
      rw [hmi]
      simp only [Monom.set_exp, Monom.erase_exp, σ]
      by_cases hiv : i = v
      · subst hiv; simp
      · by_cases hiw : i = w
        · subst hiw; simp [hiv, hmv]
        · simp [hiv, hiw]
    · simp only [hmv, ite_false]
      symm
      apply Classical.byContradiction; intro hne
      have hw0 := hind (m.mapVar σ) hne
      have hmw : (m.mapVar σ).exp w = m.exp v := by
        have := Monom.mapVar_exp_apply hσ m (σ w)
        rw [hσ_inv w] at this
        have hσw : σ w = v := by simp [σ, Ne.symm hvw]
        rw [hσw] at this
        exact this
      rw [hmw] at hw0
      exact hmv hw0

end CommRingSection

section DomainSection

/-- If `R` is an integral domain, then `MvPoly R` is an integral domain. -/
instance {R : Type} [IsDomain R] : IsDomain (MvPoly R) where
  one_ne_zero := by
    intro h
    have := congrArg (fun p : MvPoly R => p.coeff 0) h
    simp [one_coeff, zero_coeff] at this
    exact IsDomain.one_ne_zero this
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro p q hpq
    apply Classical.byContradiction
    intro hneither
    have hp : p ≠ 0 := fun h => hneither (Or.inl h)
    have hq : q ≠ 0 := fun h => hneither (Or.inr h)
    have hex_max : ∀ (f : MvPoly R), f ≠ 0 → ∃ mf, f.coeff mf ≠ 0 ∧ ∀ m, f.coeff m ≠ 0 → m = mf ∨ Monom.lt m mf := by
      intro f hf
      rcases f.finSupp with ⟨L, hL⟩
      let S := L.filter (fun m => decide (f.coeff m ≠ 0))
      have hSne : S ≠ [] := by
        intro hnil
        apply hf; apply ext; intro m
        rw [zero_coeff]
        apply Classical.byContradiction; intro hne
        have hmem : m ∈ S := List.mem_filter.mpr ⟨hL m hne, decide_eq_true hne⟩
        rw [hnil] at hmem; cases hmem
      rcases Monom.exists_max_of_nonempty S hSne with ⟨mf, hmf, hmax⟩
      have hmf_ne : f.coeff mf ≠ 0 := of_decide_eq_true (List.mem_filter.mp hmf).2
      refine ⟨mf, hmf_ne, fun m hm => hmax m (List.mem_filter.mpr ⟨hL m hm, decide_eq_true hm⟩)⟩
    rcases hex_max p hp with ⟨mp, hmp_ne, hmp_max⟩
    rcases hex_max q hq with ⟨mq, hmq_ne, hmq_max⟩
    have hcoeff : (p * q).coeff (mp + mq) = p.coeff mp * q.coeff mq := by
      rw [mul_coeff]
      have hcongr : ∀ m1, (if m1 ≤ mp + mq then p.coeff m1 * q.coeff (mp + mq - m1) else 0) =
          (if m1 = mp then p.coeff mp * q.coeff mq else 0) := by
        intro m1
        by_cases hm1 : m1 = mp
        · subst hm1
          simp [Monom.le_add_left, Monom.add_sub_cancel_left]
        · simp only [hm1, ite_false]
          by_cases hle : m1 ≤ mp + mq
          · simp only [hle, ite_true]
            by_cases hp1 : p.coeff m1 = 0
            · rw [hp1]; grind
            · by_cases hq2 : q.coeff (mp + mq - m1) = 0
              · rw [hq2]; grind
              · exfalso
                have hlt1 : Monom.lt m1 mp := (hmp_max m1 hp1).resolve_left hm1
                rcases hmq_max (mp + mq - m1) hq2 with heq2 | hlt2
                · have hsum : m1 + mq = mp + mq := by
                    calc m1 + mq = m1 + (mp + mq - m1) := by rw [heq2]
                         _       = mp + mq             := Monom.add_sub_cancel_of_le hle
                  have hlt : Monom.lt (m1 + mq) (mp + mq) := Monom.lt_add_right hlt1 mq
                  rw [hsum] at hlt
                  exact Monom.lt_irrefl _ hlt
                · have h1 : Monom.lt (m1 + (mp + mq - m1)) (mp + (mp + mq - m1)) :=
                    Monom.lt_add_right hlt1 _
                  have h2 : Monom.lt (mp + (mp + mq - m1)) (mp + mq) :=
                    Monom.lt_add_left mp hlt2
                  have hlt := Monom.lt_trans h1 h2
                  rw [Monom.add_sub_cancel_of_le hle] at hlt
                  exact Monom.lt_irrefl _ hlt
          · simp [hle]
      rw [finSum_congr hcongr, finSum_single]
    have hzero : (p * q).coeff (mp + mq) = 0 := by rw [hpq, zero_coeff]
    rw [hcoeff] at hzero
    exact IsDomain.mul_ne_zero hmp_ne hmq_ne hzero

end DomainSection

end MvPoly
end Semaev
end
