/-!
# Core Algebraic Structures for Semaev's Degree Wall

Zero-dependency algebraic foundation built directly on Lean 4's core
`Lean.Grind.CommRing` typeclass so that the built-in `grind` commutative-ring
decision procedure is available everywhere with zero external dependencies.
-/

namespace Semaev

/-- An integral domain: a nontrivial commutative ring with no zero divisors. -/
class IsDomain (R : Type) extends Lean.Grind.CommRing R where
  one_ne_zero : (1 : R) ≠ 0
  eq_zero_or_eq_zero_of_mul_eq_zero : ∀ {a b : R}, a * b = 0 → a = 0 ∨ b = 0

namespace IsDomain

variable {R : Type} [IsDomain R]

theorem mul_ne_zero {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem pow_ne_zero {a : R} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by
    rw [Lean.Grind.Semiring.pow_zero]
    exact one_ne_zero
  | n + 1 => by
    rw [Lean.Grind.Semiring.pow_succ]
    exact mul_ne_zero (pow_ne_zero ha n) ha

theorem mul_left_cancel₀ {c a b : R} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h0 : c * (a - b) = 0 := by grind
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with h1 | h2
  · exact absurd h1 hc
  · grind

theorem mul_right_cancel₀ {c a b : R} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h' : c * a = c * b := by grind
  exact mul_left_cancel₀ hc h'

end IsDomain

/-- Standard `Int` is an integral domain. -/
instance : IsDomain Int where
  one_ne_zero := by decide
  eq_zero_or_eq_zero_of_mul_eq_zero := Int.mul_eq_zero.mp

/-- Sum of a function over a list in any `Lean.Grind.CommRing`. -/
def listSum {α R : Type} [Lean.Grind.CommRing R] (L : List α) (f : α → R) : R :=
  L.foldr (fun x acc => f x + acc) 0

theorem listSum_nil {α R : Type} [Lean.Grind.CommRing R] (f : α → R) :
    listSum [] f = 0 := rfl

theorem listSum_cons {α R : Type} [Lean.Grind.CommRing R] (a : α) (L : List α) (f : α → R) :
    listSum (a :: L) f = f a + listSum L f := rfl

theorem listSum_append {α R : Type} [Lean.Grind.CommRing R] (L1 L2 : List α) (f : α → R) :
    listSum (L1 ++ L2) f = listSum L1 f + listSum L2 f := by
  induction L1 with
  | nil => simp [listSum]; grind
  | cons a L1 ih => simp [listSum_cons, ih]; grind

theorem listSum_add {α R : Type} [Lean.Grind.CommRing R] (L : List α) (f g : α → R) :
    listSum L (fun x => f x + g x) = listSum L f + listSum L g := by
  induction L with
  | nil => simp [listSum]; grind
  | cons a L ih => simp [listSum_cons, ih]; grind

theorem listSum_neg {α R : Type} [Lean.Grind.CommRing R] (L : List α) (f : α → R) :
    listSum L (fun x => -f x) = -listSum L f := by
  induction L with
  | nil => simp [listSum]; grind
  | cons a L ih => simp [listSum_cons, ih]; grind

theorem listSum_mul_left {α R : Type} [Lean.Grind.CommRing R] (c : R) (L : List α) (f : α → R) :
    listSum L (fun x => c * f x) = c * listSum L f := by
  induction L with
  | nil => simp [listSum]; grind
  | cons a L ih => simp [listSum_cons, ih]; grind

theorem listSum_mul_right {α R : Type} [Lean.Grind.CommRing R] (c : R) (L : List α) (f : α → R) :
    listSum L (fun x => f x * c) = listSum L f * c := by
  induction L with
  | nil => simp [listSum]; grind
  | cons a L ih => simp [listSum_cons, ih]; grind

theorem listSum_zero {α R : Type} [Lean.Grind.CommRing R] (L : List α) (f : α → R)
    (hf : ∀ x ∈ L, f x = 0) : listSum L f = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [listSum_cons, hf a (List.mem_cons_self), ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    grind

theorem listSum_congr {α R : Type} [Lean.Grind.CommRing R] (L : List α) (f g : α → R)
    (h : ∀ x ∈ L, f x = g x) : listSum L f = listSum L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [listSum_cons, listSum_cons, h a (List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSum_map {α β R : Type} [Lean.Grind.CommRing R] (L : List α) (g : α → β) (f : β → R) :
    listSum (L.map g) f = listSum L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [listSum_cons, ih]

theorem listSum_comm {α β R : Type} [Lean.Grind.CommRing R] (L1 : List α) (L2 : List β)
    (f : α → β → R) :
    listSum L1 (fun x => listSum L2 (fun y => f x y)) =
    listSum L2 (fun y => listSum L1 (fun x => f x y)) := by
  induction L1 with
  | nil =>
    simp [listSum_nil]
    symm
    exact listSum_zero L2 _ (fun _ _ => rfl)
  | cons a L1 ih =>
    simp [listSum_cons, ih, listSum_add]

private theorem nodup_map_of_inj_on {α β : Type} {L : List α} {e : α → β}
    (hnd : L.Nodup) (hinj : ∀ a1 ∈ L, ∀ a2 ∈ L, e a1 = e a2 → a1 = a2) :
    (L.map e).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, heb⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self heb
    subst hab
    exact hnd.1 hb

/-- Deduplicate a list using classical decidability, preserving membership. -/
noncomputable def dedupList {α : Type} : List α → List α
  | [] => []
  | a :: L =>
    let _ := Classical.propDecidable
    if a ∈ L then dedupList L else a :: dedupList L

theorem mem_dedupList {α : Type} (L : List α) (x : α) : x ∈ dedupList L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedupList]
  | cons a L ih =>
    simp only [dedupList]
    split
    · rename_i h
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact hx'
    · simp [ih]

theorem nodup_dedupList {α : Type} (L : List α) : (dedupList L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    simp only [dedupList]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun ha => h ((mem_dedupList L a).mp ha), ih⟩

/-- Removing an element from a Nodup list splits its `listSum`. -/
theorem listSum_erase_add {α R : Type} [Lean.Grind.CommRing R] [DecidableEq α]
    {L : List α} (hnd : L.Nodup) {a : α} (ha : a ∈ L) (f : α → R) :
    listSum L f = f a + listSum (L.erase a) f := by
  induction L with
  | nil => cases ha
  | cons x L ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, listSum_cons]
    · have ha' : a ∈ L := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      rw [List.erase_cons_tail (by simp [hxa]), listSum_cons, listSum_cons, ih hnd.2 ha']
      grind

/-- Two Nodup lists that cover the support of `f` have the same `listSum`. -/
theorem listSum_eq_of_supp {α R : Type} [Lean.Grind.CommRing R] (f : α → R)
    {L1 L2 : List α} (h1 : L1.Nodup) (h2 : L2.Nodup)
    (hs1 : ∀ x, f x ≠ 0 → x ∈ L1) (hs2 : ∀ x, f x ≠ 0 → x ∈ L2) :
    listSum L1 f = listSum L2 f := by
  letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  induction L1 generalizing L2 f with
  | nil =>
    rw [listSum_nil]
    symm
    exact listSum_zero L2 f (fun x _ =>
      Classical.byContradiction (fun hne => absurd (hs1 x hne) (by simp)))
  | cons a L1 ih =>
    rw [List.nodup_cons] at h1
    by_cases hfa : f a = 0
    · rw [listSum_cons, hfa]
      have hsub : ∀ x, f x ≠ 0 → x ∈ L1 := by
        intro x hx
        rcases List.mem_cons.mp (hs1 x hx) with rfl | hmem
        · exact absurd hfa hx
        · exact hmem
      have := ih f h1.2 h2 hsub hs2
      grind
    · have ha2 : a ∈ L2 := hs2 a hfa
      rw [listSum_cons, listSum_erase_add h2 ha2]
      congr 1
      have hnd2' : (L2.erase a).Nodup := h2.erase a
      let g : α → R := fun x => if x = a then 0 else f x
      have hL1 : listSum L1 f = listSum L1 g :=
        listSum_congr L1 f g (fun x hx => by
          simp only [g]
          split
          · subst_vars; exact absurd hx h1.1
          · rfl)
      have hL2 : listSum (L2.erase a) f = listSum (L2.erase a) g :=
        listSum_congr (L2.erase a) f g (fun x hx => by
          simp only [g]
          split
          · subst_vars; exact absurd hx (h2.not_mem_erase)
          · rfl)
      rw [hL1, hL2]
      apply ih g h1.2 hnd2'
      · intro x hxg
        have hxa : x ≠ a := by intro h; subst h; simp [g] at hxg
        have hfx : f x ≠ 0 := by simpa [g, hxa] using hxg
        exact (List.mem_cons.mp (hs1 x hfx)).resolve_left hxa
      · intro x hxg
        have hxa : x ≠ a := by intro h; subst h; simp [g] at hxg
        have hfx : f x ≠ 0 := by simpa [g, hxa] using hxg
        exact (List.mem_erase_of_ne hxa).mpr (hs2 x hfx)

/-- Finite support predicate for a function `f : α → R`. -/
def HasFinSupp {α R : Type} [OfNat R 0] (f : α → R) : Prop :=
  ∃ L : List α, ∀ x, f x ≠ 0 → x ∈ L

/-- Canonical finite sum of a finitely supported function into a `Lean.Grind.CommRing`. -/
noncomputable def finSum {α R : Type} [Lean.Grind.CommRing R] (f : α → R) : R :=
  let _ := Classical.propDecidable
  if h : HasFinSupp f then
    listSum (dedupList (Classical.choose h)) f
  else 0

theorem finSum_eq_listSum {α R : Type} [Lean.Grind.CommRing R]
    {f : α → R} {L : List α} (hnd : L.Nodup) (hs : ∀ x, f x ≠ 0 → x ∈ L) :
    finSum f = listSum L f := by
  have hfs : HasFinSupp f := ⟨L, hs⟩
  unfold finSum
  simp only [hfs, dite_true]
  exact listSum_eq_of_supp f
    (nodup_dedupList _) hnd
    (fun x hx => (mem_dedupList _ x).mpr (Classical.choose_spec hfs x hx))
    hs

theorem finSum_zero {α R : Type} [Lean.Grind.CommRing R] :
    finSum (fun _ : α => (0 : R)) = 0 := by
  rw [finSum_eq_listSum List.nodup_nil (fun _ h => absurd rfl h)]
  rfl

theorem finSum_congr {α R : Type} [Lean.Grind.CommRing R] {f g : α → R} (h : ∀ x, f x = g x) :
    finSum f = finSum g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem finSum_add {α R : Type} [Lean.Grind.CommRing R] {f g : α → R}
    (hf : HasFinSupp f) (hg : HasFinSupp g) :
    finSum (fun x => f x + g x) = finSum f + finSum g := by
  rcases hf with ⟨L1, hL1⟩
  rcases hg with ⟨L2, hL2⟩
  let L := dedupList (L1 ++ L2)
  have hnd : L.Nodup := nodup_dedupList _
  have hc1 : ∀ x, f x ≠ 0 → x ∈ L := fun x hx =>
    (mem_dedupList _ x).mpr (List.mem_append_left _ (hL1 x hx))
  have hc2 : ∀ x, g x ≠ 0 → x ∈ L := fun x hx =>
    (mem_dedupList _ x).mpr (List.mem_append_right _ (hL2 x hx))
  have hc12 : ∀ x, f x + g x ≠ 0 → x ∈ L := by
    intro x hx
    by_cases hfx : f x = 0
    · apply hc2; intro hgx; apply hx; rw [hfx, hgx]; grind
    · exact hc1 x hfx
  rw [finSum_eq_listSum hnd hc12, finSum_eq_listSum hnd hc1, finSum_eq_listSum hnd hc2, listSum_add]

theorem finSum_mul_left {α R : Type} [Lean.Grind.CommRing R] (c : R) {f : α → R}
    (hf : HasFinSupp f) :
    finSum (fun x => c * f x) = c * finSum f := by
  rcases hf with ⟨L0, hL0⟩
  let L := dedupList L0
  have hnd : L.Nodup := nodup_dedupList _
  have hc : ∀ x, f x ≠ 0 → x ∈ L := fun x hx => (mem_dedupList _ x).mpr (hL0 x hx)
  have hcm : ∀ x, c * f x ≠ 0 → x ∈ L := fun x hx =>
    hc x (fun hfx => hx (by rw [hfx]; grind))
  rw [finSum_eq_listSum hnd hcm, finSum_eq_listSum hnd hc, listSum_mul_left]

theorem finSum_mul_right {α R : Type} [Lean.Grind.CommRing R] (c : R) {f : α → R}
    (hf : HasFinSupp f) :
    finSum (fun x => f x * c) = finSum f * c := by
  rcases hf with ⟨L0, hL0⟩
  let L := dedupList L0
  have hnd : L.Nodup := nodup_dedupList _
  have hc : ∀ x, f x ≠ 0 → x ∈ L := fun x hx => (mem_dedupList _ x).mpr (hL0 x hx)
  have hcm : ∀ x, f x * c ≠ 0 → x ∈ L := fun x hx =>
    hc x (fun hfx => hx (by rw [hfx]; grind))
  rw [finSum_eq_listSum hnd hcm, finSum_eq_listSum hnd hc, listSum_mul_right]

theorem finSum_single {α R : Type} [Lean.Grind.CommRing R] (a : α) (v : R) :
    finSum (fun x => let _ := Classical.propDecidable; if x = a then v else 0) = v := by
  have hnd : [a].Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  rw [finSum_eq_listSum hnd]
  · simp [listSum_cons, listSum_nil]; grind
  · intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hxa] at hx

theorem finSum_bij {α β R : Type} [Lean.Grind.CommRing R]
    (f : α → R) (g : β → R) (e : α → β) (eInv : β → α)
    (hf : HasFinSupp f)
    (h_left : ∀ a, f a ≠ 0 → eInv (e a) = a)
    (h_right : ∀ b, g b ≠ 0 → e (eInv b) = b)
    (h_eq : ∀ a, f a ≠ 0 → f a = g (e a))
    (h_eq' : ∀ b, g b ≠ 0 → f (eInv b) = g b) :
    finSum f = finSum g := by
  letI := Classical.propDecidable
  rcases hf with ⟨L0, hL0⟩
  let L := (dedupList L0).filter (fun a => decide (f a ≠ 0))
  have hndL : L.Nodup := (nodup_dedupList L0).filter _
  have hsuppL : ∀ a, f a ≠ 0 → a ∈ L := by
    intro a ha
    simp only [L, List.mem_filter, decide_eq_true_eq]
    exact ⟨(mem_dedupList _ a).mpr (hL0 a ha), ha⟩
  have hinj : ∀ a1 ∈ L, ∀ a2 ∈ L, e a1 = e a2 → a1 = a2 := by
    intro a1 h1 a2 h2 heq
    have hf1 : f a1 ≠ 0 := by simp [L] at h1; exact h1.2
    have hf2 : f a2 ≠ 0 := by simp [L] at h2; exact h2.2
    calc a1 = eInv (e a1) := (h_left a1 hf1).symm
         _  = eInv (e a2) := by rw [heq]
         _  = a2          := h_left a2 hf2
  have hndMap : (L.map e).Nodup := nodup_map_of_inj_on hndL hinj
  have hsuppMap : ∀ b, g b ≠ 0 → b ∈ L.map e := by
    intro b hb
    rw [List.mem_map]
    refine ⟨eInv b, ?_, h_right b hb⟩
    apply hsuppL
    rw [h_eq' b hb]
    exact hb
  rw [finSum_eq_listSum hndL hsuppL, finSum_eq_listSum hndMap hsuppMap, listSum_map]
  apply listSum_congr L
  intro a ha
  have hfa : f a ≠ 0 := by simp [L] at ha; exact ha.2
  exact h_eq a hfa

theorem finSum_comm {α β R : Type} [Lean.Grind.CommRing R] (f : α → β → R)
    (L1 : List α) (L2 : List β)
    (h1 : ∀ a b, f a b ≠ 0 → a ∈ L1)
    (h2 : ∀ a b, f a b ≠ 0 → b ∈ L2) :
    finSum (fun a => finSum (fun b => f a b)) =
    finSum (fun b => finSum (fun a => f a b)) := by
  let D1 := dedupList L1
  let D2 := dedupList L2
  have hnd1 : D1.Nodup := nodup_dedupList L1
  have hnd2 : D2.Nodup := nodup_dedupList L2
  have hs_inner1 : ∀ a, finSum (fun b => f a b) = listSum D2 (fun b => f a b) :=
    fun a => finSum_eq_listSum hnd2 (fun b hb => (mem_dedupList _ b).mpr (h2 a b hb))
  have hs_inner2 : ∀ b, finSum (fun a => f a b) = listSum D1 (fun a => f a b) :=
    fun b => finSum_eq_listSum hnd1 (fun a ha => (mem_dedupList _ a).mpr (h1 a b ha))
  have houter1 : ∀ a, finSum (fun b => f a b) ≠ 0 → a ∈ D1 := by
    intro a ha
    rw [hs_inner1] at ha
    exact Classical.byContradiction (fun hnot => ha (listSum_zero D2 _ (fun b _ =>
      Classical.byContradiction (fun hne => hnot ((mem_dedupList _ a).mpr (h1 a b hne))))))
  have houter2 : ∀ b, finSum (fun a => f a b) ≠ 0 → b ∈ D2 := by
    intro b hb
    rw [hs_inner2] at hb
    exact Classical.byContradiction (fun hnot => hb (listSum_zero D1 _ (fun a _ =>
      Classical.byContradiction (fun hne => hnot ((mem_dedupList _ b).mpr (h2 a b hne))))))
  rw [finSum_eq_listSum hnd1 houter1, finSum_eq_listSum hnd2 houter2]
  simp only [hs_inner1, hs_inner2]
  exact listSum_comm D1 D2 f

end Semaev
