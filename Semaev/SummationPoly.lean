import Semaev.Resultant

/-!
# Semaev's Summation Polynomials and Exact Per-Variable Degree Wall

We formalize Semaev's summation polynomials `S_n` (Semaev 2004, *"Summation polynomials and the
discrete logarithm problem on elliptic curves"*) for a short Weierstrass elliptic curve
`E : y² = x³ + A x + B` over an arbitrary integral domain `R`:

* `S₂(X₀, X₁) = X₀ - X₁`
* `S₃(X₀, X₁, X₂) = (X₀ - X₁)² X₂² - 2 ((X₀ + X₁)(X₀ X₁ + A) + 2 B) X₂ + ((X₀ X₁ - A)² - 4 B (X₀ + X₁))`
* For `n ≥ 3`:
  `S_{n+1}(X₀, …, X_n) = Res_U(S_n(X₀, …, X_{n-2}, U), S₃(X_{n-1}, X_n, U))`
  using the exact `(2^(n-2) + 2) × (2^(n-2) + 2)` Sylvester matrix determinant (`quadRes`).

## Main Theorems

* `S2_antisymm`, `S3_swap01`, `S3_swap02`, `S3_swap12` — exact symmetries of `S₂` and `S₃`.
* `S_degInLe_and_topCoeff` — for all `n ≥ 3` and all `i < n`,
  `deg_{X_i}(S_n) ≤ 2^(n-2)` and `[X_i^(2^(n-2))] S_n = (S_{n-1}(X₀, …, X̂_i, …, X_{n-1}))²`.
* `S_hasDegIn` & `S_degIn_eq` — **Exact Semaev Degree Wall**:
  for every `n ≥ 3` and every variable `i < n`, `deg_{X_i}(S_n) = 2^(n - 2)`.
* `S3_degIn_eq`, `S4_degIn_eq`, `S5_degIn_eq` — concrete corollaries matching `semaev.py`.
-/

namespace Semaev

open MvPoly

/-- Involution swapping variables `a` and `b`. -/
def swapVar (a b t : Nat) : Nat :=
  if t = a then b else if t = b then a else t

theorem swapVar_inj (a b : Nat) : ∀ i j, swapVar a b i = swapVar a b j → i = j := by
  intro i j h
  unfold swapVar at h
  by_cases hi1 : i = a <;> by_cases hi2 : i = b <;>
  by_cases hj1 : j = a <;> by_cases hj2 : j = b <;> simp_all

/-- Strictly increasing omission map `{0, …, n-2} ↪ {0, …, n-1} \ {i}`. -/
def omitIdx (i t : Nat) : Nat :=
  if t < i then t else t + 1

theorem omitIdx_inj (i : Nat) : ∀ a b, omitIdx i a = omitIdx i b → a = b := by
  intro a b h
  unfold omitIdx at h
  by_cases ha : a < i <;> by_cases hb : b < i <;> simp_all <;> omega

section Definitions

variable {R : Type} [Lean.Grind.CommRing R]

/-- Semaev's 2nd summation polynomial: `S₂(X_i, X_j) = X_i - X_j`. -/
noncomputable def S2 (i j : Nat) : MvPoly R :=
  X i - X j

/-- Semaev's 3rd summation polynomial for `E : y² = x³ + A x + B`:
    `S₃(X_i, X_j, X_k) = (X_i - X_j)² X_k² - 2 ((X_i + X_j)(X_i X_j + A) + 2 B) X_k + ((X_i X_j - A)² - 4 B (X_i + X_j))`. -/
noncomputable def S3 (A B : R) (i j k : Nat) : MvPoly R :=
  (X i - X j) ^ 2 * (X k) ^ 2
  - 2 * ((X i + X j) * (X i * X j + C A) + 2 * C B) * X k
  + ((X i * X j - C A) ^ 2 - 4 * C B * (X i + X j))

/-- Semaev's `n`-th summation polynomial `S_n(X₀, …, X_{n-1})` for `E : y² = x³ + A x + B`,
    defined via Semaev's exact resultant recursion:
    * `S₂ = X₀ - X₁`
    * `S₃ = S₃(X₀, X₁, X₂)`
    * `S_{n+1} = Res_{X_{n+1}}(S_n(X₀, …, X_{n-2}, X_{n+1}), S₃(X_{n-1}, X_n, X_{n+1}))` for `n ≥ 3`. -/
noncomputable def S (A B : R) : Nat → MvPoly R
  | 0 => 0
  | 1 => 0
  | 2 => S2 0 1
  | 3 => S3 A B 0 1 2
  | n + 1 =>
    let U := n + 1
    let f := rename (swapVar (n - 1) U) (swapVar_inj (n - 1) U) (S A B n)
    let g := S3 A B (n - 1) n U
    quadRes U (2 ^ (n - 2)) f g

theorem S_two (A B : R) : S A B 2 = S2 0 1 := rfl
theorem S_three (A B : R) : S A B 3 = S3 A B 0 1 2 := rfl

theorem S_succ (A B : R) (n : Nat) (hn : 3 ≤ n) :
    S A B (n + 1) =
      quadRes (n + 1) (2 ^ (n - 2))
        (rename (swapVar (n - 1) (n + 1)) (swapVar_inj (n - 1) (n + 1)) (S A B n))
        (S3 A B (n - 1) n (n + 1)) := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ r => rfl

end Definitions

section SymmetryAndS3

variable {R : Type} [Lean.Grind.CommRing R]

private theorem listSum_eq_zero_of_all {α : Type} (L : List α) (f : α → MvPoly R)
    (h : ∀ x ∈ L, f x = 0) : listSum L f = 0 := by
  induction L with
  | nil => exact listSum_nil f
  | cons a l ih =>
    rw [listSum_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    grind

/-- Antisymmetry of `S₂`: `S₂(X_j, X_i) = -S₂(X_i, X_j)`. -/
theorem S2_antisymm (i j : Nat) : (S2 j i : MvPoly R) = -(S2 i j : MvPoly R) := by
  unfold S2; grind

/-- `S₃` is symmetric in its first two arguments: `S₃(X_i, X_j, X_k) = S₃(X_j, X_i, X_k)`. -/
theorem S3_swap01 (A B : R) (i j k : Nat) :
    S3 A B i j k = S3 A B j i k := by
  unfold S3; grind

/-- `S₃` is symmetric in its last two arguments: `S₃(X_i, X_j, X_k) = S₃(X_i, X_k, X_j)`. -/
theorem S3_swap12 (A B : R) (i j k : Nat) :
    S3 A B i j k = S3 A B i k j := by
  unfold S3; grind

/-- `S₃` is symmetric in its first and third arguments: `S₃(X_i, X_j, X_k) = S₃(X_k, X_j, X_i)`. -/
theorem S3_swap02 (A B : R) (i j k : Nat) :
    S3 A B i j k = S3 A B k j i := by
  rw [S3_swap01, S3_swap12, S3_swap01]

private theorem rename_two {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) :
    rename σ hσ (2 : MvPoly R) = 2 := by
  have h : (2 : MvPoly R) = 1 + 1 := by grind
  rw [h, rename_add, rename_one]

private theorem rename_four {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) :
    rename σ hσ (4 : MvPoly R) = 4 := by
  have h : (4 : MvPoly R) = 2 * 2 := by grind
  rw [h, rename_mul, rename_two]

theorem rename_S3 {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (A B : R) (i j k : Nat) :
    rename σ hσ (S3 A B i j k) = S3 A B (σ i) (σ j) (σ k) := by
  unfold S3
  simp only [rename_add, rename_sub, rename_mul, rename_pow, rename_C, rename_X, rename_two, rename_four]

theorem rename_S2 {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j) (i j : Nat) :
    rename σ hσ (S2 i j : MvPoly R) = S2 (σ i) (σ j) := by
  unfold S2
  simp only [rename_sub, rename_X]

theorem isIndepOf_C (v : Nat) (r : R) : isIndepOf v (C r) := by
  intro m hm
  rw [C_coeff] at hm
  by_cases h0 : m = 0
  · subst h0; exact Monom.zero_exp v
  · rw [ite_eq_right h0] at hm; exact absurd rfl hm

theorem isIndepOf_one (v : Nat) : isIndepOf v (1 : MvPoly R) := by
  intro m hm
  rw [one_coeff] at hm
  by_cases h0 : m = 0
  · subst h0; exact Monom.zero_exp v
  · simp [h0] at hm

theorem isIndepOf_X {v w : Nat} (hvw : v ≠ w) : isIndepOf v (X w : MvPoly R) := by
  intro m hm
  rw [X_coeff] at hm
  by_cases h1 : m = Monom.single w 1
  · subst h1; simp [Monom.single_exp, hvw]
  · rw [ite_eq_right h1] at hm; exact absurd rfl hm

theorem isIndepOf_add {v : Nat} {p q : MvPoly R}
    (hp : isIndepOf v p) (hq : isIndepOf v q) : isIndepOf v (p + q) := by
  intro m hm
  by_cases hp0 : p.coeff m = 0
  · rw [add_coeff, hp0] at hm
    have hq0 : q.coeff m ≠ 0 := by intro h; apply hm; rw [h]; grind
    exact hq m hq0
  · exact hp m hp0

theorem isIndepOf_neg {v : Nat} {p : MvPoly R}
    (hp : isIndepOf v p) : isIndepOf v (-p) := by
  intro m hm
  rw [neg_coeff] at hm
  apply hp m
  intro h; apply hm; rw [h]; grind

theorem isIndepOf_sub {v : Nat} {p q : MvPoly R}
    (hp : isIndepOf v p) (hq : isIndepOf v q) : isIndepOf v (p - q) :=
  isIndepOf_add hp (isIndepOf_neg hq)

theorem isIndepOf_mul {v : Nat} {p q : MvPoly R}
    (hp : isIndepOf v p) (hq : isIndepOf v q) : isIndepOf v (p * q) := by
  have hp0 : degInLe v 0 p := degInLe_of_isIndepOf hp 0
  have hq0 : degInLe v 0 q := degInLe_of_isIndepOf hq 0
  have hm0 : degInLe v 0 (p * q) := degInLe_mul hp0 hq0
  intro m hm
  exact Classical.byContradiction fun hne => by
    have hgt : 0 < m.exp v := by omega
    have hc0 : coeffIn v (m.exp v) (p * q) = 0 := hm0 (m.exp v) hgt
    have hc := congrArg (fun r : MvPoly R => r.coeff (m.erase v)) hc0
    rw [coeffIn_coeff, Monom.erase_exp, ite_eq_left rfl, Monom.set_erase, Monom.set_self, zero_coeff] at hc
    exact hm hc

theorem isIndepOf_pow {v : Nat} {p : MvPoly R} (hp : isIndepOf v p) :
    ∀ (k : Nat), isIndepOf v (p ^ k)
  | 0 => by rw [Lean.Grind.Semiring.pow_zero (α := MvPoly R) p]; exact isIndepOf_one v
  | k + 1 => by rw [Lean.Grind.Semiring.pow_succ (α := MvPoly R) p k]; exact isIndepOf_mul (isIndepOf_pow hp k) hp

theorem S3_isIndepOf {A B : R} {i j k w : Nat} (hi : w ≠ i) (hj : w ≠ j) (hk : w ≠ k) :
    isIndepOf w (S3 A B i j k) := by
  unfold S3
  have hXi := isIndepOf_X (R := R) hi
  have hXj := isIndepOf_X (R := R) hj
  have hXk := isIndepOf_X (R := R) hk
  have hCA := isIndepOf_C w A
  have hCB := isIndepOf_C w B
  have h2 : isIndepOf w (2 : MvPoly R) := by
    have h : (2 : MvPoly R) = 1 + 1 := by grind
    rw [h]; exact isIndepOf_add (isIndepOf_one w) (isIndepOf_one w)
  have h4 : isIndepOf w (4 : MvPoly R) := by
    have h : (4 : MvPoly R) = 2 * 2 := by grind
    rw [h]; exact isIndepOf_mul h2 h2
  exact isIndepOf_add
    (isIndepOf_sub
      (isIndepOf_mul (isIndepOf_pow (isIndepOf_sub hXi hXj) 2) (isIndepOf_pow hXk 2))
      (isIndepOf_mul
        (isIndepOf_mul h2
          (isIndepOf_add
            (isIndepOf_mul (isIndepOf_add hXi hXj) (isIndepOf_add (isIndepOf_mul hXi hXj) hCA))
            (isIndepOf_mul h2 hCB)))
        hXk))
    (isIndepOf_sub
      (isIndepOf_pow (isIndepOf_sub (isIndepOf_mul hXi hXj) hCA) 2)
      (isIndepOf_mul (isIndepOf_mul h4 hCB) (isIndepOf_add hXi hXj)))

theorem degInLe_X_self (v : Nat) : degInLe v 1 (X v : MvPoly R) := by
  intro k hk
  rw [coeffIn_X]
  have hne : k ≠ 1 := by omega
  simp [hne]

theorem degInLe_pow {v d : Nat} {p : MvPoly R} (hp : degInLe v d p) :
    ∀ (k : Nat), degInLe v (k * d) (p ^ k)
  | 0 => by
    rw [Lean.Grind.Semiring.pow_zero, Nat.zero_mul]
    exact degInLe_of_isIndepOf (isIndepOf_one v) 0
  | k + 1 => by
    rw [Lean.Grind.Semiring.pow_succ, Nat.succ_mul]
    exact degInLe_mul (degInLe_pow hp k) hp

theorem coeffIn_X_pow_two (v : Nat) (k : Nat) :
    coeffIn v k ((X v : MvPoly R) ^ 2) = if k = 2 then 1 else 0 := by
  have hsq : (X v : MvPoly R) ^ 2 = X v * X v := by
    rw [show (2 : Nat) = 1 + 1 by rfl, Lean.Grind.Semiring.pow_succ,
      show (1 : Nat) = 0 + 1 by rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]
    grind
  rw [hsq, coeffIn_mul]
  cases k with
  | zero =>
    have hr : List.range 1 = [0] := rfl
    rw [hr]; simp [listSum_cons, listSum_nil, coeffIn_X]; grind
  | succ k1 =>
    cases k1 with
    | zero =>
      have hr : List.range 2 = [0, 1] := rfl
      rw [hr]; simp [listSum_cons, listSum_nil, coeffIn_X]; grind
    | succ k2 =>
      cases k2 with
      | zero =>
        have hr : List.range 3 = [0, 1, 2] := rfl
        rw [hr]; simp only [listSum_cons, listSum_nil, coeffIn_X, ite_true]
        simp only [show ¬((0 : Nat) = 1) by omega, show ¬((2 : Nat) = 1) by omega, ite_false]
        grind
      | succ k3 =>
        simp only [show ¬(k3 + 3 = 2) by omega, ite_false]
        apply listSum_eq_zero_of_all
        intro j hj
        rw [List.mem_range] at hj
        by_cases hj1 : j = 1
        · subst hj1
          simp [coeffIn_X]; grind
        · simp [coeffIn_X, hj1]; grind

theorem coeffIn_mul_indep_left {v k : Nat} {a p : MvPoly R} (ha : isIndepOf v a) :
    coeffIn v k (a * p) = a * coeffIn v k p := by
  rw [coeffIn_mul]
  have hr : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
    rw [List.range_succ_eq_map]
  rw [hr, listSum_cons, coeffIn_of_isIndepOf ha 0, ite_eq_left rfl, Nat.sub_zero]
  have hrest : listSum ((List.range k).map (· + 1)) (fun j => coeffIn v j a * coeffIn v (k - j) p) = 0 := by
    apply listSum_eq_zero_of_all
    intro j hj
    rw [List.mem_map] at hj
    rcases hj with ⟨m, _, rfl⟩
    rw [coeffIn_of_isIndepOf ha (m + 1), ite_eq_right (by omega)]
    grind
  rw [hrest]; grind

/-- Exact degree `≤ 2` and top coefficient `(X_i - X_j)²` of `S₃(X_i, X_j, X_k)` in `X_k`. -/
theorem S3_degInLe_and_topCoeff_last (A B : R) {i j k : Nat} (hik : k ≠ i) (hjk : k ≠ j) :
    degInLe k 2 (S3 A B i j k) ∧
    coeffIn k 2 (S3 A B i j k) = (X i - X j) ^ 2 := by
  let c2 : MvPoly R := (X i - X j) ^ 2
  let c1 : MvPoly R := 2 * ((X i + X j) * (X i * X j + C A) + 2 * C B)
  let c0 : MvPoly R := (X i * X j - C A) ^ 2 - 4 * C B * (X i + X j)
  have hc2 : isIndepOf k c2 := isIndepOf_pow (isIndepOf_sub (isIndepOf_X hik) (isIndepOf_X hjk)) 2
  have h2 : isIndepOf k (2 : MvPoly R) := by
    have h : (2 : MvPoly R) = 1 + 1 := by grind
    rw [h]; exact isIndepOf_add (isIndepOf_one k) (isIndepOf_one k)
  have h4 : isIndepOf k (4 : MvPoly R) := by
    have h : (4 : MvPoly R) = 2 * 2 := by grind
    rw [h]; exact isIndepOf_mul h2 h2
  have hc1 : isIndepOf k c1 :=
    isIndepOf_mul h2
      (isIndepOf_add
        (isIndepOf_mul (isIndepOf_add (isIndepOf_X hik) (isIndepOf_X hjk))
          (isIndepOf_add (isIndepOf_mul (isIndepOf_X hik) (isIndepOf_X hjk)) (isIndepOf_C k A)))
        (isIndepOf_mul h2 (isIndepOf_C k B)))
  have hc0 : isIndepOf k c0 :=
    isIndepOf_sub
      (isIndepOf_pow (isIndepOf_sub (isIndepOf_mul (isIndepOf_X hik) (isIndepOf_X hjk)) (isIndepOf_C k A)) 2)
      (isIndepOf_mul (isIndepOf_mul h4 (isIndepOf_C k B))
        (isIndepOf_add (isIndepOf_X hik) (isIndepOf_X hjk)))
  have hS3 : S3 A B i j k = c2 * (X k) ^ 2 - c1 * X k + c0 := rfl
  rw [hS3]
  constructor
  · have hdeg2 : degInLe k 2 (c2 * (X k) ^ 2) := by
      have := degInLe_mul (degInLe_of_isIndepOf hc2 0) (degInLe_pow (degInLe_X_self k) 2)
      simpa using this
    have hdeg1 : degInLe k 2 (c1 * X k) := by
      have h1 : degInLe k (0 + 1) (c1 * X k) :=
        degInLe_mul (degInLe_of_isIndepOf hc1 0) (degInLe_X_self k)
      exact degInLe_mono (by omega) h1
    have hdeg0 : degInLe k 2 c0 := degInLe_of_isIndepOf hc0 2
    exact degInLe_add (degInLe_sub hdeg2 hdeg1) hdeg0
  · rw [coeffIn_add, coeffIn_sub, coeffIn_mul_indep_left hc2, coeffIn_mul_indep_left hc1,
      coeffIn_X_pow_two, coeffIn_X, coeffIn_of_isIndepOf hc0]
    simp only [ite_true, show ¬((2 : Nat) = 1) by omega, show ¬((2 : Nat) = 0) by omega, ite_false]
    grind

/-- Exact degree `≤ 2` and top coefficient `(X_k - X_i)²` of `S₃(X_i, X_j, X_k)` in `X_j`. -/
theorem S3_degInLe_and_topCoeff_mid (A B : R) {i j k : Nat} (hij : j ≠ i) (hjk : j ≠ k) :
    degInLe j 2 (S3 A B i j k) ∧
    coeffIn j 2 (S3 A B i j k) = (X k - X i) ^ 2 := by
  rw [S3_swap12]
  have ⟨hd, hc⟩ := S3_degInLe_and_topCoeff_last A B hij hjk
  refine ⟨hd, ?_⟩
  rw [hc]; grind

/-- Exact degree `≤ 2` and top coefficient `(X_k - X_j)²` of `S₃(X_i, X_j, X_k)` in `X_i`. -/
theorem S3_degInLe_and_topCoeff_first (A B : R) {i j k : Nat} (hij : i ≠ j) (hik : i ≠ k) :
    degInLe i 2 (S3 A B i j k) ∧
    coeffIn i 2 (S3 A B i j k) = (X k - X j) ^ 2 := by
  rw [S3_swap02]
  have ⟨hd, hc⟩ := S3_degInLe_and_topCoeff_last A B hik hij
  refine ⟨hd, ?_⟩
  exact hc

/-- For `u ≠ v` and `degInLe v 2 g`, `quadRes v 1 (X u - X v) g = evalAt v (X u) g`. -/
theorem quadRes_deg1_linear {v u : Nat} (huv : u ≠ v) {g : MvPoly R} (hg : degInLe v 2 g) :
    quadRes v 1 (X u - X v) g = evalAt v (X u) g := by
  unfold quadRes
  rw [sylvesterDet_one]
  have h0 : coeffIn v 0 (X u - X v : MvPoly R) = X u := by
    rw [coeffIn_sub, coeffIn_X, coeffIn_X]
    simp [huv]; grind
  have h1 : coeffIn v 1 (X u - X v : MvPoly R) = -(1 : MvPoly R) := by
    rw [coeffIn_sub, coeffIn_X, coeffIn_X]
    simp [huv]; grind
  rw [h0, h1, evalAt_eq_of_degInLe hg]
  have hr : List.range 3 = [0, 1, 2] := rfl
  rw [hr]
  simp only [listSum_cons, listSum_nil]
  have hp0 : (X u : MvPoly R) ^ 0 = 1 := Lean.Grind.Semiring.pow_zero _
  have hp1 : (X u : MvPoly R) ^ 1 = X u := by
    rw [show (1 : Nat) = 0 + 1 by rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; grind
  rw [hp0, hp1]; grind

end SymmetryAndS3

section MainTheorem

variable {R : Type} [IsDomain R]

/-- `X i - X j ≠ 0` for distinct variables `i ≠ j` over any integral domain. -/
theorem X_sub_X_ne_zero {i j : Nat} (hij : i ≠ j) : (X i - X j : MvPoly R) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPoly R => p.coeff (Monom.single i 1)) h
  rw [sub_coeff, X_coeff, X_coeff, zero_coeff, ite_eq_left rfl] at hc
  have hne : Monom.single i 1 ≠ Monom.single j 1 := by
    intro heq
    have := congrArg (fun m => m.exp i) heq
    simp [Monom.single_exp, hij] at this
  rw [ite_eq_right hne] at hc
  have h10 : (1 : R) = 0 := by grind
  exact IsDomain.one_ne_zero h10

/-- Variable support of `S n`: `S_n` only uses variables `0, …, n - 1`. -/
theorem S_isIndepOf (A B : R) : ∀ (n : Nat), 2 ≤ n → ∀ k, n ≤ k → isIndepOf k (S A B n) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm k hk
    by_cases hm1 : m = 1
    · subst hm1
      rw [S_two]; unfold S2
      exact isIndepOf_sub (isIndepOf_X (by omega)) (isIndepOf_X (by omega))
    · by_cases hm2 : m = 2
      · subst hm2
        rw [S_three]
        exact S3_isIndepOf (by omega) (by omega) (by omega)
      · have hm3 : 3 ≤ m := by omega
        rw [S_succ A B m hm3]
        by_cases hkU : k = m + 1
        · subst hkU
          exact quadRes_isIndepOf_self (m + 1) (2 ^ (m - 2)) _ _
        · apply quadRes_isIndepOf_other (by omega)
          · apply rename_isIndepOf
            intro i hi
            have hik : i = k := by
              unfold swapVar at hi
              by_cases h1 : i = m - 1
              · rw [ite_eq_left h1] at hi; omega
              · rw [ite_eq_right h1] at hi
                by_cases h2 : i = m + 1
                · rw [ite_eq_left h2] at hi; omega
                · rw [ite_eq_right h2] at hi; exact hi
            subst hik
            exact ih (by omega) i (by omega)
          · exact S3_isIndepOf (by omega) (by omega) (by omega)

/-- **Semaev's Exact Leading-Coefficient Identity** (over any integral domain `R`):
    for every `n ≥ 3` and every variable `i < n`,
    1. `deg_{X_i}(S_n) ≤ 2^(n - 2)`, and
    2. `[X_i^(2^(n - 2))] S_n = (S_{n-1}(X₀, …, X̂_i, …, X_{n-1}))²`. -/
theorem S_degInLe_and_topCoeff (A B : R) :
    ∀ (n : Nat), 3 ≤ n → ∀ i, i < n →
      degInLe i (2 ^ (n - 2)) (S A B n) ∧
      coeffIn i (2 ^ (n - 2)) (S A B n) =
        (rename (omitIdx i) (omitIdx_inj i) (S A B (n - 1))) ^ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih_all =>
    intro hn i hi
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ih := fun k (hk : k < m + 1) => ih_all k hk
    by_cases hm2 : m = 2
    · -- Base case n = 3: S₃(X₀, X₁, X₂), degree 2 in each variable
      subst hm2
      rw [S_three]
      change degInLe i 2 (S3 A B 0 1 2) ∧
        coeffIn i 2 (S3 A B 0 1 2) = (rename (omitIdx i) (omitIdx_inj i) (S2 0 1)) ^ 2
      rw [rename_S2]
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · have ⟨hd, hc⟩ := S3_degInLe_and_topCoeff_first A B (i := 0) (j := 1) (k := 2) (by omega) (by omega)
        refine ⟨hd, ?_⟩
        rw [hc]; unfold S2 omitIdx; simp; grind
      · have ⟨hd, hc⟩ := S3_degInLe_and_topCoeff_mid A B (i := 0) (j := 1) (k := 2) (by omega) (by omega)
        refine ⟨hd, ?_⟩
        rw [hc]; unfold S2 omitIdx; simp; grind
      · have ⟨hd, hc⟩ := S3_degInLe_and_topCoeff_last A B (i := 0) (j := 1) (k := 2) (by omega) (by omega)
        refine ⟨hd, ?_⟩
        rw [hc]; unfold S2 omitIdx; simp
    · -- Inductive step: n = m + 1 with m ≥ 3
      have hm3 : 3 ≤ m := by omega
      rw [S_succ A B m hm3]
      let U := m + 1
      let d := 2 ^ (m - 2)
      let f := rename (swapVar (m - 1) U) (swapVar_inj (m - 1) U) (S A B m)
      let g := S3 A B (m - 1) m U
      have h2d : 2 ^ (m + 1 - 2) = 2 * d := by
        have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      have hdm : d * 2 = 2 ^ (m + 1 - 2) := by rw [h2d, Nat.mul_comm]
      -- Auxiliary: degInLe U d f
      have hf_degU : degInLe U d f := by
        have hSn_deg : degInLe (m - 1) d (S A B m) := (ih m (by omega) hm3 (m - 1) (by omega)).1
        intro k hk
        have hsw : swapVar (m - 1) U (m - 1) = U := by simp [swapVar]
        have hrc := rename_coeffIn (swapVar_inj (m - 1) U) (m - 1) k (S A B m)
        rw [hsw] at hrc
        change coeffIn U k (rename (swapVar (m - 1) U) (swapVar_inj (m - 1) U) (S A B m)) = 0
        rw [hrc, hSn_deg k hk, rename_zero]
      -- Auxiliary: coeffIn U 2 g ≠ 0
      have hg_topU_ne : coeffIn U 2 g ≠ 0 := by
        have ⟨_, htop⟩ := S3_degInLe_and_topCoeff_last A B (i := m - 1) (j := m) (k := U) (by omega) (by omega)
        rw [htop]
        have hne : (X (m - 1) - X m : MvPoly R) ≠ 0 := X_sub_X_ne_zero (by omega)
        rw [show (2 : Nat) = 1 + 1 by rfl, Lean.Grind.Semiring.pow_succ,
          show (1 : Nat) = 0 + 1 by rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero,
          Lean.Grind.Semiring.one_mul]
        exact IsDomain.mul_ne_zero hne hne
      -- Split into 3 cases on i < m + 1:
      by_cases hi_lt : i < m - 1
      · -- Case 1: i < m - 1 (variable occurs only in f, not in g)
        have hih_i := ih m (by omega) hm3 i (by omega)
        have hsw_i : swapVar (m - 1) U i = i := by
          unfold swapVar
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hf_degi : degInLe i d f := by
          have hSn := hih_i.1
          intro k hk
          have hrc := rename_coeffIn (swapVar_inj (m - 1) U) i k (S A B m)
          rw [hsw_i] at hrc
          change coeffIn i k (rename (swapVar (m - 1) U) (swapVar_inj (m - 1) U) (S A B m)) = 0
          rw [hrc, hSn k hk, rename_zero]
        have hf_topi : coeffIn i d f =
            (rename (swapVar (m - 1) U) (swapVar_inj (m - 1) U)
              (rename (omitIdx i) (omitIdx_inj i) (S A B (m - 1)))) ^ 2 := by
          have hrc := rename_coeffIn (swapVar_inj (m - 1) U) i d (S A B m)
          rw [hsw_i] at hrc
          change coeffIn i d (rename (swapVar (m - 1) U) (swapVar_inj (m - 1) U) (S A B m)) = _
          rw [hrc, hih_i.2, rename_pow]
        have hg_indep : isIndepOf i g := S3_isIndepOf (by omega) (by omega) (by omega)
        have ⟨hdeg_res, htop_res⟩ :=
          quadRes_degInLe_and_topCoeff_left (v := U) (by omega) d d hf_degi hg_indep
        rw [h2d]
        refine ⟨hdeg_res, ?_⟩
        rw [htop_res, hf_topi]
        let h := rename (swapVar (m - 1) U) (swapVar_inj (m - 1) U)
          (rename (omitIdx i) (omitIdx_inj i) (S A B (m - 1)))
        have hsq : h ^ 2 = h * h := by
          rw [show (2 : Nat) = 1 + 1 by rfl, Lean.Grind.Semiring.pow_succ,
            show (1 : Nat) = 0 + 1 by rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero,
            Lean.Grind.Semiring.one_mul]
        rw [hsq]
        -- Subcase 1a: m = 3 (d = 2, S(m-1) = S 2)
        by_cases hm_eq3 : m = 3
        · subst hm_eq3
          have hh_eq : h = X (if i = 0 then 1 else 0) - X 4 := by
            change rename (swapVar 2 4) (swapVar_inj 2 4)
              (rename (omitIdx i) (omitIdx_inj i) (S2 0 1)) = _
            rw [rename_S2, rename_S2]
            unfold S2 omitIdx swapVar
            have hi01 : i = 0 ∨ i = 1 := by omega
            rcases hi01 with rfl | rfl <;> simp
          have hh_degU : degInLe 4 1 h := by
            rw [hh_eq]
            have hne4 : (4 : Nat) ≠ (if i = 0 then 1 else 0) := by
              by_cases h0 : i = 0 <;> simp [h0]
            exact degInLe_sub (degInLe_of_isIndepOf (isIndepOf_X hne4) 1) (degInLe_X_self 4)
          change quadRes 4 (1 + 1) (h * h) g = (rename (omitIdx i) (omitIdx_inj i) (S3 A B 0 1 2)) ^ 2
          rw [quadRes_mul 4 1 1 hh_degU hh_degU hg_topU_ne]
          have hcore : quadRes 4 1 h g = rename (omitIdx i) (omitIdx_inj i) (S3 A B 0 1 2) := by
            rw [hh_eq]
            have hg_deg : degInLe 4 2 g := (S3_degInLe_and_topCoeff_last A B (by omega) (by omega)).1
            have hne4' : (if i = 0 then 1 else 0) ≠ 4 := by
              by_cases h0 : i = 0 <;> simp [h0]
            rw [quadRes_deg1_linear hne4' hg_deg]
            have hind : 4 = (if i = 0 then 1 else 0) ∨ isIndepOf (if i = 0 then 1 else 0) g := by
              right
              by_cases h0 : i = 0 <;> simp [h0] <;> exact S3_isIndepOf (by omega) (by omega) (by omega)
            rw [evalAt_X_of_isIndepOf hind, rename_S3, rename_S3]
            have hi01 : i = 0 ∨ i = 1 := by omega
            rcases hi01 with rfl | rfl
            · simp [omitIdx, U]; rw [S3_swap02 A B 2 3 1, S3_swap12 A B 1 3 2]
            · simp [omitIdx, U]; rw [S3_swap02 A B 2 3 0, S3_swap12 A B 0 3 2]
          rw [hcore]
          rw [show (2 : Nat) = 1 + 1 by rfl, Lean.Grind.Semiring.pow_succ,
            show (1 : Nat) = 0 + 1 by rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero,
            Lean.Grind.Semiring.one_mul]
        · -- Subcase 1b: m ≥ 4 (so m - 1 ≥ 3)
          let d' := 2 ^ (m - 3)
          have hd_split : d = d' + d' := by
            show 2 ^ (m - 2) = 2 ^ (m - 3) + 2 ^ (m - 3)
            have hsub : m - 2 = (m - 3) + 1 := by omega
            rw [hsub, Nat.pow_succ]; omega
          have hh_degU : degInLe U d' h := by
            have hprev : degInLe (m - 2) d' (S A B (m - 1)) := by
              have h1 := (ih (m - 1) (by omega) (by omega) (m - 2) (by omega)).1
              have hsub : m - 1 - 2 = m - 3 := by omega
              rw [hsub] at h1; exact h1
            intro k hk
            have hmap : swapVar (m - 1) U (omitIdx i (m - 2)) = U := by
              have h1 : omitIdx i (m - 2) = m - 1 := by
                unfold omitIdx; rw [ite_eq_right (by omega)]; omega
              rw [h1]; simp [swapVar]
            have hrc1 := rename_coeffIn (omitIdx_inj i) (m - 2) k (S A B (m - 1))
            have hrc2 := rename_coeffIn (swapVar_inj (m - 1) U) (omitIdx i (m - 2)) k
              (rename (omitIdx i) (omitIdx_inj i) (S A B (m - 1)))
            rw [hmap] at hrc2
            change coeffIn U k (rename (swapVar (m - 1) U) (swapVar_inj (m - 1) U)
              (rename (omitIdx i) (omitIdx_inj i) (S A B (m - 1)))) = 0
            rw [hrc2, hrc1, hprev k hk, rename_zero, rename_zero]
          rw [hd_split, quadRes_mul U d' d' hh_degU hh_degU hg_topU_ne]
          -- Show quadRes U d' h g = rename (omitIdx i) (S A B m)
          have hstep : quadRes U d' h g = rename (omitIdx i) (omitIdx_inj i) (S A B m) := by
            have hSm : S A B m =
                quadRes m d'
                  (rename (swapVar (m - 2) m) (swapVar_inj (m - 2) m) (S A B (m - 1)))
                  (S3 A B (m - 2) (m - 1) m) := by
              have h1 := S_succ A B (m - 1) (by omega)
              have hm_eq : m - 1 + 1 = m := by omega
              have hsub1 : m - 1 - 1 = m - 2 := by omega
              have hsub2 : m - 1 - 2 = m - 3 := by omega
              rw [hm_eq, hsub1, hsub2] at h1; exact h1
            rw [hSm, rename_quadRes]
            have hU_eq : omitIdx i m = U := by unfold omitIdx; rw [ite_eq_right (by omega)]
            have hg_eq : rename (omitIdx i) (omitIdx_inj i) (S3 A B (m - 2) (m - 1) m) = g := by
              rw [rename_S3]
              have h1 : omitIdx i (m - 2) = m - 1 := by unfold omitIdx; rw [ite_eq_right (by omega)]; omega
              have h2 : omitIdx i (m - 1) = m := by unfold omitIdx; rw [ite_eq_right (by omega)]; omega
              rw [h1, h2, hU_eq]
            have hf_eq : rename (omitIdx i) (omitIdx_inj i)
                (rename (swapVar (m - 2) m) (swapVar_inj (m - 2) m) (S A B (m - 1))) = h := by
              change rename (omitIdx i) (omitIdx_inj i)
                (rename (swapVar (m - 2) m) (swapVar_inj (m - 2) m) (S A B (m - 1))) =
                rename (swapVar (m - 1) U) (swapVar_inj (m - 1) U)
                (rename (omitIdx i) (omitIdx_inj i) (S A B (m - 1)))
              rw [rename_comp, rename_comp]
              apply rename_congr_on_supp
              intro t ht
              have ht_lt : t < m - 1 :=
                Classical.byContradiction fun hge =>
                  ht (S_isIndepOf A B (m - 1) (by omega) t (by omega))
              by_cases htm : t = m - 2
              · subst htm
                have h1 : swapVar (m - 2) m (m - 2) = m := by simp [swapVar]
                have h2 : omitIdx i (m - 2) = m - 1 := by unfold omitIdx; rw [ite_eq_right (by omega)]; omega
                rw [h1, hU_eq, h2]; simp [swapVar]
              · have h1 : swapVar (m - 2) m t = t := by
                  unfold swapVar; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                have h2 : omitIdx i t < m - 1 := by
                  by_cases hti : t < i <;> simp [omitIdx, hti] <;> omega
                rw [h1]
                unfold swapVar
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [hU_eq, hg_eq, hf_eq]
          rw [hstep]
          have hsub1 : m + 1 - 1 = m := by omega
          rw [hsub1]
          have hpow2 : ∀ p : MvPoly R, p ^ 2 = p * p := fun p => by
            rw [show (2 : Nat) = 1 + 1 by rfl, Lean.Grind.Semiring.pow_succ,
              show (1 : Nat) = 0 + 1 by rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero,
              Lean.Grind.Semiring.one_mul]
          rw [hpow2]
      · -- Either i = m - 1 or i = m (variable occurs only in g, not in f)
        by_cases hi_eq : i = m
        · -- Case 2: i = m
          rw [hi_eq]
          have hf_indep : isIndepOf m f := by
            apply rename_isIndepOf
            intro t ht
            have htm : t = m := by
              unfold swapVar at ht
              by_cases h1 : t = m - 1
              · rw [ite_eq_left h1] at ht; omega
              · rw [ite_eq_right h1] at ht
                by_cases h2 : t = U
                · rw [ite_eq_left h2] at ht; omega
                · rw [ite_eq_right h2] at ht; exact ht
            rw [htm]
            exact S_isIndepOf A B m (by omega) m (Nat.le_refl m)
          have ⟨hg_deg, hg_top⟩ :=
            S3_degInLe_and_topCoeff_mid A B (i := m - 1) (j := m) (k := U) (by omega) (by omega)
          have ⟨hdeg_res, htop_res⟩ :=
            quadRes_degInLe_and_topCoeff_right (v := U) (by omega) d 2 hf_indep hg_deg
          rw [← hdm]
          refine ⟨hdeg_res, ?_⟩
          rw [htop_res, hg_top, quadRes_sq_linear U d hf_degU (isIndepOf_X (by omega))]
          congr 1
          have hind : U = m - 1 ∨ isIndepOf (m - 1) f := by
            right
            apply rename_isIndepOf
            intro t ht
            have htU : t = U := by
              unfold swapVar at ht
              by_cases h1 : t = m - 1
              · rw [ite_eq_left h1] at ht; omega
              · rw [ite_eq_right h1] at ht
                by_cases h2 : t = U
                · exact h2
                · rw [ite_eq_right h2] at ht; omega
            subst htU
            exact S_isIndepOf A B m (by omega) U (by omega)
          rw [evalAt_X_of_isIndepOf hind, rename_comp]
          apply rename_congr_on_supp
          intro t ht
          have ht_lt : t < m :=
            Classical.byContradiction fun hge =>
              ht (S_isIndepOf A B m (by omega) t (by omega))
          have homit : omitIdx m t = t := by unfold omitIdx; rw [ite_eq_left ht_lt]
          rw [homit]
          unfold swapVar
          by_cases h1 : t = m - 1
          · subst h1; simp [U]
          · have h2 : t ≠ U := by omega
            simp [h1, h2]
        · -- Case 3: i = m - 1
          have hi_val : i = m - 1 := by omega
          subst hi_val
          have hf_indep : isIndepOf (m - 1) f := by
            apply rename_isIndepOf
            intro t ht
            have htU : t = U := by
              unfold swapVar at ht
              by_cases h1 : t = m - 1
              · rw [ite_eq_left h1] at ht; omega
              · rw [ite_eq_right h1] at ht
                by_cases h2 : t = U
                · exact h2
                · rw [ite_eq_right h2] at ht; omega
            subst htU
            exact S_isIndepOf A B m (by omega) U (by omega)
          have ⟨hg_deg, hg_top⟩ :=
            S3_degInLe_and_topCoeff_first A B (i := m - 1) (j := m) (k := U) (by omega) (by omega)
          have ⟨hdeg_res, htop_res⟩ :=
            quadRes_degInLe_and_topCoeff_right (v := U) (by omega) d 2 hf_indep hg_deg
          rw [← hdm]
          refine ⟨hdeg_res, ?_⟩
          rw [htop_res, hg_top, quadRes_sq_linear U d hf_degU (isIndepOf_X (by omega))]
          congr 1
          have hind : U = m ∨ isIndepOf m f := by
            right
            apply rename_isIndepOf
            intro t ht
            have htm : t = m := by
              unfold swapVar at ht
              by_cases h1 : t = m - 1
              · rw [ite_eq_left h1] at ht; omega
              · rw [ite_eq_right h1] at ht
                by_cases h2 : t = U
                · rw [ite_eq_left h2] at ht; omega
                · rw [ite_eq_right h2] at ht; exact ht
            rw [htm]
            exact S_isIndepOf A B m (by omega) m (Nat.le_refl m)
          rw [evalAt_X_of_isIndepOf hind, rename_comp]
          apply rename_congr_on_supp
          intro t ht
          have ht_lt : t < m :=
            Classical.byContradiction fun hge =>
              ht (S_isIndepOf A B m (by omega) t (by omega))
          unfold swapVar omitIdx
          by_cases h1 : t = m - 1
          · subst h1
            have hnot : ¬(m - 1 < m - 1) := by omega
            have hadd : m - 1 + 1 = m := by omega
            simp [U, hnot, hadd]
          · have hlt : t < m - 1 := by omega
            have h2 : t ≠ U := by omega
            have h3 : t ≠ m := by omega
            simp [h1, h2, h3, hlt]

/-- Non-vanishing of every Semaev summation polynomial `S_n` for `n ≥ 2` over any integral domain. -/
theorem S_ne_zero (A B : R) : ∀ (n : Nat), 2 ≤ n → S A B n ≠ 0 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; rw [S_two]; exact X_sub_X_ne_zero (by omega)
    · have hm2 : 3 ≤ m + 1 := by omega
      have ⟨_, htop⟩ := S_degInLe_and_topCoeff A B (m + 1) hm2 0 (by omega)
      intro hzero
      rw [hzero, coeffIn_zero] at htop
      have hprev : S A B m ≠ 0 := ih (by omega)
      have hren : rename (omitIdx 0) (omitIdx_inj 0) (S A B m) ≠ 0 := by
        intro h0
        apply hprev
        apply MvPoly.ext
        intro mon
        have hc := congrArg (fun p : MvPoly R => p.coeff (mon.mapVar (omitIdx 0))) h0
        rw [rename_coeff_mapVar] at hc
        rw [zero_coeff]
        rw [zero_coeff] at hc
        exact hc
      have hsq : (rename (omitIdx 0) (omitIdx_inj 0) (S A B m)) ^ 2 ≠ 0 := by
        rw [show (2 : Nat) = 1 + 1 by rfl, Lean.Grind.Semiring.pow_succ,
          show (1 : Nat) = 0 + 1 by rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero,
          Lean.Grind.Semiring.one_mul]
        exact IsDomain.mul_ne_zero hren hren
      exact hsq htop.symm

/-- **Exact Semaev Degree Wall Theorem** (`hasDegIn` form):
    over any integral domain `R`, for every `n ≥ 3` and every variable `i < n`,
    `S_n(X₀, …, X_{n-1})` has **exact** degree `2^(n - 2)` in `X_i`. -/
theorem S_hasDegIn (A B : R) (n : Nat) (hn : 3 ≤ n) (i : Nat) (hi : i < n) :
    hasDegIn i (2 ^ (n - 2)) (S A B n) := by
  have ⟨hdeg, htop⟩ := S_degInLe_and_topCoeff A B n hn i hi
  refine ⟨hdeg, ?_⟩
  rw [htop]
  have hprev : S A B (n - 1) ≠ 0 := S_ne_zero A B (n - 1) (by omega)
  have hren : rename (omitIdx i) (omitIdx_inj i) (S A B (n - 1)) ≠ 0 := by
    intro h0
    apply hprev
    apply MvPoly.ext
    intro mon
    have hc := congrArg (fun p : MvPoly R => p.coeff (mon.mapVar (omitIdx i))) h0
    rw [rename_coeff_mapVar, zero_coeff] at hc
    rw [zero_coeff]; exact hc
  rw [show (2 : Nat) = 1 + 1 by rfl, Lean.Grind.Semiring.pow_succ,
    show (1 : Nat) = 0 + 1 by rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero,
    Lean.Grind.Semiring.one_mul]
  exact IsDomain.mul_ne_zero hren hren

/-- **Exact Semaev Degree Wall Theorem** (`degIn` equality form):
    for every `n ≥ 3` and every variable `i < n`, `degIn i (S A B n) = 2 ^ (n - 2)`. -/
theorem S_degIn_eq (A B : R) (n : Nat) (hn : 3 ≤ n) (i : Nat) (hi : i < n) :
    degIn i (S A B n) = 2 ^ (n - 2) :=
  (S_hasDegIn A B n hn i hi).degIn_eq

/-- Concrete corollary matching `semaev.py`: `S₃` has exact degree `2` in each of `X₀, X₁, X₂`. -/
theorem S3_degIn_eq (A B : R) (i : Nat) (hi : i < 3) :
    degIn i (S A B 3) = 2 :=
  S_degIn_eq A B 3 (by omega) i hi

/-- Concrete corollary matching `semaev.py`: `S₄` has exact degree `4` in each of `X₀, X₁, X₂, X₃`. -/
theorem S4_degIn_eq (A B : R) (i : Nat) (hi : i < 4) :
    degIn i (S A B 4) = 4 :=
  S_degIn_eq A B 4 (by omega) i hi

/-- Concrete corollary: `S₅` has exact degree `8` in each of `X₀, …, X₄`. -/
theorem S5_degIn_eq (A B : R) (i : Nat) (hi : i < 5) :
    degIn i (S A B 5) = 8 :=
  S_degIn_eq A B 5 (by omega) i hi

end MainTheorem

end Semaev
