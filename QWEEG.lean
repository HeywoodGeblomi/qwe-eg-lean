module

public import QWEEG.Basic
public import QWEEG.EncodingSoundness
public import QWEEG.Examples.Witness
public import QWEEG.ResourceBudget

/-!
# QWEEG — Ekerå–Gärtner / Regev lattice-assisted quantum DLP: Lean 4 verification track

Scaffold (M0) + M1 (**T5**, encoding soundness) + M2 (**T4**, resource & error-budget
inequalities).
See `README.md` for scope and non-claims, and `../qwe-eg-lean-scope/SCOPING.md`
for the full plan. This is a *verification* track for the classical half of the
pipeline; it is NOT a classical DLP solver and does NOT model quantum execution.
-/
