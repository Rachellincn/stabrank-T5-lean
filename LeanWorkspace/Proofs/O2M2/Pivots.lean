import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

theorem O2M2.branch_pivots_are_nonsingular (kind : Fin 4) :
    let cols := target (256 : F) kind
let rows := pivotRows kind
cols 0 (rows 0) * cols 1 (rows 1) ≠ cols 0 (rows 1) * cols 1 (rows 0) := by
  fin_cases kind <;> decide +kernel
