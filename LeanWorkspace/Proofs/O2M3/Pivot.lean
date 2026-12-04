import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

theorem O2M3.independent_columns_have_nonsingular_rows {K : Type} [Field K] {n k : ℕ} (atoms : Fin k → O2.Ket K n) (hi : LinearIndependent K atoms) :
    ∃ rows : Fin k → O2.Bits n, (Matrix.of fun (j : Fin k) (l : Fin k) => atoms l (rows j)).det ≠ 0 := by
  classical
  let full : Matrix (Bits n) (Fin k) K := Matrix.of fun row col => atoms col row
  have hcols : LinearIndependent K full.transpose.row := hi
  have hdim : Module.finrank K (Submodule.span K (Set.range full.row)) = k := by
    rw [Matrix.finrank_span_range_row, ← Matrix.rank_transpose full]
    exact hcols.rank_matrix.trans (Fintype.card_fin k)
  have hexists := Submodule.exists_fun_fin_finrank_span_eq K (Set.range full.row)
  rw [hdim] at hexists
  obtain ⟨selected, hselected, -, hindep⟩ := hexists
  choose rows hrows using hselected
  refine ⟨rows, ?_⟩
  let minor : Matrix (Fin k) (Fin k) K := Matrix.of fun row col => atoms col (rows row)
  change minor.det ≠ 0
  have hrow : minor.row = selected := funext hrows
  have hminor : LinearIndependent K minor.row := by rwa [hrow]
  exact ((Matrix.isUnit_iff_isUnit_det minor).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hminor)).ne_zero
