import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.NoFour
import LeanWorkspace.Proofs.O2M2.RankCriterion

open O2 Matrix
open scoped BigOperators

theorem O2M2.stabRank_T5_ge_5  :
    5 ≤ O2.stabRank (O2.magic 5) := by
  exact O2M2.rank_lower_bound_iff_no_four_atom_cover.mpr
    O2M2.five_qubit_no_small_pauli_cover
