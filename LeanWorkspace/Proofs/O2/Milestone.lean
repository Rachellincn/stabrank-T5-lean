import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.RankAtMinimum
import LeanWorkspace.Proofs.O2.Lower3
import LeanWorkspace.Proofs.O2.Lower4
import LeanWorkspace.Proofs.O2.Upper3
import LeanWorkspace.Proofs.O2.Upper4

open Matrix
open scoped BigOperators

theorem O2.stabilizer_ranks_T3_T4  :
    stabRank (magic 3) = 3 ∧ stabRank (magic 4) = 4 := by
  constructor
  · exact O2.stab_rank_of_minimal_cover (magic 3) O2.three_qubit_pauli_cover
      O2.three_qubit_no_small_pauli_cover
  · exact O2.stab_rank_of_minimal_cover (magic 4) O2.four_qubit_pauli_cover
      O2.four_qubit_no_small_pauli_cover
