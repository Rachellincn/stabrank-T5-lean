import LeanWorkspace.Proofs.O2M4.Defs
import LeanWorkspace.Proofs.O2M4.Cover6
import LeanWorkspace.Proofs.O2M4.CoverUpper
import LeanWorkspace.Proofs.O2M4.RankMono

open Matrix
open scoped BigOperators

theorem O2M4.stabRank_T5_T6_eq_6  :
    O2.stabRank (O2.magic 5) = 6 ∧ O2.stabRank (O2.magic 6) = 6 := by
  have lower5 : 6 ≤ O2.stabRank (O2.magic 5) := O2M3.stabRank_T5_ge_6
  have mono : O2.stabRank (O2.magic 5) ≤ O2.stabRank (O2.magic 6) :=
    O2M4.magic_stabRank_mono_succ 5
  have upper6 : O2.stabRank (O2.magic 6) ≤ 6 :=
    O2M4.stabRank_le_of_cover (O2.magic 6) O2M4.magic6_stabCover
  exact ⟨le_antisymm (mono.trans upper6) lower5, le_antisymm upper6 (lower5.trans mono)⟩
