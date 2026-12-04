import LeanWorkspace.Proofs.O2M4.Defs
import LeanWorkspace.Proofs.O2M4.MinCover
import LeanWorkspace.Proofs.O2M4.CoverSucc
import LeanWorkspace.Proofs.O2M4.CoverUpper

open Matrix
open scoped BigOperators

theorem O2M4.magic_stabRank_mono_succ (n : ℕ) :
    O2.stabRank (O2.magic n) ≤ O2.stabRank (O2.magic (n + 1)) := by
  have coverSucc := O2M4.stabCover_at_stabRank (O2.magic (n + 1))
  have cover := O2M4.magic_cover_of_succ coverSucc
  exact O2M4.stabRank_le_of_cover (O2.magic n) cover
