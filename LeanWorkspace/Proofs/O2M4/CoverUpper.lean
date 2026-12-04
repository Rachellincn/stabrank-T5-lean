import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

theorem O2M4.stabRank_le_of_cover {n k : ℕ} (s : O2.Ket ℂ n) (hs : O2.StabCover s k) :
    O2.stabRank s ≤ k := by
  unfold O2.stabRank
  exact Nat.sInf_le hs
