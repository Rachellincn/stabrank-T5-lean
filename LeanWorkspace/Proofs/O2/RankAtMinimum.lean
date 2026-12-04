import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

theorem O2.stab_rank_of_minimal_cover {n k : ℕ} (s : Ket ℂ n) (hupper : StabCover s k) (hlower : ∀ j < k, ¬ StabCover s j) :
    stabRank s = k := by
  unfold stabRank
  apply IsLeast.csInf_eq
  refine ⟨hupper, ?_⟩
  intro j hcover
  exact Nat.le_of_not_gt (fun hlt => hlower j hlt hcover)
