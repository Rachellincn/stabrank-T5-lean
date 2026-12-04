import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.Projection
import LeanWorkspace.Proofs.O2M2.Slice

open O2 Matrix
open scoped BigOperators

private theorem representative_hermitian (kind : Fin 4) :
    (O2M2.representative kind).2.val % 2 =
      (dotProduct (O2M2.representative kind).1.1 (O2M2.representative kind).1.2).val := by
  have hdot : dotProduct (O2M2.representative kind).1.1 (O2M2.representative kind).1.2 = 0 := by
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro coord _
    by_cases hcoord : coord.val < (![0, 2, 4, 4] : Fin 4 → ℕ) kind
    · simp [O2M2.representative, hcoord, not_le_of_gt hcoord]
    · simp [O2M2.representative, hcoord]
  rw [hdot]
  change (if kind.val = 3 then (2 : ZMod 4) else 0).val % 2 = 0
  split <;> decide

theorem O2M2.canonical_branch_maps_stabilizer_or_zero (kind : Fin 4) (s : O2.Ket ℂ 5) (hs : O2.IsStab s) :
    branch Complex.I kind s = 0 ∨ O2.IsStab (branch Complex.I kind s) := by
  simp only [branch, LinearMap.comp_apply]
  rcases pauli_negative_projection_is_stabilizer_or_zero
      (representative kind).1 (representative kind).2 (representative_hermitian kind) s hs with
    hzero | hstab
  · left
    rw [hzero, map_zero]
  · exact affine_slice_is_stabilizer_or_zero _ _ _ hstab
