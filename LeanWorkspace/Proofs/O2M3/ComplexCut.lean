import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

private def pivotPerm {n : ℕ} (pivot : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv n).trans (finSuccEquiv' pivot).symm

private theorem cons_comp_pivotPerm {n : ℕ} (pivot : Fin (n + 1)) (head : ZMod 2)
    (point : Bits n) : Fin.cons head point ∘ (pivotPerm pivot).symm = pivot.insertNth head point := by
  funext index
  obtain ⟨index, rfl⟩ := (pivotPerm pivot).surjective index
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun tailIndex => ?_) index
  · simp [pivotPerm]
  · simp [pivotPerm]

theorem O2M3.complex_cut_preserves_stabilizer_or_zero {n : ℕ} (cut : Cut n) (hcut : HermitianPauli cut.label) (u : O2.Ket ℂ (n + 1)) (hu : O2.IsStab u) :
    negativeBranch Complex.I cut u = 0 ∨ O2.IsStab (negativeBranch Complex.I cut u) := by
  let project : Ket ℂ (n + 1) →ₗ[ℂ] Ket ℂ (n + 1) :=
    LinearMap.id - O2M2.pauliLinear Complex.I cut.label.1 cut.label.2
  let projected := project u
  have hprojected : projected = 0 ∨ IsStab projected :=
    O2M2.pauli_negative_projection_is_stabilizer_or_zero cut.label.1 cut.label.2 hcut u hu
  rcases hprojected with hzero | hstab
  · left
    simp only [negativeBranch, LinearMap.comp_apply]
    dsimp only [projected, project] at hzero
    rw [hzero, map_zero]
  · let reordered := O2M2.localClifford (pivotPerm cut.pivot) 0 projected
    have hreordered : IsStab reordered :=
      O2M2.local_clifford_preserves_stabilizer (pivotPerm cut.pivot) 0 projected hstab
    have hbranch : negativeBranch Complex.I cut u = O2M2.restrictPlane cut.tail cut.offset reordered := by
      funext point
      change projected (cut.pivot.insertNth (cut.offset + dotProduct cut.tail point) point) =
        reordered (Fin.cons (cut.offset + dotProduct cut.tail point) point)
      simp [reordered, O2M2.localClifford, cons_comp_pivotPerm]
    rw [hbranch]
    exact O2M2.affine_slice_is_stabilizer_or_zero cut.tail cut.offset reordered hreordered
