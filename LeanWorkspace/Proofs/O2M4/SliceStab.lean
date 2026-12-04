import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

theorem O2M4.lastZero_stabilizer_or_zero {n : ℕ} (s : O2.Ket ℂ (n + 1)) (hs : O2.IsStab s) :
    lastZero s = 0 ∨ O2.IsStab (lastZero s) := by
  let perm := (finRotate (n + 1)).symm
  let reordered := O2M2.localClifford perm 0 s
  have hstab : O2.IsStab reordered :=
    O2M2.local_clifford_preserves_stabilizer perm 0 s hs
  have hslice : lastZero s = O2M2.restrictPlane 0 0 reordered := by
    funext x
    change s (Fin.snoc x (0 : ZMod 2)) =
      reordered (Fin.cons (0 + dotProduct (0 : O2.Bits n) x) x)
    simp [reordered, perm, O2M2.localClifford, Fin.snoc_eq_cons_rotate, Function.comp_def]
  rw [hslice]
  exact O2M2.affine_slice_is_stabilizer_or_zero 0 0 reordered hstab
