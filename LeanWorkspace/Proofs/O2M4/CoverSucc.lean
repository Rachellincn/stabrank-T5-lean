import LeanWorkspace.Proofs.O2M4.Defs
import LeanWorkspace.Proofs.O2M4.BasisAtom
import LeanWorkspace.Proofs.O2M4.SliceStab
import LeanWorkspace.Proofs.O2M4.SliceMagic
import LeanWorkspace.Proofs.O2M4.ProjectCover

open Matrix
open scoped BigOperators

theorem O2M4.magic_cover_of_succ {n k : ℕ} (h : O2.StabCover (O2.magic (n + 1)) k) :
    O2.StabCover (O2.magic n) k := by
  have hcover := cover_map_of_stabilizer_or_zero (lastZero (n := n))
    lastZero_stabilizer_or_zero (Pi.basisFun ℂ (O2.Bits n) 0)
    (computational_basis_isStab (0 : O2.Bits n)) (O2.magic (n + 1)) h
  obtain ⟨hscalar, hslice⟩ := lastZero_magic n
  rw [hslice] at hcover
  obtain ⟨atoms, hAtoms, hspan⟩ := hcover
  exact ⟨atoms, hAtoms, ((Submodule.span ℂ (Set.range atoms)).smul_mem_iff hscalar).mp hspan⟩
