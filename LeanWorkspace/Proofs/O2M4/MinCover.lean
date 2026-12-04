import LeanWorkspace.Proofs.O2M4.Defs
import LeanWorkspace.Proofs.O2M4.BasisAtom

open Matrix
open scoped BigOperators

theorem O2M4.stabCover_at_stabRank {n : ℕ} (s : O2.Ket ℂ n) :
    O2.StabCover s (O2.stabRank s) := by
  have hnonempty : {k | O2.StabCover s k}.Nonempty := by
    let index := Fintype.equivFin (O2.Bits n)
    refine ⟨Fintype.card (O2.Bits n), (Pi.basisFun ℂ (O2.Bits n)) ∘ index.symm, ?_, ?_⟩
    · intro j
      exact O2M4.computational_basis_isStab (index.symm j)
    · rw [Set.range_comp, index.symm.range_eq_univ, Set.image_univ,
        (Pi.basisFun ℂ (O2.Bits n)).span_eq]
      exact Submodule.mem_top
  exact Nat.sInf_mem hnonempty
