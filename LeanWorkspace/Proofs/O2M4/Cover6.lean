import LeanWorkspace.Proofs.O2M4.Defs
import LeanWorkspace.Proofs.O2M4.GenCriterion
import LeanWorkspace.Proofs.O2M4.PauliCast
import LeanWorkspace.Proofs.O2M4.Gen0
import LeanWorkspace.Proofs.O2M4.Gen1
import LeanWorkspace.Proofs.O2M4.Gen2
import LeanWorkspace.Proofs.O2M4.Gen3
import LeanWorkspace.Proofs.O2M4.Gen4
import LeanWorkspace.Proofs.O2M4.Gen5
import LeanWorkspace.Proofs.O2M4.MapAmplitudes
import LeanWorkspace.Proofs.O2M4.MagicExpansion

open Matrix
open scoped BigOperators

namespace O2M4

private theorem qpgAtom_isStab_of_certificate (j : Fin 6)
    (hcert : ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4)
      (sample : O2.Bits 6),
      LinearIndependent (ZMod 2) labels ∧
        qpgAtoms (⟨0, 1⟩ : GaussianInt) j sample ≠ 0 ∧
        ∀ g : Fin 6,
          O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
            (qpgAtoms (⟨0, 1⟩ : GaussianInt) j) = qpgAtoms (⟨0, 1⟩ : GaussianInt) j) :
    O2.IsStab (qpgAtoms Complex.I j) := by
  obtain ⟨labels, phase, sample, hind, hsample, hfix⟩ := hcert
  have hcast : (fun x => GaussianInt.toComplex (qpgAtoms (⟨0, 1⟩ : GaussianInt) j x)) =
      qpgAtoms Complex.I j := by
    funext x
    calc
      _ = qpgAtoms (GaussianInt.toComplex ⟨0, 1⟩) j x := by
        simp only [qpgAtoms]
        generalize j.val % 3 = index
        rcases index with _ | (_ | index) <;> split_ifs <;>
          simp only [map_mul, map_pow, map_neg, map_one, map_zero]
      _ = _ := qpg_gaussian_amplitudes_cast.1 j x
  refine isStab_of_independent_pauli_generators _ ?_ labels phase hind ?_
  · intro hzero
    apply hsample
    apply GaussianInt.toComplex_eq_zero.mp
    exact (congrFun hcast sample).trans (congrFun hzero sample)
  · intro g
    rw [← hcast]
    exact gaussian_pauli_fix_to_complex (labels g) (phase g) _ (hfix g)

end O2M4

theorem O2M4.magic6_stabCover  :
    O2.StabCover (O2.magic 6) 6 := by
  refine ⟨qpgAtoms Complex.I, ?_, ?_⟩
  · intro j
    apply qpgAtom_isStab_of_certificate
    fin_cases j
    · exact qpg_atom0_certificate
    · exact qpg_atom1_certificate
    · exact qpg_atom2_certificate
    · exact qpg_atom3_certificate
    · exact qpg_atom4_certificate
    · exact qpg_atom5_certificate
  · obtain ⟨c, hc⟩ := qpg_magic6_expansion
    rw [← hc]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (c j) (Submodule.subset_span (Set.mem_range_self j))
