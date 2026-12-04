import LeanWorkspace.Proofs.O2M3.Defs
import LeanWorkspace.Proofs.O2M3.Prune
import LeanWorkspace.Proofs.O2M3.FiniteCut
import LeanWorkspace.Proofs.O2M3.Branch0
import LeanWorkspace.Proofs.O2M3.Branch1
import LeanWorkspace.Proofs.O2M3.Branch2
import LeanWorkspace.Proofs.O2M3.Branch3
import LeanWorkspace.Proofs.O2M3.Branch4
import LeanWorkspace.Proofs.O2M3.Branch5
import LeanWorkspace.Proofs.O2M3.Branch6
import LeanWorkspace.Proofs.O2M3.Branch7
import LeanWorkspace.Proofs.O2M3.Branch8

open O2 Matrix
open scoped BigOperators

private theorem O2M3.no_four_cover_of_certificate (columns : Fin 2 → Ket F 4)
    (certificate : ∃ cuts : Finset (Cut 3),
      (∀ cut ∈ cuts, HermitianPauli cut.label ∧
        ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ columns) 3) ∧
      ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
        O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} columns 4) :
    ¬ Covered (quadraticRays 4) columns 4 := by
  obtain ⟨cuts, hcuts, hrestricted⟩ := certificate
  rintro ⟨atoms, hcard, hpool, hspan⟩
  apply hrestricted
  refine ⟨atoms, hcard, ?_, hspan⟩
  intro u hu
  refine ⟨hpool hu, ?_⟩
  intro cut hcut hfixed
  obtain ⟨hhermitian, hno_three⟩ := hcuts cut hcut
  have hzero : negativeBranch 256 cut u = 0 := by
    simp only [negativeBranch, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hfixed, sub_self, map_zero]
  exact hno_three (erase_annihilated_atom (negativeBranch 256 cut) (quadraticRays 3)
    columns atoms hcard hspan u hu hzero
    (fun v hv => finite_cut_is_quadratic_ray_or_zero cut hhermitian v (hpool hv)))

theorem O2M3.canonical_branches_have_no_four_cover (kind : Fin 9) :
    ¬ Covered (quadraticRays 4) (branchColumns (256 : F) kind) 4 := by
  apply no_four_cover_of_certificate
  fin_cases kind
  · exact branch_0_certificate
  · exact branch_1_certificate
  · exact branch_2_certificate
  · exact branch_3_certificate
  · exact branch_4_certificate
  · exact branch_5_certificate
  · exact branch_6_certificate
  · exact branch_7_certificate
  · exact branch_8_certificate
