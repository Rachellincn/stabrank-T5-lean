import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.AllAtoms
import LeanWorkspace.Proofs.O2M2.Transport
import LeanWorkspace.Proofs.O2M2.NoThree
import LeanWorkspace.Proofs.O2M2.BranchAtoms

open O2 Matrix
open scoped BigOperators

open O2M2

theorem O2M2.five_qubit_no_small_pauli_cover  :
    ¬ O2.StabCover (O2.magic 5) 4 := by
  intro hcover
  obtain ⟨gaussian, hquadratic, heven, hodd⟩ := O2.pauli_cover_gives_gaussian_plane_cover hcover
  let atoms : Fin 4 → Ket ℂ 5 := fun index point => (gaussian index point : ℂ)
  have himag : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  have hstab (index : Fin 4) : IsStab (atoms index) := by
    apply O2.quadratic_normal_form_is_stab
    rw [← himag]
    exact (O2.ring_map_chart_and_parity_quotient GaussianInt.toComplex
      (⟨0, 1⟩ : GaussianInt)).1 (gaussian index) (hquadratic index)
  have hparity (parity : Fin 2) :
      parityKet Complex.I parity ∈ Submodule.span ℂ (Set.range atoms) := by
    fin_cases parity
    · exact heven
    · exact hodd
  obtain ⟨label, phase, hweights, hfix⟩ :=
    O2M2.every_five_qubit_stabilizer_has_good_pauli (atoms 0) (hstab 0)
  obtain ⟨kind, transformed, htransformed, hplane, hfixed⟩ :=
    O2M2.move_stabilizer_cover_to_canonical_branch atoms hstab hparity label phase hweights hfix
  have hzero : branch Complex.I kind (transformed 0) = 0 := by
    simp [branch, hfixed]
  let projected : Fin 3 → Ket ℂ 4 :=
    fun index => branch Complex.I kind (transformed index.succ)
  have hprojected (index : Fin 3) : projected index = 0 ∨ IsStab (projected index) :=
    O2M2.canonical_branch_maps_stabilizer_or_zero kind _ (htransformed index.succ)
  apply O2M2.projected_plane_has_no_three_atom_cover kind projected hprojected
  intro parity
  have hmem : target Complex.I kind parity ∈
      Submodule.span ℂ (branch Complex.I kind '' Set.range transformed) := by
    rw [← Submodule.map_span]
    exact ⟨parityKet Complex.I parity, hplane parity, rfl⟩
  refine (Submodule.span_le.mpr ?_) hmem
  rintro _ ⟨_, ⟨index, rfl⟩, rfl⟩
  induction index using Fin.cases with
  | zero =>
      rw [hzero]
      exact Submodule.zero_mem _
  | succ index => exact Submodule.subset_span (Set.mem_range_self index)
