import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.ComplexObstruction
import LeanWorkspace.Proofs.O2M2.QuotientDimension

open O2 Matrix
open scoped BigOperators

open O2M2

private theorem zeroPointAtom_isStab :
    IsStab (quadraticKet Complex.I (Fin.elim0 : Fin 0 → Fin 4) 0 0 0 0) := by
  apply O2.quadratic_normal_form_is_stab
  refine ⟨0, Fin.elim0, 0, 0, 0, 0, Nat.zero_le 4, ?_, ?_, ?_, rfl⟩ <;>
    intro index <;> exact Fin.elim0 index

theorem O2M2.projected_plane_has_no_three_atom_cover (kind : Fin 4) (atoms : Fin 3 → O2.Ket ℂ 4) (hs : ∀ j, atoms j = 0 ∨ O2.IsStab (atoms j)) :
    ¬ ∀ b : Fin 2, target Complex.I kind b ∈ Submodule.span ℂ (Set.range atoms) := by
  classical
  intro hspan
  have hrepresentative (index : Fin 3) :
      ∃ (gaussian : Ket GaussianInt 4) (scale : ℂ), IsQuadraticKet ⟨0, 1⟩ gaussian ∧
        atoms index = scale • (fun point => (gaussian point : ℂ)) := by
    rcases hs index with hzero | hstab
    · obtain ⟨_, gaussian, _, hquadratic, _⟩ :=
        O2.stab_has_quadratic_normal_form _ zeroPointAtom_isStab
      exact ⟨gaussian, 0, hquadratic, by simp [hzero]⟩
    · obtain ⟨scale, gaussian, _, hquadratic, hscale⟩ :=
        O2.stab_has_quadratic_normal_form (atoms index) hstab
      exact ⟨gaussian, scale, hquadratic, hscale⟩
  choose gaussian scale hquadratic hscale using hrepresentative
  let normalized : Fin 3 → Ket ℂ 4 := fun index point => (gaussian index point : ℂ)
  have hsub : Submodule.span ℂ (Set.range atoms) ≤ Submodule.span ℂ (Set.range normalized) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨index, rfl⟩
    rw [hscale index]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self index))
  have hnormalized (parity : Fin 2) :
      target Complex.I kind parity ∈ Submodule.span ℂ (Set.range normalized) :=
    hsub (hspan parity)
  have obstruction (first second third : Fin 3) :=
    complex_branch_has_no_zero_or_triple kind (gaussian first) (gaussian second) (gaussian third)
      (hquadratic first) (hquadratic second) (hquadratic third)
  have hpivot := (obstruction 0 1 2).1
  have hnonzero (index : Fin 3) : branchQuotient Complex.I kind (normalized index) ≠ 0 :=
    (obstruction index index index).2.1
  have hminors := (two_column_cover_quotient_rank_bound (target Complex.I kind) (pivotRows kind)
    hpivot normalized hnormalized).2.2 (by decide)
  have noPair (first second : Fin 3) (hne : first ≠ second)
      (hpair : MinorsZero (normalized first) (normalized second)) : False := by
    have hsecond : normalized second ≠ 0 := by
      intro hzero
      exact hnonzero second (by rw [hzero, map_zero])
    let remaining : Fin 2 → Ket ℂ 4 := normalized ∘ first.succAbove
    have hmem {index : Fin 3} (hindex : index ≠ first) :
        normalized index ∈ Submodule.span ℂ (Set.range remaining) := by
      obtain ⟨other, rfl⟩ := Fin.exists_succAbove_eq hindex
      exact Submodule.subset_span (Set.mem_range_self other)
    have hsubset : Submodule.span ℂ (Set.range normalized) ≤
        Submodule.span ℂ (Set.range remaining) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨index, rfl⟩
      by_cases hindex : index = first
      · subst index
        obtain ⟨scalar, hscalar⟩ := (O2.zero_minors_iff_scalar_multiple _ _ hsecond).mp hpair
        rw [hscalar]
        exact Submodule.smul_mem _ _ (hmem hne.symm)
      · exact hmem hindex
    have hremaining (parity : Fin 2) :
        target Complex.I kind parity ∈ Submodule.span ℂ (Set.range remaining) :=
      hsubset (hnormalized parity)
    exact hnonzero (first.succAbove 0)
      ((two_column_cover_quotient_rank_bound (target Complex.I kind) (pivotRows kind)
        hpivot remaining hremaining).2.1 (by decide) 0)
  rcases (obstruction 0 1 2).2.2 (hminors 0 1) (hminors 0 2) with hpair | hpair | hpair
  · exact noPair 0 1 (by decide) hpair
  · exact noPair 0 2 (by decide) hpair
  · exact noPair 1 2 (by decide) hpair
