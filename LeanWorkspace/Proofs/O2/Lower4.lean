import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.CoverPlane
import LeanWorkspace.Proofs.O2.SmallQuotient
import LeanWorkspace.Proofs.O2.FiniteImag
import LeanWorkspace.Proofs.O2.MapChartQuotient
import LeanWorkspace.Proofs.O2.QuotientTransfer
import LeanWorkspace.Proofs.O2.Nonzero4
import LeanWorkspace.Proofs.O2.Collision4
import LeanWorkspace.Proofs.O2.MinorSpan

open Matrix
open scoped BigOperators

open O2

private theorem span_succAbove_eq_of_minors {n k : ℕ} (atoms : Fin (k + 1) → Ket ℂ n)
    {first second : Fin (k + 1)} (hne : first ≠ second) (hnz : atoms second ≠ 0)
    (hminors : MinorsZero (atoms first) (atoms second)) :
    Submodule.span ℂ (Set.range (atoms ∘ first.succAbove)) =
      Submodule.span ℂ (Set.range atoms) := by
  have memSpan {index : Fin (k + 1)} (hindex : index ≠ first) :
      atoms index ∈ Submodule.span ℂ (Set.range (atoms ∘ first.succAbove)) := by
    obtain ⟨other, rfl⟩ := Fin.exists_succAbove_eq hindex
    exact Submodule.subset_span (Set.mem_range_self other)
  refine le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _)) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨index, rfl⟩
  by_cases hindex : index = first
  · subst index
    obtain ⟨coeff, hcoeff⟩ := (zero_minors_iff_scalar_multiple _ _ hnz).mp hminors
    rw [hcoeff]
    exact Submodule.smul_mem _ _ (memSpan hne.symm)
  · exact memSpan hindex

theorem O2.four_qubit_no_small_pauli_cover (k : ℕ) (hk : k < 4) :
    ¬ StabCover (magic 4) k := by
  intro hcover
  obtain ⟨gaussian, hquadratic, heven, hodd⟩ := pauli_cover_gives_gaussian_plane_cover hcover
  obtain ⟨_, ρ, hρ⟩ := fermat_prime_gaussian_reduction
  let atoms : Fin k → Ket ℂ 4 := fun index point => (gaussian index point : ℂ)
  let reduced : Fin k → Ket (ZMod 65537) 4 := fun index point => ρ (gaussian index point)
  have hreduced (index : Fin k) : IsQuadraticKet 256 (reduced index) := by
    simpa only [reduced, hρ] using
      (ring_map_chart_and_parity_quotient ρ (⟨0, 1⟩ : GaussianInt)).1
        (gaussian index) (hquadratic index)
  have transfer (first second : Fin k) :=
    transfer_projective_obstructions (n := 3) ρ hρ (gaussian first) (gaussian second)
      (hquadratic first) (hquadratic second)
  have hnonzero (index : Fin k) : quotientKet Complex.I (atoms index) ≠ 0 := by
    intro hzero
    exact four_qubit_quotient_nonzero (reduced index) (hreduced index)
      ((transfer index index).1 hzero)
  obtain ⟨hsize, hzero, hminors⟩ :=
    small_parity_cover_has_small_quotient (n := 3) Complex.I atoms heven hodd
  rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
  · exact hnonzero 0 (hzero (by decide) 0)
  · have projectedMinors (first second : Fin 3) :
        MinorsZero (quotientKet 256 (reduced first)) (quotientKet 256 (reduced second)) :=
      (transfer first second).2.1 (hminors (by decide) first second)
    have noPair (first second : Fin 3) (hne : first ≠ second)
        (hpair : MinorsZero (reduced first) (reduced second)) : False := by
      have hnz : atoms second ≠ 0 := by
        intro h
        exact hnonzero second (by rw [h, map_zero])
      have hspan := span_succAbove_eq_of_minors atoms hne hnz ((transfer first second).2.2 hpair)
      have heven' : parityKet Complex.I 0 ∈
          Submodule.span ℂ (Set.range (atoms ∘ first.succAbove)) := by
        rw [hspan]
        exact heven
      have hodd' : parityKet Complex.I 1 ∈
          Submodule.span ℂ (Set.range (atoms ∘ first.succAbove)) := by
        rw [hspan]
        exact hodd
      have hzero' := (small_parity_cover_has_small_quotient (n := 3) Complex.I
        (atoms ∘ first.succAbove) heven' hodd').2.1
      exact hnonzero (first.succAbove 0) (hzero' (by decide) 0)
    rcases four_qubit_projective_class_bound (reduced 0) (reduced 1) (reduced 2)
        (hreduced 0) (hreduced 1) (hreduced 2) (projectedMinors 0 1) (projectedMinors 0 2) with
      hpair | hpair | hpair
    · exact noPair 0 1 (by decide) hpair
    · exact noPair 0 2 (by decide) hpair
    · exact noPair 1 2 (by decide) hpair
