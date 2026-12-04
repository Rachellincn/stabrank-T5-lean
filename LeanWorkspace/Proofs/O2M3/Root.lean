import LeanWorkspace.Proofs.O2M3.Defs
import LeanWorkspace.Proofs.O2M3.FiveData
import LeanWorkspace.Proofs.O2M3.Reduction
import LeanWorkspace.Proofs.O2M3.AvoidBad
import LeanWorkspace.Proofs.O2M3.ReflectFix
import LeanWorkspace.Proofs.O2M3.FilterLow
import LeanWorkspace.Proofs.O2M3.FilterFour
import LeanWorkspace.Proofs.O2M3.FilterFive
import LeanWorkspace.Proofs.O2M3.FinalNoFive

open O2 Matrix
open scoped BigOperators

open O2M3

private theorem map_parity_column {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (ρ : R →+* S) (imag : R) (b : Fin 2) :
    (fun x : Bits n => ρ (parityKet imag b x)) = parityKet (ρ imag) b := by
  funext x
  unfold parityKet
  split_ifs <;> simp only [map_pow, map_zero]

private theorem quadratic_support_card (u : Ket F 5) (hu : u ∈ quadraticRays 5) :
    ∃ d ≤ 5, (Finset.univ.filter fun x : Bits 5 => u x ≠ 0).card = 2 ^ d := by
  obtain ⟨d, pivot, base, dirs, phase, quad, hd, _, hbase, hdirs, rfl⟩ := hu
  let point (t : Bits d) : Bits 5 := base + ∑ j, t j • dirs j
  have hcoord : Function.LeftInverse (fun x j => x (pivot j)) point := by
    intro t
    funext j
    change base (pivot j) + (∑ k, t k • dirs k) (pivot j) = t j
    simp [hbase, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdirs, mul_ite]
  have hsupport : (Finset.univ.filter fun x : Bits 5 =>
      quadraticKet (256 : F) pivot base dirs phase quad x ≠ 0) = Finset.univ.image point := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      dsimp only [quadraticKet] at hx
      split at hx
      · rename_i heq
        exact ⟨fun j => x (pivot j), heq.symm⟩
      · exact (hx rfl).elim
    · rintro ⟨t, rfl⟩
      change (if point t = point (fun j => point t (pivot j)) then
        (256 : F) ^ (quadraticPhase phase quad (fun j => point t (pivot j))).val else 0) ≠ 0
      rw [hcoord t, ite_eq_left rfl]
      exact pow_ne_zero _ (by decide)
  refine ⟨d, hd, ?_⟩
  rw [hsupport, Finset.card_image_of_injective _ hcoord.injective, Finset.card_univ]
  simp [Bits, ZMod.card]

theorem O2M3.stabRank_T5_ge_6  :
    6 ≤ O2.stabRank (O2.magic 5) := by
  by_contra! hlt
  obtain ⟨g, hg, hi, hspan⟩ := rank_below_six_gives_independent_gaussian_atoms hlt
  obtain ⟨ρ, hρ⟩ := O2.fermat_prime_gaussian_reduction.2
  let imag : GaussianInt := ⟨0, 1⟩
  have himag : GaussianInt.toComplex imag = Complex.I := by
    simp [imag, GaussianInt.toComplex_def']
  change ρ imag = 256 at hρ
  let atoms : Fin 5 → Ket ℂ 5 := fun j x => (g j x : ℂ)
  let reduced : Fin 5 → Ket F 5 := fun j x => ρ (g j x)
  have hstab (j : Fin 5) : IsStab (atoms j) := by
    apply O2.quadratic_normal_form_is_stab
    rw [← himag]
    exact (O2.ring_map_chart_and_parity_quotient GaussianInt.toComplex imag).1 (g j) (hg j)
  have hquadratic (j : Fin 5) : reduced j ∈ quadraticRays 5 := by
    change IsQuadraticKet (256 : F) (reduced j)
    rw [← hρ]
    exact (O2.ring_map_chart_and_parity_quotient ρ imag).1 (g j) (hg j)
  have hsurvivors (j : Fin 5) : reduced j ∈ survivors := by
    have hfiltered : reduced j ∈ survivors ∨ ∃ label : SignedPauli 5,
        BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 (reduced j) = reduced j := by
      obtain ⟨d, hd, hcard⟩ := quadratic_support_card (reduced j) (hquadratic j)
      by_cases hsmall : d ≤ 3
      · apply quadratic_support_dimension_le_three (reduced j) (hquadratic j)
        rw [hcard]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hsmall
      · have hlarge : d = 4 ∨ d = 5 := by omega
        rcases hlarge with rfl | rfl
        · exact quadratic_support_dimension_four (reduced j) (hquadratic j) hcard
        · exact quadratic_support_dimension_five (reduced j) (hquadratic j) hcard
    rcases hfiltered with hsurvivor | ⟨label, hbad, hfix⟩
    · exact hsurvivor
    · exact (complex_five_cover_avoids_bad_paulis atoms hstab hspan j label hbad
        (finite_pauli_fix_reflects_to_complex ρ hρ (g j) (hg j) label hfix)).elim
  have hcolumns (b : Fin 2) : (fun x : Bits 5 => GaussianInt.toComplex (parityKet imag b x)) ∈
      Submodule.span ℂ (Set.range atoms) := by
    rw [map_parity_column, himag]
    exact hspan b
  obtain ⟨hfiniteSpan, hindependent⟩ :=
    reduce_small_quadratic_cover le_rfl ρ hρ g hg (parityKet imag) hcolumns
  apply independent_survivors_do_not_cover reduced hsurvivors (hindependent hi)
  intro b
  simpa only [map_parity_column, hρ] using hfiniteSpan b
