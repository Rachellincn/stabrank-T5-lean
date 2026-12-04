import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

theorem O2M2.branch_quotient_commutes_with_ring_maps {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (imag : R) (kind : Fin 4) :
    (∀ b x, ρ (target imag kind b x) = target (ρ imag) kind b x) ∧
  ∀ u x, ρ (branchQuotient imag kind u x) = branchQuotient (ρ imag) kind (fun y => ρ (u y)) x := by
  have mapParity (parity : Fin 2) (coord : Bits 5) :
      ρ (parityKet imag parity coord) = parityKet (ρ imag) parity coord := by
    unfold parityKet
    split_ifs <;> simp only [map_pow, map_zero]
  have mapTarget (parity : Fin 2) (coord : Bits 4) :
      ρ (target imag kind parity coord) = target (ρ imag) kind parity coord := by
    simp only [target, branch, restrictPlane, pauliLinear, LinearMap.comp_apply,
      LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.id_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, map_sub, map_mul, map_pow, map_neg, map_one,
      mapParity]
  refine ⟨mapTarget, ?_⟩
  intro ket coord
  simp only [branchQuotient, quotientPair, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, map_sub, map_mul, mapTarget]
