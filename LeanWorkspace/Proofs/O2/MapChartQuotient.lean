import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

private theorem map_parityKet_apply {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (imag : R) {n : ℕ} (parity : Fin 2) (coord : Bits n) :
    ρ (parityKet imag parity coord) = parityKet (ρ imag) parity coord := by
  unfold parityKet
  split_ifs <;> simp only [map_pow, map_zero]

theorem O2.ring_map_chart_and_parity_quotient {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (imag : R) :
    (∀ {n : ℕ} (u : Ket R n), IsQuadraticKet imag u → IsQuadraticKet (ρ imag) (fun x => ρ (u x))) ∧
(∀ {n : ℕ} (u : Ket R (n+1)) (x : Bits (n+1)),
  ρ (quotientKet imag u x) = quotientKet (ρ imag) (fun y => ρ (u y)) x) := by
  constructor
  · intro n u chart
    obtain ⟨dim, pivot, base, dirs, phase, quad, hdim, hpivot, hbase, hdirs, rfl⟩ := chart
    refine ⟨dim, pivot, base, dirs, phase, quad, hdim, hpivot, hbase, hdirs, ?_⟩
    funext coord
    simp only [quadraticKet]
    split_ifs <;> simp only [map_pow, map_zero]
  · intro n u x
    simp only [quotientKet, LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
      map_sub, map_mul, map_parityKet_apply]
