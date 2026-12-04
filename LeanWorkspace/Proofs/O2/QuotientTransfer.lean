import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.MapChartQuotient
import LeanWorkspace.Proofs.O2.MinorAlphabet

open Matrix
open scoped BigOperators

open O2

private theorem quadraticKet_mem_phaseAlphabet {n : ℕ} {ket : Ket GaussianInt n}
    (hket : IsQuadraticKet (⟨0, 1⟩ : GaussianInt) ket) (coord : Bits n) :
    ket coord ∈ insert 0 (Set.range (fun exponent : Fin 4 => (⟨0, 1⟩ : GaussianInt)^exponent.val)) := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, _, _, _, _, rfl⟩ := hket
  simp only [quadraticKet]
  split_ifs
  · apply Set.mem_insert_of_mem
    let exponent : Fin 4 :=
      ⟨_, ZMod.val_lt (quadraticPhase phase quad (fun index => coord (pivot index)))⟩
    exact Set.mem_range_self exponent
  · exact Set.mem_insert _ _

theorem O2.transfer_projective_obstructions {n : ℕ} (ρ : GaussianInt →+* ZMod 65537) (hρ : ρ ⟨0, 1⟩ = 256) (u v : Ket GaussianInt (n+1)) (hu : IsQuadraticKet (⟨0, 1⟩ : GaussianInt) u) (hv : IsQuadraticKet (⟨0, 1⟩ : GaussianInt) v) :
    let uc : Ket ℂ (n+1) := fun x => (u x : ℂ)
let vc : Ket ℂ (n+1) := fun x => (v x : ℂ)
let uf : Ket (ZMod 65537) (n+1) := fun x => ρ (u x)
let vf : Ket (ZMod 65537) (n+1) := fun x => ρ (v x)
(quotientKet Complex.I uc = 0 → quotientKet 256 uf = 0) ∧
(MinorsZero (quotientKet Complex.I uc) (quotientKet Complex.I vc) →
  MinorsZero (quotientKet 256 uf) (quotientKet 256 vf)) ∧
(MinorsZero uf vf → MinorsZero uc vc) := by
  dsimp only
  have himag : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  have complexQuotient :=
    (ring_map_chart_and_parity_quotient GaussianInt.toComplex (⟨0, 1⟩ : GaussianInt)).2 (n := n)
  have reducedQuotient :=
    (ring_map_chart_and_parity_quotient ρ (⟨0, 1⟩ : GaussianInt)).2 (n := n)
  rw [himag] at complexQuotient
  rw [hρ] at reducedQuotient
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    funext coord
    rw [← reducedQuotient u coord]
    have hzeroGaussian : quotientKet (⟨0, 1⟩ : GaussianInt) u coord = 0 := by
      apply GaussianInt.toComplex_injective
      rw [complexQuotient, map_zero]
      exact congrFun hzero coord
    rw [hzeroGaussian, map_zero, Pi.zero_apply]
  · intro hminors coord other
    rw [← reducedQuotient u coord, ← reducedQuotient v other,
      ← reducedQuotient u other, ← reducedQuotient v coord, ← map_mul, ← map_mul]
    apply congrArg ρ
    apply GaussianInt.toComplex_injective
    simpa only [map_mul, complexQuotient] using hminors coord other
  · intro hminors coord other
    have hminorGaussian := reduction_reflects_phase_alphabet_minors ρ hρ
      (u coord) (v other) (u other) (v coord)
      (quadraticKet_mem_phaseAlphabet hu coord) (quadraticKet_mem_phaseAlphabet hv other)
      (quadraticKet_mem_phaseAlphabet hu other) (quadraticKet_mem_phaseAlphabet hv coord)
      (hminors coord other)
    simpa only [map_mul] using congrArg GaussianInt.toComplex hminorGaussian
