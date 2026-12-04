import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

theorem O2M4.qpg_gaussian_amplitudes_cast  :
    (∀ (j : Fin 6) (x : O2.Bits 6), (qpgAtoms (⟨0, 1⟩ : GaussianInt) j x : ℂ) = qpgAtoms Complex.I j x) ∧
  (∀ (b : Fin 2) (x : O2.Bits 6),
    (O2.parityKet (⟨0, 1⟩ : GaussianInt) b x : ℂ) = O2.parityKet Complex.I b x) := by
  have himag : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  exact ⟨fun j x => congrArg (fun imag => qpgAtoms imag j x) himag,
    fun b x => congrArg (fun imag => O2.parityKet imag b x) himag⟩
