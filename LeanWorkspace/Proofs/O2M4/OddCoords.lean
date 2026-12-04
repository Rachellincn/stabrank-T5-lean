import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

theorem O2M4.qpg_odd_coordinates  :
    ∀ x : O2.Bits 6, 2 * (⟨0, 1⟩ : GaussianInt) * O2.parityKet (⟨0, 1⟩ : GaussianInt) 1 x =
  4 * qpgAtoms (⟨0, 1⟩ : GaussianInt) 3 x +
  ((⟨0, 1⟩ : GaussianInt) - 1) * qpgAtoms (⟨0, 1⟩ : GaussianInt) 4 x +
  (-1 - (⟨0, 1⟩ : GaussianInt)) * qpgAtoms (⟨0, 1⟩ : GaussianInt) 5 x := by
  decide +kernel
