import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

theorem O2.fermat_prime_gaussian_reduction  :
    Nat.Prime 65537 ∧ ∃ ρ : GaussianInt →+* ZMod 65537, ρ ⟨0, 1⟩ = 256 := by
  constructor
  · change (Nat.fermatNumber 4).Prime
    apply Nat.pepin_primality
    change (3 : ZMod 65537) ^ 32768 = -1
    decide
  · have hroot : (256 : ZMod 65537) * 256 = ((-1 : ℤ) : ZMod 65537) := by
      decide
    refine ⟨Zsqrtd.lift ⟨256, hroot⟩, ?_⟩
    simp [Zsqrtd.lift_apply_apply]
