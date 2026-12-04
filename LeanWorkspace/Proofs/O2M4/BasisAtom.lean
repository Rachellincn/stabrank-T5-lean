import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

theorem O2M4.computational_basis_isStab {n : ℕ} (x : O2.Bits n) :
    O2.IsStab (Pi.basisFun ℂ (O2.Bits n) x) := by
  refine ⟨(Pi.basisFun ℂ (O2.Bits n)).ne_zero x,
    LinearMap.range (LinearMap.inr (ZMod 2) (O2.Bits n) (O2.Bits n)), ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective]
    exact (Module.finrank_pi (ZMod 2)).trans (Fintype.card_fin n)
  · rintro _ ⟨mask, rfl⟩
    let parity := dotProduct mask x
    let phase : ZMod 4 := (2 * parity.val : ℕ)
    have hphase : Complex.I ^ phase.val * (-1 : ℂ) ^ parity.val = 1 := by
      have hparity : parity.val < 2 := ZMod.val_lt parity
      have hval : phase.val = 2 * parity.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * parity.val < 4)]
      rw [hval, pow_mul, Complex.I_sq, ← mul_pow]
      simp
    refine ⟨phase, ?_⟩
    rw [LinearMap.inr_apply]
    funext y
    simp only [O2.pauli, add_zero, Pi.basisFun_apply]
    by_cases hy : y = x
    · subst y
      rw [hphase, one_mul]
    · rw [Pi.single_eq_of_ne hy, mul_zero]
