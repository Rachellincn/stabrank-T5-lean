import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

theorem O2.magic_parity_expansion (n : ℕ) :
    invSqrtTwo ≠ 0 ∧ omega ^ 2 = Complex.I ∧
  magic n = (invSqrtTwo : ℂ)^n • (parityKet Complex.I 0 + omega • parityKet Complex.I 1) := by
  have sqrt_sq : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have inv_sq : (invSqrtTwo : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [invSqrtTwo, Complex.ofReal_inv, inv_pow, sqrt_sq]
  have omega_sq : omega ^ 2 = Complex.I := by
    rw [omega, mul_pow, inv_sq]
    linear_combination (2 : ℂ)⁻¹ * Complex.I_sq
  refine ⟨inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num))), omega_sq, ?_⟩
  funext bits
  change (invSqrtTwo : ℂ)^n * omega ^ weight bits =
    (invSqrtTwo : ℂ)^n * (parityKet Complex.I 0 bits + omega * parityKet Complex.I 1 bits)
  congr 1
  have split_weight : weight bits = 2 * (weight bits / 2) + weight bits % 2 := by omega
  calc
    omega ^ weight bits = Complex.I ^ (weight bits / 2) * omega ^ (weight bits % 2) := by
      conv_lhs => rw [split_weight]
      rw [pow_add, pow_mul, omega_sq]
    _ = _ := by
      have parity_cases : weight bits % 2 = 0 ∨ weight bits % 2 = 1 := by omega
      rcases parity_cases with even | odd
      · simp [parityKet, even]
      · simp [parityKet, odd, mul_comm]
