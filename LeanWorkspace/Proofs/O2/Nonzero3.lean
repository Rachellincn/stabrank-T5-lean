import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

private def phaseParity : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

private def paritySign (bit : ZMod 2) : ZMod 65537 := (-1) ^ bit.val

private theorem paritySign_add (left right : ZMod 2) :
    paritySign (left + right) = paritySign left * paritySign right := by
  revert left right
  decide

private theorem phase_power_sq (angle : ZMod 4) :
    ((256 : ZMod 65537) ^ angle.val) ^ 2 = paritySign (phaseParity angle) := by
  revert angle
  decide

private theorem quadraticPhase_sq {dim : ℕ} (phase : Fin dim → ZMod 4)
    (quad : Fin dim → Fin dim → ZMod 2) (coord : Bits dim) :
    ((256 : ZMod 65537) ^ (quadraticPhase phase quad coord).val) ^ 2 =
      paritySign (∑ index, phaseParity (phase index) * coord index) := by
  rw [phase_power_sq]
  congr 1
  simp only [quadraticPhase, map_add, map_mul, map_sum, map_natCast, map_ofNat,
    ZMod.natCast_zmod_val, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

private theorem quadratic_square_relation {n : ℕ} {u : Ket (ZMod 65537) n}
    (hu : IsQuadraticKet (256 : ZMod 65537) u) {x₀ x₁ x₂ x₃ : Bits n}
    (hadd : x₀ + x₃ = x₁ + x₂) (hz₀ : u x₀ ≠ 0) (hz₁ : u x₁ ≠ 0)
    (hz₂ : u x₂ ≠ 0) (hz₃ : u x₃ ≠ 0) :
    u x₀ ^ 2 * u x₃ ^ 2 = u x₁ ^ 2 * u x₂ ^ 2 := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, _, _, _, _, rfl⟩ := hu
  let linearPhase (point : Bits n) := ∑ index, phaseParity (phase index) * point (pivot index)
  have square (point : Bits n) (hnz : quadraticKet (256 : ZMod 65537)
      pivot base dirs phase quad point ≠ 0) :
      quadraticKet (256 : ZMod 65537) pivot base dirs phase quad point ^ 2 =
        paritySign (linearPhase point) := by
    have hsupport : point = base + ∑ index, point (pivot index) • dirs index := by
      by_contra h
      exact hnz (by simp only [quadraticKet, ite_eq_right h])
    simpa only [quadraticKet, ite_eq_left hsupport, linearPhase] using
      quadraticPhase_sq phase quad (fun index => point (pivot index))
  have hproduct (left right : Bits n) :
      paritySign (linearPhase left) * paritySign (linearPhase right) =
        paritySign (linearPhase (left + right)) := by
    rw [← paritySign_add]
    congr 1
    simp only [linearPhase, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [square x₀ hz₀, square x₁ hz₁, square x₂ hz₂, square x₃ hz₃,
    hproduct, hproduct, hadd]

private theorem modulus_prime : Nat.Prime 65537 := by
  change (Nat.fermatNumber 4).Prime
  apply Nat.pepin_primality
  change (3 : ZMod 65537) ^ 32768 = -1
  decide

private theorem coeff_squares_ne
    {coeff : ZMod 65537} (hnz : coeff ≠ 0) : coeff ^ 2 ≠ (coeff * 256) ^ 2 := by
  have himag : (1 : ZMod 65537) ≠ 256 ^ 2 := by decide
  have : Fact (Nat.Prime 65537) := ⟨modulus_prime⟩
  intro heq
  rw [mul_pow] at heq
  have hcancel : coeff ^ 2 * 1 = coeff ^ 2 * 256 ^ 2 := by simpa only [mul_one] using heq
  exact himag (mul_left_cancel₀ (pow_ne_zero _ hnz) hcancel)

theorem O2.three_qubit_quotient_nonzero (u : Ket (ZMod 65537) 3) (hu : IsQuadraticKet (256 : ZMod 65537) u) :
    quotientKet 256 u ≠ 0 := by
  have imag_ne_zero : (256 : ZMod 65537) ≠ 0 := by decide
  have : Fact (Nat.Prime 65537) := ⟨modulus_prime⟩
  intro hzero
  have hanchor : (Pi.single (0 : Fin 3) 1 : Bits 3) = ![1, 0, 0] := by decide
  have hparity (point : Bits 3) :
      u point = u 0 * parityKet 256 0 point + u ![1, 0, 0] * parityKet 256 1 point := by
    have hpoint := congrArg (fun ket : Ket (ZMod 65537) 3 => ket point) hzero
    simp only [quotientKet, LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply,
      Pi.zero_apply, sub_sub, hanchor] at hpoint
    exact sub_eq_zero.mp hpoint
  by_cases hEven : u 0 = 0
  · have hOdd : u ![1, 0, 0] ≠ 0 := by
      intro hOdd
      obtain ⟨dim, pivot, base, dirs, phase, quad, _, _, hbase, _, hrepr⟩ := hu
      have hbaseVal : u base = 1 := by
        simp [hrepr, quadraticKet, hbase, quadraticPhase]
      have hbaseZero := hparity base
      rw [hEven, hOdd, zero_mul, zero_mul, add_zero] at hbaseZero
      exact one_ne_zero (hbaseVal.symm.trans hbaseZero)
    have weightOne (point : Bits 3) (hw : weight point = 1) :
        u point = u ![1, 0, 0] := by
      simpa [parityKet, hw] using hparity point
    have h₁ := weightOne ![0, 1, 0] (by decide)
    have h₂ := weightOne ![0, 0, 1] (by decide)
    have h₃ : u ![1, 1, 1] = u ![1, 0, 0] * 256 := by
      simpa [parityKet, show weight (![1, 1, 1] : Bits 3) = 3 by decide] using
        hparity ![1, 1, 1]
    have hsq := quadratic_square_relation hu (by decide) hOdd (h₁.trans_ne hOdd)
      (h₂.trans_ne hOdd) (h₃.trans_ne (mul_ne_zero hOdd imag_ne_zero))
    rw [h₁, h₂, h₃] at hsq
    exact coeff_squares_ne hOdd ((mul_left_cancel₀ (pow_ne_zero _ hOdd) hsq).symm)
  · have weightTwo (point : Bits 3) (hw : weight point = 2) : u point = u 0 * 256 := by
      simpa [parityKet, hw] using hparity point
    have h₁ := weightTwo ![1, 1, 0] (by decide)
    have h₂ := weightTwo ![1, 0, 1] (by decide)
    have h₃ := weightTwo ![0, 1, 1] (by decide)
    have hnz := mul_ne_zero hEven imag_ne_zero
    have hsq := quadratic_square_relation hu (by decide) hEven
      (h₁.trans_ne hnz) (h₂.trans_ne hnz) (h₃.trans_ne hnz)
    rw [h₁, h₂, h₃] at hsq
    exact coeff_squares_ne hEven (mul_right_cancel₀ (pow_ne_zero _ hnz) hsq)
