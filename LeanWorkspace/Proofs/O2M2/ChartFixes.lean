import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

private def chartPhasePower (value : ZMod 4) : ℂ := Complex.I ^ value.val

private theorem chartPhasePower_add (left right : ZMod 4) :
    chartPhasePower (left + right) = chartPhasePower left * chartPhasePower right := by
  simp only [chartPhasePower, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ Complex.I_pow_four).symm

private theorem chartPhasePower_double (bit : ZMod 2) :
    chartPhasePower (2 * (bit.val : ZMod 4)) = (-1 : ℂ) ^ bit.val := by
  rw [← Nat.cast_two, ← Nat.cast_mul, chartPhasePower, ZMod.val_natCast,
    ← pow_eq_pow_mod (2 * bit.val) Complex.I_pow_four, pow_mul, Complex.I_sq]

private theorem chart_phase_cancellation (value shiftPhase : ZMod 4) (baseMask polarMask : ZMod 2) :
    -(shiftPhase + 2 * (baseMask.val : ZMod 4)) + 2 * ((baseMask + polarMask).val : ZMod 4) +
      (value + shiftPhase + 2 * (polarMask.val : ZMod 4)) = value := by
  revert value shiftPhase baseMask polarMask
  decide

theorem O2M2.quadratic_chart_pauli_lift {n d : ℕ} (pivot : Fin d → Fin n) (base : O2.Bits n) (dirs : Fin d → O2.Bits n) (phase : Fin d → ZMod 4) (quad : Fin d → Fin d → ZMod 2) (hbase : ∀ j, base (pivot j) = 0) (hdirs : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0) (B : O2.Bits d →ₗ[ZMod 2] O2.Bits d) (hpolar : ∀ x y, O2.quadraticPhase phase quad (x + y) = O2.quadraticPhase phase quad x + O2.quadraticPhase phase quad y + 2 * (dotProduct (B y) x).val) (delta : O2.Bits d) (mask : O2.Bits n) (hm : ∀ j, dotProduct mask (dirs j) = B delta j) :
    let s := O2.quadraticKet Complex.I pivot base dirs phase quad
∃ angle : ZMod 4, O2.pauli (∑ j, delta j • dirs j) mask angle s = s := by
  classical
  let coord : Bits n →ₗ[ZMod 2] Bits d := LinearMap.funLeft (ZMod 2) (ZMod 2) pivot
  let expand : Bits d →ₗ[ZMod 2] Bits n := Fintype.linearCombination (ZMod 2) dirs
  have coord_affine (coeffs : Bits d) : coord (base + expand coeffs) = coeffs := by
    funext index
    change base (pivot index) + (∑ j, coeffs j • dirs j) (pivot index) = coeffs index
    simp [hbase, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdirs, mul_ite]
  have ket_on (coeffs : Bits d) :
      quadraticKet Complex.I pivot base dirs phase quad (base + expand coeffs) =
        chartPhasePower (quadraticPhase phase quad coeffs) := by
    change (if base + expand coeffs = base + expand (coord (base + expand coeffs)) then
      chartPhasePower (quadraticPhase phase quad (coord (base + expand coeffs))) else 0) = _
    rw [coord_affine, ite_eq_left rfl]
  have ket_off (point : Bits n) (hout : ¬ ∃ coeffs : Bits d, point = base + expand coeffs) :
      quadraticKet Complex.I pivot base dirs phase quad point = 0 := by
    change (if point = base + expand (coord point) then _ else 0) = 0
    exact ite_eq_right fun heq => hout ⟨coord point, heq⟩
  have hmask (coeffs : Bits d) :
      dotProduct mask (expand coeffs) = dotProduct (B delta) coeffs := by
    change dotProduct mask (∑ j, coeffs j • dirs j) = _
    simp only [dotProduct_sum, dotProduct_smul, hm, smul_eq_mul]
    exact Finset.sum_congr rfl fun index _ => mul_comm _ _
  let offset : ZMod 4 := quadraticPhase phase quad delta + 2 * (dotProduct mask base).val
  refine ⟨-offset, ?_⟩
  funext point
  change chartPhasePower (-offset) * (-1 : ℂ) ^ (dotProduct mask point).val *
    quadraticKet Complex.I pivot base dirs phase quad (point + expand delta) =
      quadraticKet Complex.I pivot base dirs phase quad point
  by_cases hpoint : ∃ coeffs : Bits d, point = base + expand coeffs
  · obtain ⟨coeffs, rfl⟩ := hpoint
    rw [add_assoc, ← map_add expand, ket_on, ket_on, dotProduct_add, ← chartPhasePower_double,
      hpolar coeffs delta, hmask coeffs]
    simp only [← chartPhasePower_add, offset, chart_phase_cancellation]
  · have htranslated : ¬ ∃ coeffs : Bits d, point + expand delta = base + expand coeffs := by
      rintro ⟨coeffs, heq⟩
      refine hpoint ⟨coeffs - delta, ?_⟩
      rw [map_sub, ← add_sub_assoc, ← heq, add_sub_cancel_right]
    rw [ket_off point hpoint, ket_off (point + expand delta) htranslated, mul_zero]
