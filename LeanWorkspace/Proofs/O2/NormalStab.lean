import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.PhasePolar
import LeanWorkspace.Proofs.O2.PolarLabels

open Matrix
open scoped BigOperators

open O2

private def phasePower (value : ZMod 4) : ℂ := Complex.I ^ value.val

private theorem phasePower_add (left right : ZMod 4) :
    phasePower (left + right) = phasePower left * phasePower right := by
  simp only [phasePower, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ Complex.I_pow_four).symm

private theorem phasePower_double (bit : ZMod 2) :
    phasePower (2 * (bit.val : ZMod 4)) = (-1 : ℂ) ^ bit.val := by
  rw [← Nat.cast_two, ← Nat.cast_mul, phasePower, ZMod.val_natCast,
    ← pow_eq_pow_mod (2 * bit.val) Complex.I_pow_four, pow_mul, Complex.I_sq]

private theorem phase_cancellation (value shiftPhase : ZMod 4) (baseMask polarMask : ZMod 2) :
    -(shiftPhase + 2 * (baseMask.val : ZMod 4)) + 2 * ((baseMask + polarMask).val : ZMod 4) +
      (value + shiftPhase + 2 * (polarMask.val : ZMod 4)) = value := by
  revert value shiftPhase baseMask polarMask
  decide

theorem O2.quadratic_normal_form_is_stab {n : ℕ} (s : Ket ℂ n) (hs : IsQuadraticKet Complex.I s) :
    IsStab s := by
  classical
  obtain ⟨d, pivot, base, dirs, phase, quad, _, hpivot, hbase, hidentity, rfl⟩ := hs
  obtain ⟨polar, hpolar⟩ := quadratic_phase_polarization phase quad
  obtain ⟨labels, hdim, hlabels⟩ :=
    binary_label_space_of_polarization pivot dirs hpivot hidentity polar
  let coord : Bits n →ₗ[ZMod 2] Bits d := LinearMap.funLeft (ZMod 2) (ZMod 2) pivot
  let expand : Bits d →ₗ[ZMod 2] Bits n := Fintype.linearCombination (ZMod 2) dirs
  have coord_affine (coeffs : Bits d) : coord (base + expand coeffs) = coeffs := by
    funext index
    change base (pivot index) + (∑ j, coeffs j • dirs j) (pivot index) = coeffs index
    simp [hbase, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hidentity, mul_ite]
  have ket_on (coeffs : Bits d) :
      quadraticKet Complex.I pivot base dirs phase quad (base + expand coeffs) =
        phasePower (quadraticPhase phase quad coeffs) := by
    change (if base + expand coeffs = base + expand (coord (base + expand coeffs)) then
      phasePower (quadraticPhase phase quad (coord (base + expand coeffs))) else 0) = _
    rw [coord_affine, ite_eq_left rfl]
  have ket_off (point : Bits n) (hout : ¬ ∃ coeffs : Bits d, point = base + expand coeffs) :
      quadraticKet Complex.I pivot base dirs phase quad point = 0 := by
    change (if point = base + expand (coord point) then _ else 0) = 0
    exact ite_eq_right fun heq => hout ⟨coord point, heq⟩
  refine ⟨?_, labels, hdim, ?_⟩
  · intro hzero
    have hamplitude := ket_on (0 : Bits d)
    rw [hzero] at hamplitude
    exact pow_ne_zero _ Complex.I_ne_zero hamplitude.symm
  intro pair hpair
  obtain ⟨shift, hshift, hmask⟩ := hlabels pair hpair
  change pair.1 = expand shift at hshift
  change ∀ coeffs : Bits d, dotProduct pair.2 (expand coeffs) = dotProduct (polar shift) coeffs at hmask
  let offset : ZMod 4 := quadraticPhase phase quad shift + 2 * (dotProduct pair.2 base).val
  refine ⟨-offset, ?_⟩
  rw [hshift]
  funext point
  change phasePower (-offset) * (-1 : ℂ) ^ (dotProduct pair.2 point).val *
    quadraticKet Complex.I pivot base dirs phase quad (point + expand shift) =
      quadraticKet Complex.I pivot base dirs phase quad point
  by_cases hpoint : ∃ coeffs : Bits d, point = base + expand coeffs
  · obtain ⟨coeffs, rfl⟩ := hpoint
    rw [add_assoc, ← map_add expand, ket_on, ket_on, dotProduct_add, ← phasePower_double,
      hpolar coeffs shift, hmask coeffs]
    simp only [← phasePower_add, offset, phase_cancellation]
  · have htranslated : ¬ ∃ coeffs : Bits d, point + expand shift = base + expand coeffs := by
      rintro ⟨coeffs, heq⟩
      refine hpoint ⟨coeffs - shift, ?_⟩
      rw [map_sub, ← add_sub_assoc, ← heq, add_sub_cancel_right]
    rw [ket_off point hpoint, ket_off (point + expand shift) htranslated, mul_zero]
