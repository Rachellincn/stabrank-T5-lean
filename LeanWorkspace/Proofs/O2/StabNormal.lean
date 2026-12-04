import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.PauliSupport
import LeanWorkspace.Proofs.O2.BinaryChart
import LeanWorkspace.Proofs.O2.PhaseSweep

open Matrix
open scoped BigOperators

open O2

private theorem stab_bits_add_self {n : ℕ} (point : Bits n) : point + point = 0 := by
  funext index
  change point index + point index = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem stab_phase_pow_add (left right : ZMod 4) :
    Complex.I ^ (left + right).val = Complex.I ^ left.val * Complex.I ^ right.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod (left.val + right.val) Complex.I_pow_four, pow_add]

private theorem stab_phase_pow_double (bit : ZMod 2) :
    Complex.I ^ (2 * (bit.val : ZMod 4)).val = (-1 : ℂ) ^ bit.val := by
  rw [← Nat.cast_two, ← Nat.cast_mul, ZMod.val_natCast,
    ← pow_eq_pow_mod (2 * bit.val) Complex.I_pow_four, pow_mul, Complex.I_sq]

private theorem stab_phase_double_add (left right : ZMod 2) :
    2 * ((left + right).val : ZMod 4) = 2 * (left.val : ZMod 4) + 2 * (right.val : ZMod 4) := by
  revert left right
  decide

theorem O2.stab_has_quadratic_normal_form {n : ℕ} (s : Ket ℂ n) (hs : IsStab s) :
    ∃ (scale : ℂ) (g : Ket GaussianInt n), scale ≠ 0 ∧
  IsQuadraticKet (⟨0, 1⟩ : GaussianInt) g ∧ s = scale • (fun x => (g x : ℂ)) := by
  classical
  obtain ⟨hnonzero, labels, hdim, hfix⟩ := hs
  obtain ⟨seed, hseed⟩ : ∃ point : Bits n, s point ≠ 0 := by
    by_contra! hzero
    exact hnonzero (funext hzero)
  let shifts := labels.map (LinearMap.fst (ZMod 2) (Bits n) (Bits n))
  obtain ⟨d, pivot, dirs, hd, hpivot, hdirs, hidentity, hchart⟩ := binary_coordinate_chart shifts
  let coord : Bits n →ₗ[ZMod 2] Bits d := LinearMap.funLeft (ZMod 2) (ZMod 2) pivot
  let expand : Bits d →ₗ[ZMod 2] Bits n := Fintype.linearCombination (ZMod 2) dirs
  have hexpand (coeffs : Bits d) : expand coeffs ∈ shifts := by
    change (∑ index, coeffs index • dirs index) ∈ shifts
    exact shifts.sum_mem fun index _ => shifts.smul_mem (coeffs index) (hdirs index)
  have hcoord_expand (coeffs : Bits d) : coord (expand coeffs) = coeffs := by
    funext index
    change (∑ j, coeffs j • dirs j) (pivot index) = coeffs index
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hidentity, mul_ite]
  let base := seed + expand (coord seed)
  have hcoord_base : coord base = 0 := by
    change coord (seed + expand (coord seed)) = 0
    rw [map_add, hcoord_expand, stab_bits_add_self]
  have hbase : s base ≠ 0 := by
    apply (pauli_support_coset s labels hdim hfix seed hseed base).2
    change seed + expand (coord seed) + seed ∈ shifts
    rw [add_right_comm, stab_bits_add_self, zero_add]
    exact hexpand (coord seed)
  have hsupport (point : Bits n) (hpoint : s point ≠ 0) :
      point = base + expand (coord point) := by
    have hmem : point + base ∈ shifts :=
      (pauli_support_coset s labels hdim hfix base hbase point).1 hpoint
    have hdecomp : point + base = expand (coord (point + base)) := hchart _ hmem
    rw [map_add, hcoord_base, add_zero] at hdecomp
    rw [← hdecomp, add_left_comm, stab_bits_add_self, add_zero]
  have hlifts (index : Fin d) :
      ∃ (mask : Bits n) (phase : ZMod 4), pauli (dirs index) mask phase s = s := by
    obtain ⟨⟨shift, mask⟩, hlabel, hshift⟩ := Submodule.mem_map.mp (hdirs index)
    change shift = dirs index at hshift
    subst shift
    exact ⟨mask, hfix (dirs index, mask) hlabel⟩
  choose pauliMask pauliPhase hpauli using hlifts
  let phase (index : Fin d) : ZMod 4 :=
    pauliPhase index + 2 * (dotProduct (pauliMask index) (base + dirs index)).val
  let masks (index : Fin d) : Bits d := fun col => dotProduct (pauliMask index) (dirs col)
  have hmask (index : Fin d) (coeffs : Bits d) :
      dotProduct (pauliMask index) (expand coeffs) = dotProduct (masks index) coeffs := by
    change dotProduct (pauliMask index) (∑ col, coeffs col • dirs col) = _
    rw [dotProduct_sum]
    apply Finset.sum_congr rfl
    intro col _
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
  let amplitude (coeffs : Bits d) : ℂ := s (base + expand coeffs)
  have hstep (coeffs : Bits d) (index : Fin d) : coeffs index = 0 →
      amplitude (coeffs + Pi.single index 1) =
        Complex.I ^ (phase index + 2 * (dotProduct (masks index) coeffs).val).val *
          amplitude coeffs := by
    intro _
    have heval := congrFun (hpauli index) (base + expand coeffs + dirs index)
    change Complex.I ^ (pauliPhase index).val * (-1 : ℂ) ^
      (dotProduct (pauliMask index) (base + expand coeffs + dirs index)).val *
        s (base + expand coeffs + dirs index + dirs index) =
      s (base + expand coeffs + dirs index) at heval
    have hmask_sum : dotProduct (pauliMask index) (base + expand coeffs + dirs index) =
        dotProduct (pauliMask index) (base + dirs index) + dotProduct (masks index) coeffs := by
      rw [add_right_comm, dotProduct_add, hmask]
    rw [add_assoc (base + expand coeffs), stab_bits_add_self, add_zero, hmask_sum] at heval
    dsimp only [amplitude, phase]
    rw [map_add, Fintype.linearCombination_apply_single, one_smul, ← add_assoc,
      add_assoc (pauliPhase index), ← stab_phase_double_add, stab_phase_pow_add,
      stab_phase_pow_double]
    exact heval.symm
  let quad : Fin d → Fin d → ZMod 2 := fun row col => masks col row
  have hsweep (coeffs : Bits d) :
      s (base + expand coeffs) = Complex.I ^ (quadraticPhase phase quad coeffs).val * s base := by
    simpa only [amplitude, map_zero, add_zero] using
      quadratic_phase_from_translation_steps amplitude phase masks hstep coeffs
  let imag : GaussianInt := ⟨0, 1⟩
  have himag : GaussianInt.toComplex imag = Complex.I := by
    change ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I
    simp [GaussianInt.toComplex_def']
  refine ⟨s base, quadraticKet imag pivot base dirs phase quad, hbase,
    ⟨d, pivot, base, dirs, phase, quad, hd, hpivot, congrFun hcoord_base, hidentity, rfl⟩, ?_⟩
  funext point
  change s point = s base * GaussianInt.toComplex
    (if point = base + expand (coord point) then imag ^ (quadraticPhase phase quad (coord point)).val
      else 0)
  split_ifs with hpoint
  · rw [map_pow, himag, mul_comm, ← hsweep]
    exact congrArg s hpoint
  · rw [map_zero, mul_zero]
    exact not_not.mp fun hvalue => hpoint (hsupport point hvalue)
