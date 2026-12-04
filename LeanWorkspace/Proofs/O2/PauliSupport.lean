import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.PauliDimensions

open Matrix
open scoped BigOperators

open O2

private theorem pauli_bit_add_self (bit : ZMod 2) : bit + bit = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem pauli_sign_injective :
    Function.Injective (fun bit : ZMod 2 => (-1 : ℂ) ^ bit.val) := by
  intro left right hsign
  fin_cases left <;> fin_cases right <;> first | rfl | norm_num [ZMod.val] at hsign

theorem O2.pauli_support_coset {n : ℕ} (s : Ket ℂ n) (labels : Submodule (ZMod 2) (Bits n × Bits n)) (hdim : Module.finrank (ZMod 2) labels = n) (hfix : ∀ pair ∈ labels, ∃ phase : ZMod 4, pauli pair.1 pair.2 phase s = s) (base : Bits n) (hbase : s base ≠ 0) :
    ∀ x : Bits n, s x ≠ 0 ↔ x + base ∈ labels.map (LinearMap.fst (ZMod 2) (Bits n) (Bits n)) := by
  let shifts := labels.map (LinearMap.fst (ZMod 2) (Bits n) (Bits n))
  let masks := labels.comap (LinearMap.inr (ZMod 2) (Bits n) (Bits n))
  let orth := (masks.map (dotProductEquiv (ZMod 2) (Fin n)).toLinearMap).dualCoannihilator
  have hCancel (point : Bits n) : point + base + base = point := by
    have hDouble : base + base = 0 := by
      ext index
      exact pauli_bit_add_self (base index)
    rw [add_assoc, hDouble, add_zero]
  have hTranslate (direction : Bits n) (hdirection : direction ∈ shifts) :
      s (direction + base) ≠ 0 := by
    obtain ⟨⟨shift, mask⟩, hlabel, hprojection⟩ := Submodule.mem_map.mp hdirection
    change shift = direction at hprojection
    subst direction
    obtain ⟨phase, hphase⟩ := hfix (shift, mask) hlabel
    have heval := congrFun hphase base
    change Complex.I ^ phase.val * (-1 : ℂ) ^ (dotProduct mask base).val *
      s (base + shift) = s base at heval
    intro hzero
    apply hbase
    simpa only [add_comm base shift, hzero, mul_zero] using heval.symm
  have hOrthogonal (point : Bits n) (hpoint : s point ≠ 0) : point + base ∈ orth := by
    apply (Submodule.mem_dualCoannihilator _).2
    intro functional hfunctional
    obtain ⟨mask, hmask, rfl⟩ := Submodule.mem_map.mp hfunctional
    change (0, mask) ∈ labels at hmask
    obtain ⟨phase, hphase⟩ := hfix (0, mask) hmask
    have hFactor (position : Bits n) (hnonzero : s position ≠ 0) :
        Complex.I ^ phase.val * (-1 : ℂ) ^ (dotProduct mask position).val = 1 := by
      apply mul_right_cancel₀ hnonzero
      simpa only [pauli, add_zero, one_mul] using congrFun hphase position
    have hDot : dotProduct mask point = dotProduct mask base :=
      pauli_sign_injective (mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero)
        ((hFactor point hpoint).trans (hFactor base hbase).symm))
    change dotProduct mask (point + base) = 0
    rw [dotProduct_add, hDot, pauli_bit_add_self]
  have hle : shifts ≤ orth := by
    intro direction hdirection
    simpa only [hCancel] using hOrthogonal (direction + base) (hTranslate direction hdirection)
  have hEq : shifts = orth :=
    Submodule.eq_of_le_of_finrank_eq hle (pauli_translation_mask_dimensions labels hdim).2.symm
  intro x
  change s x ≠ 0 ↔ x + base ∈ shifts
  constructor
  · rw [hEq]
    exact hOrthogonal x
  · intro hx
    simpa only [hCancel] using hTranslate (x + base) hx
