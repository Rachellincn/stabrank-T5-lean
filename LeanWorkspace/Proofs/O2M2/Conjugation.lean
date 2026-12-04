import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

private def bitPhase : ZMod 2 →+ ZMod 4 where
  toFun bit := 2 * (bit.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

private def phaseFactor (phase : ZMod 4) : ℂ := Complex.I ^ phase.val

private lemma phaseFactor_natCast (count : ℕ) :
    phaseFactor (count : ZMod 4) = Complex.I ^ count := by
  unfold phaseFactor
  rw [ZMod.val_natCast, ← pow_eq_pow_mod count Complex.I_pow_four]

private lemma phaseFactor_add (left right : ZMod 4) :
    phaseFactor (left + right) = phaseFactor left * phaseFactor right := by
  unfold phaseFactor
  rw [ZMod.val_add, ← pow_eq_pow_mod (left.val + right.val) Complex.I_pow_four, pow_add]

private lemma phaseFactor_bit (bit : ZMod 2) : phaseFactor (bitPhase bit) = (-1 : ℂ) ^ bit.val := by
  have cast_eq : ((2 * bit.val : ℕ) : ZMod 4) = bitPhase bit := by
    change ((2 * bit.val : ℕ) : ZMod 4) = 2 * (bit.val : ZMod 4)
    push_cast <;> rfl
  rw [← cast_eq, phaseFactor_natCast, pow_mul, Complex.I_sq]

private def flipCount {n : ℕ} (flips point : Bits n) : ℕ :=
  ∑ j, (flips j).val * (point j).val

private lemma flipCount_bit (flip point shift : ZMod 2) :
    ((flip.val * (point + shift).val : ℕ) : ZMod 4) + bitPhase ((flip * shift) * point) =
      ((flip.val * point.val : ℕ) : ZMod 4) + ((flip.val * shift.val : ℕ) : ZMod 4) := by
  revert flip point shift
  decide

private lemma flipCount_add {n : ℕ} (flips point shift : Bits n) :
    (flipCount flips (point + shift) : ZMod 4) +
        bitPhase (dotProduct (fun j => flips j * shift j) point) =
      (flipCount flips point : ZMod 4) + (flipCount flips shift : ZMod 4) := by
  simp only [flipCount, dotProduct, map_sum, Nat.cast_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => flipCount_bit (flips j) (point j) (shift j)

private lemma phase_balance {n : ℕ} (flips point shift mask : Bits n) (phase : ZMod 4) :
    (flipCount flips point : ZMod 4) + (phase + bitPhase (dotProduct mask (point + flips))) =
      phase + bitPhase (dotProduct mask flips) - (flipCount flips shift : ZMod 4) +
        bitPhase (dotProduct (mask + fun j => flips j * shift j) point) +
        (flipCount flips (point + shift) : ZMod 4) := by
  rw [dotProduct_add, add_dotProduct, map_add, map_add]
  linear_combination -(flipCount_add flips point shift)

theorem O2M2.local_clifford_conjugates_pauli {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : O2.Bits n) (p : O2.Bits n × O2.Bits n) (phase : ZMod 4) :
    let U := localClifford perm flips
let q := conjugated perm flips p phase
U.comp (pauliLinear Complex.I p phase) = (pauliLinear Complex.I q.1 q.2).comp U := by
  dsimp only
  apply LinearMap.ext
  intro ket
  funext point
  let shift : Bits n := p.1 ∘ perm
  let mask : Bits n := p.2 ∘ perm
  have point_eq : ((point + flips) ∘ perm.symm) + p.1 = (point + shift + flips) ∘ perm.symm := by
    funext j
    simp [shift, Function.comp_apply, add_right_comm]
  have dot_eq : dotProduct p.2 ((point + flips) ∘ perm.symm) = dotProduct mask (point + flips) := by
    unfold dotProduct
    rw [← Equiv.sum_comp perm (fun j => p.2 j * ((point + flips) ∘ perm.symm) j)]
    simp [mask, Function.comp_apply]
  change Complex.I ^ flipCount flips point *
      ((phaseFactor phase * (-1 : ℂ) ^ (dotProduct p.2 ((point + flips) ∘ perm.symm)).val) *
        ket (((point + flips) ∘ perm.symm) + p.1)) =
    (phaseFactor (phase + bitPhase (dotProduct mask flips) - (flipCount flips shift : ZMod 4)) *
      (-1 : ℂ) ^ (dotProduct (mask + fun j => flips j * shift j) point).val) *
      (Complex.I ^ flipCount flips (point + shift) * ket ((point + shift + flips) ∘ perm.symm))
  rw [point_eq, dot_eq]
  simp only [← phaseFactor_natCast, ← phaseFactor_bit, ← mul_assoc, ← phaseFactor_add]
  rw [phase_balance]
