import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

private lemma neg_one_pow_val_add (first second : ZMod 2) :
    (-1 : ℂ) ^ (first + second).val = (-1 : ℂ) ^ first.val * (-1 : ℂ) ^ second.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

private lemma bits_add_self {n : ℕ} (bits : Bits n) : bits + bits = 0 := by
  funext index
  exact CharTwo.add_self_eq_zero (bits index)

private lemma pauli_comp_apply {n : ℕ} (left right : Bits n × Bits n) (phase angle : ZMod 4)
    (ket : Ket ℂ n) (point : Bits n) :
    ((O2M2.pauliLinear Complex.I left phase).comp (O2M2.pauliLinear Complex.I right angle))
        ket point =
      Complex.I ^ (phase.val + angle.val) *
        (-1 : ℂ) ^ (dotProduct (left.2 + right.2) point + dotProduct right.2 left.1).val *
        ket (point + (left.1 + right.1)) := by
  change
    (Complex.I ^ phase.val * (-1 : ℂ) ^ (dotProduct left.2 point).val) *
        ((Complex.I ^ angle.val * (-1 : ℂ) ^ (dotProduct right.2 (point + left.1)).val) *
          ket ((point + left.1) + right.1)) = _
  rw [pow_add, add_dotProduct, dotProduct_add, neg_one_pow_val_add, neg_one_pow_val_add,
    neg_one_pow_val_add, add_assoc]
  ring

theorem O2M2.pauli_square_and_commutator {n : ℕ} (left right : O2.Bits n × O2.Bits n) (phase angle : ZMod 4) :
    let P := pauliLinear Complex.I left phase
let Q := pauliLinear Complex.I right angle
P.comp P = ((-1 : ℂ) ^ (phase.val + (dotProduct left.1 left.2).val)) • LinearMap.id ∧
P.comp Q = ((-1 : ℂ) ^ (pairing left right).val) • (Q.comp P) := by
  dsimp only
  constructor
  · apply LinearMap.ext
    intro ket
    funext point
    change _ = (-1 : ℂ) ^ (phase.val + (dotProduct left.1 left.2).val) * ket point
    simp only [pauli_comp_apply, bits_add_self, zero_dotProduct, zero_add, add_zero]
    rw [← two_mul phase.val, pow_mul, Complex.I_sq, pow_add, dotProduct_comm left.2 left.1]
  · apply LinearMap.ext
    intro ket
    funext point
    change _ = (-1 : ℂ) ^ (pairing left right).val *
      ((pauliLinear Complex.I right angle).comp (pauliLinear Complex.I left phase)) ket point
    have exponent_eq :
        dotProduct (left.2 + right.2) point + dotProduct right.2 left.1 =
          pairing left right +
            (dotProduct (right.2 + left.2) point + dotProduct left.2 right.1) := by
      rw [pairing, dotProduct_comm left.1 right.2, add_comm right.2 left.2, add_add_add_comm,
        CharTwo.add_self_eq_zero, add_zero, add_comm]
    rw [pauli_comp_apply, pauli_comp_apply, exponent_eq, neg_one_pow_val_add,
      add_comm angle.val phase.val, add_comm right.1 left.1]
    ring
