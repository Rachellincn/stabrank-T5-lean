import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

private theorem i_pow_val_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod (a.val + b.val) Complex.I_pow_four, pow_add]

private theorem i_pow_val_double (bit : ZMod 2) :
    Complex.I ^ (2 * (bit.val : ZMod 4)).val = (-1 : ℂ) ^ bit.val := by
  rw [← Nat.cast_two, ← Nat.cast_mul, ZMod.val_natCast,
    ← pow_eq_pow_mod (2 * bit.val) Complex.I_pow_four, pow_mul, Complex.I_sq]

private theorem neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem O2M4.pauli_product_apply {n : ℕ} (p q : O2.Bits n × O2.Bits n) (a b : ZMod 4) (s : O2.Ket ℂ n) :
    O2.pauli p.1 p.2 a (O2.pauli q.1 q.2 b s) =
  O2.pauli (p.1 + q.1) (p.2 + q.2)
    (a + b + 2 * ((dotProduct q.2 p.1).val : ZMod 4)) s := by
  funext x
  simp only [O2.pauli]
  rw [add_assoc x p.1 q.1, dotProduct_add, add_dotProduct,
    i_pow_val_add, i_pow_val_add, i_pow_val_double,
    neg_one_pow_val_add, neg_one_pow_val_add]
  ring
