import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

theorem O2M4.lastZero_magic (n : ℕ) :
    (O2.invSqrtTwo : ℂ) ≠ 0 ∧ lastZero (O2.magic (n + 1)) = (O2.invSqrtTwo : ℂ) • O2.magic n := by
  constructor
  · apply Complex.ofReal_ne_zero.mpr
    exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  · funext x
    have weight_snoc : O2.weight (Fin.snoc x (0 : ZMod 2)) = O2.weight x := by
      simp only [O2.weight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        ZMod.val_zero, Nat.add_zero]
    change O2.magic (n + 1) (Fin.snoc x (0 : ZMod 2)) =
      (O2.invSqrtTwo : ℂ) * O2.magic n x
    simp only [O2.magic, weight_snoc, pow_succ', mul_assoc]
