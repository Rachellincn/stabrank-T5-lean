import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

theorem O2M4.qpg_even_coordinates  :
    ∀ x : O2.Bits 6, 2 * O2.parityKet (⟨0, 1⟩ : GaussianInt) 0 x =
  4 * qpgAtoms (⟨0, 1⟩ : GaussianInt) 0 x +
  ((⟨0, 1⟩ : GaussianInt) - 1) * qpgAtoms (⟨0, 1⟩ : GaussianInt) 1 x +
  (-1 - (⟨0, 1⟩ : GaussianInt)) * qpgAtoms (⟨0, 1⟩ : GaussianInt) 2 x := by
  intro x
  have weight_le : O2.weight x ≤ 6 := by
    calc
      O2.weight x = ∑ j : Fin 6, (x j).val := rfl
      _ ≤ ∑ _j : Fin 6, (1 : ℕ) :=
        Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (ZMod.val_lt (x j))
      _ = 6 := by simp
  interval_cases hw : O2.weight x <;>
    simp [O2.parityKet, qpgAtoms, hw] <;> decide
