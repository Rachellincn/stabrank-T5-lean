import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

theorem O2.zero_minors_iff_scalar_multiple {F : Type} [Field F] {n : ℕ} (u v : Ket F n) (hv : v ≠ 0) :
    MinorsZero u v ↔ ∃ c : F, u = c • v := by
  constructor
  · intro hminors
    have hexists : ∃ pivot : Bits n, v pivot ≠ 0 := by
      by_contra! hall
      apply hv
      funext index
      exact hall index
    obtain ⟨pivot, hpivot⟩ := hexists
    refine ⟨u pivot / v pivot, ?_⟩
    funext index
    change u index = (u pivot / v pivot) * v index
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hpivot).2 (hminors index pivot)
  · rintro ⟨scalar, rfl⟩
    intro row col
    change (scalar * v row) * v col = (scalar * v col) * v row
    exact mul_right_comm scalar (v row) (v col)
