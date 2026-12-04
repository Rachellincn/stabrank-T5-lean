import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

private theorem twice_cast_mod_two (value : ℕ) :
    (2 : ZMod 4) * (value : ZMod 4) = 2 * ((value % 2 : ℕ) : ZMod 4) := by
  calc
    _ = (2 : ZMod 4) * ((value % 2 + 2 * (value / 2) : ℕ) : ZMod 4) := by
      rw [Nat.mod_add_div]
    _ = _ := by
      push_cast
      rw [mul_add, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul, add_zero]

theorem O2.quadratic_phase_increment {d : ℕ} (phase : Fin d → ZMod 4) (masks : Fin d → Bits d) (x : Bits d) (j : Fin d) (hzero : ∀ k, j ≤ k → x k = 0) :
    let quad : Fin d → Fin d → ZMod 2 := fun row col => masks col row
quadraticPhase phase quad (x + Pi.single j 1) =
  quadraticPhase phase quad x + phase j + 2 * (dotProduct (masks j) x).val := by
  let shifted : Bits d := x + Pi.single j 1
  let total : ℕ := ∑ row : Fin d, (masks j row).val * (x row).val
  have hself : shifted j = 1 := by
    simp [shifted, Pi.add_apply, hzero j le_rfl]
  have hother (idx : Fin d) (hne : idx ≠ j) : shifted idx = x idx := by
    simp [shifted, Pi.add_apply, Pi.single_eq_of_ne hne]
  have linearTerm (idx : Fin d) :
      phase idx * (shifted idx).val =
        phase idx * (x idx).val + (if idx = j then phase idx else 0) := by
    by_cases heq : idx = j
    · subst idx
      simp [hself, hzero j le_rfl, ZMod.val_one]
    · simp [hother idx heq, heq]
  have linearSum : (∑ idx, phase idx * (shifted idx).val) =
      (∑ idx, phase idx * (x idx).val) + phase j := by
    simp only [linearTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have crossTerm (row col : Fin d) :
      (if row < col then (masks col row).val * (shifted row).val * (shifted col).val else 0) =
        (if row < col then (masks col row).val * (x row).val * (x col).val else 0) +
          (if col = j then (masks j row).val * (x row).val else 0) := by
    by_cases hcol : col = j
    · subst col
      by_cases hlt : row < j
      · simp [hlt, hother row (ne_of_lt hlt), hself, hzero j le_rfl, ZMod.val_one]
      · simp [hlt, hzero row (le_of_not_gt hlt)]
    · by_cases hrow : row = j
      · subst row
        by_cases hlt : j < col
        · simp [hlt, hcol, hother col hcol, hzero col hlt.le]
        · simp [hlt, hcol]
      · simp [hcol, hother row hrow, hother col hcol]
  have crossSum :
      (∑ row : Fin d, ∑ col : Fin d,
        if row < col then (masks col row).val * (shifted row).val * (shifted col).val else 0) =
      (∑ row : Fin d, ∑ col : Fin d,
        if row < col then (masks col row).val * (x row).val * (x col).val else 0) + total := by
    simp only [crossTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, total]
  have hdot : (total : ZMod 2) = dotProduct (masks j) x := by
    simp [total, dotProduct, Nat.cast_sum, Nat.cast_mul]
  have hparity : (2 : ZMod 4) * (total : ZMod 4) = 2 * (dotProduct (masks j) x).val := by
    rw [twice_cast_mod_two, ← ZMod.val_natCast 2 total, hdot]
  change quadraticPhase phase (fun row col => masks col row) shifted = _
  simp only [quadraticPhase, linearSum, crossSum, Nat.cast_add, mul_add, hparity]
  ac_rfl
