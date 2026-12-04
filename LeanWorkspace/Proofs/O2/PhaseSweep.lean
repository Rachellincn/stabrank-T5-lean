import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.PhaseIncrement

open Matrix
open scoped BigOperators

open O2

private theorem complex_I_pow_val_add (left right : ZMod 4) :
    Complex.I ^ (left + right).val = Complex.I ^ left.val * Complex.I ^ right.val := by
  have hfour : Complex.I ^ (4 : ℕ) = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [ZMod.val_add, ← pow_eq_pow_mod (left.val + right.val) hfour, pow_add]

theorem O2.quadratic_phase_from_translation_steps {d : ℕ} (f : Bits d → ℂ) (phase : Fin d → ZMod 4) (masks : Fin d → Bits d) (hstep : ∀ (x : Bits d) (j : Fin d), x j = 0 → f (x + Pi.single j 1) = Complex.I ^ (phase j + 2 * (dotProduct (masks j) x).val).val * f x) :
    ∀ x, f x = Complex.I ^ (quadraticPhase phase (fun row col => masks col row) x).val * f 0 := by
  intro x
  let truncated (length : ℕ) : Bits d := fun idx => if idx.val < length then x idx else 0
  have sweep (length : ℕ) (bound : length ≤ d) :
      f (truncated length) =
        Complex.I ^ (quadraticPhase phase (fun row col => masks col row) (truncated length)).val *
          f 0 := by
    induction length with
    | zero =>
        have hprefix : truncated 0 = 0 := by
          funext idx
          simp [truncated]
        rw [hprefix]
        simp [quadraticPhase]
    | succ length ih =>
        let j : Fin d := ⟨length, Nat.lt_of_succ_le bound⟩
        have hzero (idx : Fin d) (hidx : j ≤ idx) : truncated length idx = 0 :=
          ite_eq_right (Nat.not_lt_of_ge (show length ≤ idx.val from hidx))
        have hprefix : truncated (length + 1) = truncated length + Pi.single j (x j) := by
          funext idx
          by_cases hidx : idx = j
          · subst idx
            simp [truncated, j, Pi.add_apply]
          · have hval : idx.val ≠ length := fun heq => hidx (Fin.ext heq)
            have hlt : idx.val < length + 1 ↔ idx.val < length := by omega
            simp [truncated, hlt, Pi.add_apply, Pi.single_eq_of_ne hidx]
        have hbit : x j = 0 ∨ x j = 1 :=
          (by decide : ∀ bit : ZMod 2, bit = 0 ∨ bit = 1) (x j)
        rcases hbit with hbit | hbit
        · simpa [hprefix, hbit] using ih (Nat.le_of_succ_le bound)
        · rw [hprefix, hbit, hstep (truncated length) j (hzero j le_rfl),
            ih (Nat.le_of_succ_le bound), quadratic_phase_increment phase masks _ j hzero]
          simp only [complex_I_pow_val_add]
          ac_rfl
  have hfull : truncated d = x := by
    funext idx
    exact ite_eq_left idx.isLt
  simpa only [hfull] using sweep d le_rfl
