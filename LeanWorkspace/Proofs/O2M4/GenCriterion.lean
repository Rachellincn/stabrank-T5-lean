import LeanWorkspace.Proofs.O2M4.Defs
import LeanWorkspace.Proofs.O2M4.PauliProduct

open Matrix
open scoped BigOperators

theorem O2M4.isStab_of_independent_pauli_generators {n : ℕ} (s : O2.Ket ℂ n) (hs : s ≠ 0) (labels : Fin n → O2.Bits n × O2.Bits n) (phase : Fin n → ZMod 4) (hind : LinearIndependent (ZMod 2) labels) (hfix : ∀ j, O2.pauli (labels j).1 (labels j).2 (phase j) s = s) :
    O2.IsStab s := by
  refine ⟨hs, Submodule.span (ZMod 2) (Set.range labels), ?_, ?_⟩
  · simpa only [Fintype.card_fin] using finrank_span_eq_card hind
  · have zeroFix : ∃ a : ZMod 4, O2.pauli 0 0 a s = s := by
      refine ⟨0, ?_⟩
      funext x
      simp [O2.pauli]
    intro pair hpair
    induction hpair using Submodule.span_induction with
    | mem pair hmem =>
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨phase j, hfix j⟩
    | zero => exact zeroFix
    | add left right _ _ leftFix rightFix =>
        obtain ⟨a, ha⟩ := leftFix
        obtain ⟨b, hb⟩ := rightFix
        refine ⟨a + b + 2 * ((dotProduct right.2 left.1).val : ZMod 4), ?_⟩
        change O2.pauli (left.1 + right.1) (left.2 + right.2)
          (a + b + 2 * ((dotProduct right.2 left.1).val : ZMod 4)) s = s
        rw [← O2M4.pauli_product_apply left right a b s, hb, ha]
    | smul c pair _ pairFix =>
        have hlt := ZMod.val_lt c
        have hval : c.val = 0 ∨ c.val = 1 := by omega
        rcases hval.imp (ZMod.val_eq_zero c).mp (ZMod.val_eq_one (by decide) c).mp with hc | hc
        · rw [hc, zero_smul]
          exact zeroFix
        · simpa only [hc, one_smul] using pairFix
