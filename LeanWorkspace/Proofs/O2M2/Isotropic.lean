import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.PauliAlgebra

open O2 Matrix
open scoped BigOperators

theorem O2M2.fixing_labels_are_isotropic {n : ℕ} (s : O2.Ket ℂ n) (hs : s ≠ 0) (labels : Submodule (ZMod 2) (O2.Bits n × O2.Bits n)) (fixes : ∀ p ∈ labels, ∃ phase : ZMod 4, O2.pauli p.1 p.2 phase s = s) :
    ∀ p ∈ labels, ∀ q ∈ labels, pairing p q = 0 := by
  intro p hp q hq
  obtain ⟨phase, fixes_p⟩ := fixes p hp
  obtain ⟨angle, fixes_q⟩ := fixes q hq
  change pauliLinear Complex.I p phase s = s at fixes_p
  change pauliLinear Complex.I q angle s = s at fixes_q
  have commutator := congrArg (fun operator : O2.Ket ℂ n →ₗ[ℂ] O2.Ket ℂ n => operator s)
    (pauli_square_and_commutator p q phase angle).2
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, fixes_p, fixes_q] at commutator
  by_contra pairing_ne_zero
  have val_ne_zero : (pairing p q).val ≠ 0 :=
    (ZMod.val_eq_zero (pairing p q)).not.mpr pairing_ne_zero
  have val_lt_two := (pairing p q).val_lt
  have pairing_val : (pairing p q).val = 1 := by omega
  rw [pairing_val, pow_one, neg_one_smul] at commutator
  apply hs
  funext point
  exact CharZero.eq_neg_self_iff.mp (congrFun commutator point)
