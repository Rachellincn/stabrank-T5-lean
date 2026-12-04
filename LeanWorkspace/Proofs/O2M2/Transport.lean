import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.PauliAlgebra
import LeanWorkspace.Proofs.O2M2.Orbit
import LeanWorkspace.Proofs.O2M2.Conjugation
import LeanWorkspace.Proofs.O2M2.CliffordAtoms
import LeanWorkspace.Proofs.O2M2.PlaneSymmetry

open O2 Matrix
open scoped BigOperators

private theorem phase_parity_of_pauli_fix {n : ℕ} (label : Bits n × Bits n) (phase : ZMod 4)
    (ket : Ket ℂ n) (hne : ket ≠ 0) (hfix : O2M2.pauliLinear Complex.I label phase ket = ket) :
    phase.val % 2 = (dotProduct label.1 label.2).val := by
  have hsquare := DFunLike.congr_fun
    (O2M2.pauli_square_and_commutator label label phase phase).1 ket
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, hfix] at hsquare
  by_contra hparity
  have hphase := phase.val_lt
  have hdot := (dotProduct label.1 label.2).val_lt
  have hsum : phase.val + (dotProduct label.1 label.2).val = 1 ∨
      phase.val + (dotProduct label.1 label.2).val = 3 := by omega
  have hsign : (-1 : ℂ) ^ (phase.val + (dotProduct label.1 label.2).val) = -1 := by
    rcases hsum with hsum | hsum <;> rw [hsum] <;> norm_num
  rw [hsign, neg_one_smul] at hsquare
  apply hne
  funext point
  exact CharZero.eq_neg_self_iff.mp (congrFun hsquare point)

theorem O2M2.move_stabilizer_cover_to_canonical_branch (atoms : Fin 4 → O2.Ket ℂ 5) (hs : ∀ j, O2.IsStab (atoms j)) (hp : ∀ b : Fin 2, O2.parityKet Complex.I b ∈ Submodule.span ℂ (Set.range atoms)) (p : O2.Bits 5 × O2.Bits 5) (phase : ZMod 4) (hw : branchWeights p) (hfix : O2.pauli p.1 p.2 phase (atoms 0) = atoms 0) :
    ∃ (kind : Fin 4) (transformed : Fin 4 → O2.Ket ℂ 5),
  (∀ j, O2.IsStab (transformed j)) ∧
  (∀ b : Fin 2, O2.parityKet Complex.I b ∈ Submodule.span ℂ (Set.range transformed)) ∧
  pauliLinear Complex.I (representative kind).1 (representative kind).2 (transformed 0) = transformed 0 := by
  change pauliLinear Complex.I p phase (atoms 0) = atoms 0 at hfix
  have hparity := phase_parity_of_pauli_fix p phase (atoms 0) (hs 0).1 hfix
  obtain ⟨perm, flips, kind, hrep⟩ := admissible_signed_pauli_has_representative p phase hparity hw
  let transform := localClifford perm flips
  let transformed := transform ∘ atoms
  refine ⟨kind, transformed, ?_, ?_, ?_⟩
  · intro index
    exact local_clifford_preserves_stabilizer perm flips (atoms index) (hs index)
  · let plane := Submodule.span ℂ (Set.range (O2.parityKet (n := 5) Complex.I))
    have hcover : plane ≤ Submodule.span ℂ (Set.range atoms) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨parity, rfl⟩
      exact hp parity
    have htransport : plane ≤ Submodule.span ℂ (Set.range transformed) := calc
      plane = plane.map transform := (local_clifford_preserves_magic_plane perm flips).symm
      _ ≤ (Submodule.span ℂ (Set.range atoms)).map transform := Submodule.map_mono hcover
      _ = Submodule.span ℂ (Set.range transformed) := by
        rw [Submodule.map_span, ← Set.range_comp]
    intro parity
    exact htransport (Submodule.subset_span (Set.mem_range_self parity))
  · have hconj := DFunLike.congr_fun (local_clifford_conjugates_pauli perm flips p phase) (atoms 0)
    simpa only [transformed, transform, Function.comp_apply, LinearMap.comp_apply, hfix, hrep]
      using hconj.symm
