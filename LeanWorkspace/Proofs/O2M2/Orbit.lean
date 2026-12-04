import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

open O2M2

private def orbitPerm (label : Bits 5 × Bits 5) : Equiv.Perm (Fin 5) :=
  let coords := List.finRange 5
  let shifted := coords.filter fun index => label.1 index == 1
  let pureZ := coords.filter fun index => label.1 index == 0 && label.2 index == 1
  let identities := coords.filter fun index => label.1 index == 0 && label.2 index == 0
  let indices := shifted ++ pureZ ++ identities
  let forward := fun index : Fin 5 => indices[index.val]?.getD index
  let backward := fun index : Fin 5 =>
    (coords.find? fun pos => forward pos == index).getD index
  if inverse : (∀ index, backward (forward index) = index) ∧
      (∀ index, forward (backward index) = index) then
    ⟨forward, backward, inverse.1, inverse.2⟩
  else Equiv.refl _

private def phaseAfterY (label : Bits 5 × Bits 5) (phase : ZMod 4) : ZMod 4 :=
  phase + (weight (fun index => label.1 index * label.2 index) : ℕ)

private def orbitFlips (perm : Equiv.Perm (Fin 5)) (label : Bits 5 × Bits 5)
    (phase : ZMod 4) : Bits 5 :=
  let shiftWeight := weight label.1
  let changeSign := phaseAfterY label phase = 2
  fun index =>
    let source := perm index
    if label.1 source = 1 then label.2 source
    else if index.val = shiftWeight ∧ label.2 source = 1 ∧ changeSign then 1
    else 0

private def orbitKind (label : Bits 5 × Bits 5) (phase : ZMod 4) : Fin 4 :=
  let shiftWeight := weight label.1
  if shiftWeight = 0 then 0
  else if shiftWeight = 2 then 1
  else if phaseAfterY label phase = 2 then 3
  else 2

private theorem orbitPoint : ∀ bits : Bits 5, ∃ index : Fin 32, point index = bits := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem orbitCheck (shiftIndex : Fin 32) :
    ∀ (maskIndex : Fin 32) (phase : ZMod 4),
      let label : Bits 5 × Bits 5 := (point shiftIndex, point maskIndex)
      let perm := orbitPerm label
      phase.val % 2 = (dotProduct label.1 label.2).val → branchWeights label →
        conjugated perm (orbitFlips perm label phase) label phase =
          representative (orbitKind label phase) := by
  unfold branchWeights
  fin_cases shiftIndex <;> decide +kernel

theorem O2M2.admissible_signed_pauli_has_representative (p : O2.Bits 5 × O2.Bits 5) (phase : ZMod 4) (hermitian : phase.val % 2 = (dotProduct p.1 p.2).val) (hweights : branchWeights p) :
    ∃ (perm : Equiv.Perm (Fin 5)) (flips : O2.Bits 5) (kind : Fin 4), conjugated perm flips p phase = representative kind := by
  obtain ⟨shift, mask⟩ := p
  obtain ⟨shiftIndex, rfl⟩ := orbitPoint shift
  obtain ⟨maskIndex, rfl⟩ := orbitPoint mask
  let label : Bits 5 × Bits 5 := (point shiftIndex, point maskIndex)
  let perm := orbitPerm label
  exact ⟨perm, orbitFlips perm label phase, orbitKind label phase,
    orbitCheck shiftIndex maskIndex phase hermitian hweights⟩
