import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

open O2M3

private def orbitPerm (shift mask : Bits 5) : Equiv.Perm (Fin 5) :=
  let coords := List.finRange 5
  let shifted := coords.filter fun index => shift index == 1
  let pureZ := coords.filter fun index => shift index == 0 && mask index == 1
  let identities := coords.filter fun index => shift index == 0 && mask index == 0
  let ordered := shifted ++ pureZ ++ identities
  let forward := fun index : Fin 5 => ordered[index.val]?.getD index
  let backward := fun index : Fin 5 =>
    (coords.find? fun pos => forward pos == index).getD index
  if inverse : (∀ index, backward (forward index) = index) ∧
      (∀ index, forward (backward index) = index) then
    ⟨forward, backward, inverse.1, inverse.2⟩
  else Equiv.refl _

private def orbitFlips (perm : Equiv.Perm (Fin 5)) (shift mask : Bits 5)
    (phase : ZMod 4) : Bits 5 :=
  let shiftWeight := weight shift
  let phaseAfterY := phase + (weight (fun index => shift index * mask index) : ZMod 4)
  fun index =>
    let source := perm index
    if shift source = 1 then mask source
    else if index.val = shiftWeight ∧ mask source = 1 ∧ phaseAfterY = 2 then 1
    else 0

private theorem orbitPoint : ∀ bits : Bits 5, ∃ index : Fin 32, O2M2.point index = bits := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem orbitCheck (shiftIndex : Fin 32) :
    ∀ (maskIndex : Fin 32) (phase : ZMod 4),
      let shift : Bits 5 := O2M2.point shiftIndex
      let mask : Bits 5 := O2M2.point maskIndex
      let perm := orbitPerm shift mask
      BadPauli ((shift, mask), phase) → ∃ kind : Fin 9,
        O2M2.conjugated perm (orbitFlips perm shift mask phase) (shift, mask) phase =
          (canonicalCut kind).label := by
  unfold BadPauli HermitianPauli
  fin_cases shiftIndex <;> decide +kernel

theorem O2M3.bad_pauli_has_canonical_representative (label : SignedPauli 5) (hlabel : BadPauli label) :
    ∃ (perm : Equiv.Perm (Fin 5)) (flips : O2.Bits 5) (kind : Fin 9),
  O2M2.conjugated perm flips label.1 label.2 = (canonicalCut kind).label := by
  obtain ⟨⟨shift, mask⟩, phase⟩ := label
  obtain ⟨shiftIndex, rfl⟩ := orbitPoint shift
  obtain ⟨maskIndex, rfl⟩ := orbitPoint mask
  obtain ⟨kind, hkind⟩ := orbitCheck shiftIndex maskIndex phase hlabel
  exact ⟨orbitPerm _ _, orbitFlips (orbitPerm _ _) _ _ _, kind, hkind⟩
