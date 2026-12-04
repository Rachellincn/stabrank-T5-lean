import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

private lemma weight_perm {n : ℕ} (perm : Equiv.Perm (Fin n)) (point : Bits n) :
    weight (point ∘ perm) = weight point := by
  exact Equiv.sum_comp perm (fun index => (point index).val)

private def flipOverlap {n : ℕ} (flips point : Bits n) : ℕ :=
  ∑ index, (flips index).val * (point index).val

private lemma bit_weight_add (point flip : ZMod 2) :
    (point + flip).val + 2 * (flip.val * point.val) = point.val + flip.val := by
  revert point flip
  decide

private lemma weight_add_overlap {n : ℕ} (point flips : Bits n) :
    weight (point + flips) + 2 * flipOverlap flips point = weight point + weight flips := by
  unfold weight flipOverlap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun index _ => bit_weight_add (point index) (flips index)

private def flippedParity (count : ℕ) (parity : Fin 2) : Fin 2 :=
  ⟨(parity.val + count) % 2, Nat.mod_lt _ (by decide)⟩

private lemma flippedParity_twice (count : ℕ) (parity : Fin 2) :
    flippedParity count (flippedParity count parity) = parity := by
  apply Fin.ext
  change ((parity.val + count) % 2 + count) % 2 = parity.val
  have parity_lt := parity.isLt
  omega

private lemma localClifford_parityKet {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : Bits n)
    (parity : Fin 2) :
    O2M2.localClifford perm flips (parityKet Complex.I parity) =
      Complex.I ^ ((weight flips + (flippedParity (weight flips) parity).val) / 2) •
        parityKet Complex.I (flippedParity (weight flips) parity) := by
  funext point
  let count := weight flips
  let original := weight point
  let shifted := weight (point + flips)
  let overlap := flipOverlap flips point
  let permuted := weight ((point + flips) ∘ perm.symm)
  change Complex.I ^ overlap * (if permuted % 2 = parity.val then Complex.I ^ (permuted / 2) else 0) =
    Complex.I ^ ((count + (parity.val + count) % 2) / 2) *
      (if original % 2 = (parity.val + count) % 2 then Complex.I ^ (original / 2) else 0)
  have permuted_eq : permuted = shifted := weight_perm perm.symm (point + flips)
  rw [permuted_eq]
  have balance : shifted + 2 * overlap = original + count := weight_add_overlap point flips
  have parity_lt := parity.isLt
  have support : shifted % 2 = parity.val ↔ original % 2 = (parity.val + count) % 2 := by omega
  by_cases onSupport : shifted % 2 = parity.val
  · have phase : overlap + shifted / 2 = (count + (parity.val + count) % 2) / 2 + original / 2 := by
      omega
    rw [ite_eq_left onSupport, ite_eq_left (support.mp onSupport), ← pow_add, ← pow_add, phase]
  · rw [ite_eq_right onSupport, ite_eq_right (mt support.mpr onSupport), mul_zero, mul_zero]

theorem O2M2.local_clifford_preserves_magic_plane (perm : Equiv.Perm (Fin 5)) (flips : O2.Bits 5) :
    let U := localClifford perm flips
let plane := Submodule.span ℂ (Set.range (O2.parityKet (n := 5) Complex.I))
plane.map U = plane := by
  dsimp only
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨_, ⟨parity, rfl⟩, rfl⟩
    rw [localClifford_parityKet]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · apply Submodule.span_le.2
    rintro _ ⟨parity, rfl⟩
    let pre := flippedParity (weight flips) parity
    have image_mem : localClifford perm flips (parityKet Complex.I pre) ∈
        Submodule.span ℂ (localClifford perm flips '' Set.range (parityKet (n := 5) Complex.I)) :=
      Submodule.subset_span ⟨_, Set.mem_range_self pre, rfl⟩
    rw [localClifford_parityKet, flippedParity_twice] at image_mem
    exact (Submodule.smul_mem_iff _ (pow_ne_zero _ Complex.I_ne_zero)).mp image_mem
