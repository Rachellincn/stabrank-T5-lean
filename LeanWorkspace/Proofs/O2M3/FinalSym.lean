import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

open O2M3

private lemma imag_ne_zero : (256 : F) ≠ 0 := by
  have imag_sq : (256 : F) ^ 2 = -1 := by decide
  intro hzero
  simp [hzero] at imag_sq

private def overlap {n : ℕ} (flips point : Bits n) : ℕ :=
  ∑ index, (flips index).val * (point index).val

private lemma weight_perm {n : ℕ} (perm : Equiv.Perm (Fin n)) (point : Bits n) :
    weight (point ∘ perm) = weight point :=
  Equiv.sum_comp perm (fun index => (point index).val)

private lemma clifford_apply {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : Bits n)
    (vec : Ket F n) (point : Bits n) :
    clifford 256 perm flips vec point =
      (256 : F) ^ overlap flips point * vec ((point + flips) ∘ perm.symm) := rfl

private lemma bit_comp_phase (outer inner bit : ZMod 2) :
    outer.val * bit.val + inner.val * (bit + outer).val =
      outer.val * inner.val + (outer + inner).val * bit.val := by
  revert outer inner bit
  decide

private lemma clifford_comp_apply {n : ℕ} (perm nextPerm : Equiv.Perm (Fin n))
    (flips nextFlips : Bits n) (vec : Ket F n) :
    clifford 256 perm flips (clifford 256 nextPerm nextFlips vec) =
      (256 : F) ^ overlap flips (nextFlips ∘ perm) •
        clifford 256 (perm.trans nextPerm) (flips + nextFlips ∘ perm) vec := by
  funext point
  have reindex : overlap nextFlips ((point + flips) ∘ perm.symm) =
      overlap (nextFlips ∘ perm) (point + flips) := by
    symm
    simpa only [overlap, Function.comp_apply, Equiv.symm_apply_apply] using
      (Equiv.sum_comp perm (fun index =>
        (nextFlips index).val * (((point + flips) ∘ perm.symm) index).val))
  have phase : overlap flips point + overlap nextFlips ((point + flips) ∘ perm.symm) =
      overlap flips (nextFlips ∘ perm) + overlap (flips + nextFlips ∘ perm) point := by
    rw [reindex]
    simp only [overlap, ← Finset.sum_add_distrib, Pi.add_apply, Function.comp_apply]
    exact Finset.sum_congr rfl fun index _ =>
      bit_comp_phase (flips index) (nextFlips (perm index)) (point index)
  have coordinate : (((point + flips) ∘ perm.symm) + nextFlips) ∘ nextPerm.symm =
      (point + (flips + nextFlips ∘ perm)) ∘ (perm.trans nextPerm).symm := by
    funext index
    simp only [Function.comp_apply, Pi.add_apply, Equiv.symm_trans_apply,
      Equiv.apply_symm_apply, add_assoc]
  simp only [clifford_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add,
    phase, coordinate]

private lemma overlap_self {n : ℕ} (flips : Bits n) : overlap flips flips = weight flips := by
  have bit_square (bit : ZMod 2) : bit.val * bit.val = bit.val := by
    revert bit
    decide
  exact Finset.sum_congr rfl fun index _ => bit_square (flips index)

private lemma clifford_inverse_comp {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : Bits n)
    (vec : Ket F n) :
    clifford 256 perm.symm (flips ∘ perm.symm) (clifford 256 perm flips vec) =
      (256 : F) ^ weight flips • vec := by
  have cancel : (flips ∘ perm.symm) + (flips ∘ perm.symm) = 0 := by
    funext index
    exact CharTwo.add_self_eq_zero _
  rw [clifford_comp_apply, Equiv.symm_trans_self, cancel, overlap_self, weight_perm]
  have identity : clifford 256 (Equiv.refl (Fin n)) 0 vec = vec := by
    funext point
    simp [clifford_apply, overlap]
  rw [identity]

private noncomputable def cliffordEquiv {n : ℕ} (perm : Equiv.Perm (Fin n))
    (flips : Bits n) : Ket F n ≃ₗ[F] Ket F n := by
  have hphase : (256 : F) ^ weight flips ≠ 0 := pow_ne_zero _ imag_ne_zero
  have permute_back : (flips ∘ perm.symm) ∘ perm = flips := by
    funext index
    simp [Function.comp_apply]
  refine LinearEquiv.ofLinearMap (clifford 256 perm flips)
    (((256 : F) ^ weight flips)⁻¹ • clifford 256 perm.symm (flips ∘ perm.symm)) ?_ ?_
  · apply LinearMap.ext
    intro vec
    have hcomp := clifford_inverse_comp perm.symm (flips ∘ perm.symm) vec
    rw [Equiv.symm_symm, permute_back, weight_perm] at hcomp
    rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hcomp, smul_smul,
      inv_mul_cancel₀ hphase, one_smul, LinearMap.id_apply]
  · apply LinearMap.ext
    intro vec
    rw [LinearMap.comp_apply, LinearMap.smul_apply, clifford_inverse_comp, smul_smul,
      inv_mul_cancel₀ hphase, one_smul, LinearMap.id_apply]

private lemma smul_clifford_mem_survivors (factor : F) (hfactor : factor ≠ 0)
    (perm : Equiv.Perm (Fin 5)) (flips : Bits 5) {vec : Ket F 5} (hvec : vec ∈ survivors) :
    factor • clifford 256 perm flips vec ∈ survivors := by
  rcases hvec with ⟨kind, nextPerm, nextFlips, scale, hscale, rfl⟩
  refine ⟨kind, perm.trans nextPerm, flips + nextFlips ∘ perm,
    factor * scale * (256 : F) ^ overlap flips (nextFlips ∘ perm),
    mul_ne_zero (mul_ne_zero hfactor hscale) (pow_ne_zero _ imag_ne_zero), ?_⟩
  simp only [map_smul, clifford_comp_apply, smul_smul, mul_assoc]

private lemma bit_weight_add (point flip : ZMod 2) :
    (point + flip).val + 2 * (flip.val * point.val) = point.val + flip.val := by
  revert point flip
  decide

private lemma weight_add_overlap {n : ℕ} (point flips : Bits n) :
    weight (point + flips) + 2 * overlap flips point = weight point + weight flips := by
  unfold weight overlap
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

private lemma clifford_parityKet {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : Bits n)
    (parity : Fin 2) :
    clifford 256 perm flips (parityKet (256 : F) parity) =
      (256 : F) ^ ((weight flips + (flippedParity (weight flips) parity).val) / 2) •
        parityKet (256 : F) (flippedParity (weight flips) parity) := by
  funext point
  let count := weight flips
  let original := weight point
  let shifted := weight (point + flips)
  let shared := overlap flips point
  let permuted := weight ((point + flips) ∘ perm.symm)
  change (256 : F) ^ shared * (if permuted % 2 = parity.val then (256 : F) ^ (permuted / 2) else 0) =
    (256 : F) ^ ((count + (parity.val + count) % 2) / 2) *
      (if original % 2 = (parity.val + count) % 2 then (256 : F) ^ (original / 2) else 0)
  have permuted_eq : permuted = shifted := weight_perm perm.symm (point + flips)
  rw [permuted_eq]
  have balance : shifted + 2 * shared = original + count := weight_add_overlap point flips
  have parity_lt := parity.isLt
  have support : shifted % 2 = parity.val ↔ original % 2 = (parity.val + count) % 2 := by omega
  by_cases onSupport : shifted % 2 = parity.val
  · have phase : shared + shifted / 2 = (count + (parity.val + count) % 2) / 2 + original / 2 :=
      by omega
    rw [ite_eq_left onSupport, ite_eq_left (support.mp onSupport), ← pow_add, ← pow_add, phase]
  · rw [ite_eq_right onSupport, ite_eq_right (mt support.mpr onSupport), mul_zero, mul_zero]

private lemma clifford_preserves_plane (perm : Equiv.Perm (Fin 5)) (flips : Bits 5) :
    (Submodule.span F (Set.range (parityKet (n := 5) (256 : F)))).map (clifford 256 perm flips) =
      Submodule.span F (Set.range (parityKet (n := 5) (256 : F))) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨parity, rfl⟩, rfl⟩
    rw [clifford_parityKet]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · apply Submodule.span_le.mpr
    rintro _ ⟨parity, rfl⟩
    let pre := flippedParity (weight flips) parity
    have image_mem : clifford 256 perm flips (parityKet (256 : F) pre) ∈
        Submodule.span F (clifford 256 perm flips '' Set.range (parityKet (n := 5) (256 : F))) :=
      Submodule.subset_span ⟨_, Set.mem_range_self pre, rfl⟩
    rw [clifford_parityKet, show flippedParity (weight flips) pre = parity from
      flippedParity_twice _ _] at image_mem
    exact (Submodule.smul_mem_iff _ (pow_ne_zero _ imag_ne_zero)).mp image_mem

theorem O2M3.move_survivor_to_orbit_anchor (u : O2.Ket F 5) (hu : u ∈ survivors) :
    ∃ (T : O2.Ket F 5 ≃ₗ[F] O2.Ket F 5) (kind : Fin 7) (scale : F),
  scale ≠ 0 ∧ T u = scale • anchor kind ∧
  T '' survivors ⊆ survivors ∧
  (Submodule.span F (Set.range (O2.parityKet (n := 5) (256 : F)))).map T.toLinearMap =
    Submodule.span F (Set.range (O2.parityKet (n := 5) (256 : F))) := by
  rcases hu with ⟨kind, perm, flips, scale, hscale, rfl⟩
  refine ⟨(cliffordEquiv perm flips).symm, kind, scale, hscale, ?_, ?_, ?_⟩
  · rw [map_smul]
    exact congrArg (scale • ·) ((cliffordEquiv perm flips).symm_apply_apply (anchor kind))
  · rintro _ ⟨vec, hvec, rfl⟩
    change ((256 : F) ^ weight flips)⁻¹ • clifford 256 perm.symm (flips ∘ perm.symm) vec ∈ survivors
    exact smul_clifford_mem_survivors _ (inv_ne_zero (pow_ne_zero _ imag_ne_zero)) _ _ hvec
  · exact (Submodule.map_symm_eq_iff (cliffordEquiv perm flips)).mpr
      (clifford_preserves_plane perm flips)
