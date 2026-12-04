import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.Isotropic
import LeanWorkspace.Proofs.O2M2.SliceLabels

open O2 Matrix
open scoped BigOperators

private lemma slice_phase_power (phase : ZMod 4) (bit : ZMod 2) :
    Complex.I ^ (phase + 2 * (bit.val : ZMod 4)).val =
      Complex.I ^ phase.val * (-1 : ℂ) ^ bit.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ Complex.I_pow_four, pow_add]
  congr 1
  rw [← Nat.cast_two, ← Nat.cast_mul, ZMod.val_natCast,
    ← pow_eq_pow_mod _ Complex.I_pow_four, pow_mul, Complex.I_sq]

private lemma slice_pauli {n : ℕ} (tail : Bits n) (offset : ZMod 2)
    (shift mask : Bits (n + 1)) (phase : ZMod 4) (s : Ket ℂ (n + 1))
    (hparallel : dotProduct (Fin.cons 1 tail) shift = 0) :
    pauli (fun index => shift index.succ) (fun index => mask index.succ + mask 0 * tail index)
        (phase + 2 * ((mask 0 * offset).val : ZMod 4)) (O2M2.restrictPlane tail offset s) =
      O2M2.restrictPlane tail offset (pauli shift mask phase s) := by
  funext point
  let reducedShift : Bits n := fun index => shift index.succ
  let reducedMask : Bits n := fun index => mask index.succ + mask 0 * tail index
  let liftPoint (point : Bits n) : Bits (n + 1) :=
    Fin.cons (offset + dotProduct tail point) point
  have hhead : shift 0 = dotProduct tail reducedShift := by
    have hsum : shift 0 + dotProduct tail reducedShift = 0 := by
      simpa [reducedShift, dotProduct, Fin.sum_univ_succ] using hparallel
    simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_iff_add_eq_zero.mpr hsum
  have hshift : liftPoint (point + reducedShift) = liftPoint point + shift := by
    funext index
    refine Fin.cases ?_ (fun _ => rfl) index
    change offset + dotProduct tail (point + reducedShift) =
      offset + dotProduct tail point + shift 0
    rw [dotProduct_add, hhead, add_assoc]
  have hmask : dotProduct mask (liftPoint point) =
      mask 0 * offset + dotProduct reducedMask point := by
    simp only [liftPoint, reducedMask, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    ring
  change
    Complex.I ^ (phase + 2 * ((mask 0 * offset).val : ZMod 4)).val *
        (-1 : ℂ) ^ (dotProduct reducedMask point).val * s (liftPoint (point + reducedShift)) =
      Complex.I ^ phase.val * (-1 : ℂ) ^ (dotProduct mask (liftPoint point)).val *
        s (liftPoint point + shift)
  rw [hshift, hmask, slice_phase_power, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add,
    mul_assoc (Complex.I ^ phase.val)]

theorem O2M2.affine_slice_is_stabilizer_or_zero {n : ℕ} (tail : O2.Bits n) (offset : ZMod 2) (s : O2.Ket ℂ (n + 1)) (hs : O2.IsStab s) :
    restrictPlane tail offset s = 0 ∨ O2.IsStab (restrictPlane tail offset s) := by
  by_cases hzero : restrictPlane tail offset s = 0
  · exact Or.inl hzero
  obtain ⟨hs_ne, labels, hdim, hfix⟩ := hs
  obtain ⟨reducedLabels, hreducedDim, hlift⟩ :=
    affine_slice_label_dimension tail labels hdim
      (fixing_labels_are_isotropic s hs_ne labels hfix)
  refine Or.inr ⟨hzero, reducedLabels, hreducedDim, ?_⟩
  intro reducedLabel hmem
  obtain ⟨label, hlabel, hparallel, rfl⟩ := hlift reducedLabel hmem
  obtain ⟨phase, hphase⟩ := hfix label hlabel
  refine ⟨phase + 2 * ((label.2 0 * offset).val : ZMod 4), ?_⟩
  rw [slice_pauli tail offset label.1 label.2 phase s hparallel, hphase]
