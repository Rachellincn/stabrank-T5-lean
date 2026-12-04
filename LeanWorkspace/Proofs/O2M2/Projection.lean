import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.PauliAlgebra
import LeanWorkspace.Proofs.O2M2.Isotropic
import LeanWorkspace.Proofs.O2M2.ReplaceLabel

open O2 Matrix
open scoped BigOperators

open O2M2

private def pairingLinear {n : ℕ} (left : Bits n × Bits n) :
    (Bits n × Bits n) →ₗ[ZMod 2] ZMod 2 where
  toFun := pairing left
  map_add' first second := by
    change dotProduct left.1 (first.2 + second.2) +
        dotProduct left.2 (first.1 + second.1) = pairing left first + pairing left second
    rw [pairing, pairing, dotProduct_add, dotProduct_add, add_add_add_comm]
  map_smul' scalar right := by
    change dotProduct left.1 (scalar • right.2) + dotProduct left.2 (scalar • right.1) =
      scalar • (dotProduct left.1 right.2 + dotProduct left.2 right.1)
    rw [dotProduct_smul, dotProduct_smul, smul_add]

private lemma phase_add (first second : ZMod 4) :
    Complex.I ^ (first + second).val = Complex.I ^ first.val * Complex.I ^ second.val := by
  rw [ZMod.val_add, ← Complex.I_pow_eq_pow_mod, pow_add]

private lemma phase_sign (bit : ZMod 2) :
    Complex.I ^ (2 * (bit.val : ZMod 4)).val = (-1 : ℂ) ^ bit.val := by
  have hbound := bit.val_lt
  have hlt : 2 * bit.val < 4 := by omega
  rw [← Nat.cast_two, ← Nat.cast_mul, ZMod.val_natCast_of_lt hlt, pow_mul, Complex.I_sq]

private lemma sign_add (first second : ZMod 2) :
    (-1 : ℂ) ^ (first + second).val = (-1 : ℂ) ^ first.val * (-1 : ℂ) ^ second.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

private lemma pauli_product_apply {n : ℕ} (left right : Bits n × Bits n)
    (phase angle : ZMod 4) (ket : Ket ℂ n) :
    pauliLinear Complex.I left phase (pauliLinear Complex.I right angle ket) =
      pauliLinear Complex.I (left + right)
        (phase + angle + 2 * ((dotProduct right.2 left.1).val : ZMod 4)) ket := by
  funext point
  change
    (Complex.I ^ phase.val * (-1 : ℂ) ^ (dotProduct left.2 point).val) *
        ((Complex.I ^ angle.val * (-1 : ℂ) ^ (dotProduct right.2 (point + left.1)).val) *
          ket ((point + left.1) + right.1)) =
      Complex.I ^ (phase + angle + 2 * ((dotProduct right.2 left.1).val : ZMod 4)).val *
        (-1 : ℂ) ^ (dotProduct (left.2 + right.2) point).val * ket (point + (left.1 + right.1))
  simp only [dotProduct_add, add_dotProduct, sign_add, phase_add, phase_sign, add_assoc]
  ring

private lemma pauli_phase_plus_two {n : ℕ} (label : Bits n × Bits n) (phase : ZMod 4) :
    pauliLinear Complex.I label (phase + 2) = -pauliLinear Complex.I label phase := by
  apply LinearMap.ext
  intro ket
  funext point
  change Complex.I ^ (phase + 2).val * (-1 : ℂ) ^ (dotProduct label.2 point).val *
      ket (point + label.1) =
    -(Complex.I ^ phase.val * (-1 : ℂ) ^ (dotProduct label.2 point).val * ket (point + label.1))
  rw [phase_add, show (2 : ZMod 4).val = 2 by decide, Complex.I_sq]
  ring

private lemma pauli_zero_apply {n : ℕ} (ket : Ket ℂ n) :
    pauliLinear Complex.I (0, 0) 0 ket = ket := by
  funext point
  change Complex.I ^ (0 : ZMod 4).val * (-1 : ℂ) ^ (dotProduct (0 : Bits n) point).val *
    ket (point + 0) = ket point
  simp

private def fixingLabelSpace {n : ℕ} (ket : Ket ℂ n) : Submodule (ZMod 2) (Bits n × Bits n) where
  carrier := {label | ∃ angle : ZMod 4, pauliLinear Complex.I label angle ket = ket}
  zero_mem' := ⟨0, pauli_zero_apply ket⟩
  add_mem' := by
    rintro left right ⟨phase, hleft⟩ ⟨angle, hright⟩
    refine ⟨phase + angle + 2 * ((dotProduct right.2 left.1).val : ZMod 4), ?_⟩
    rw [← pauli_product_apply, hright, hleft]
  smul_mem' := by
    intro scalar label hlabel
    have scalar_cases : ∀ value : ZMod 2, value = 0 ∨ value = 1 := by decide
    rcases scalar_cases scalar with rfl | rfl
    · rw [zero_smul]
      exact ⟨0, pauli_zero_apply ket⟩
    · rwa [one_smul]

theorem O2M2.pauli_negative_projection_is_stabilizer_or_zero {n : ℕ} (p : O2.Bits n × O2.Bits n) (phase : ZMod 4) (hermitian : phase.val % 2 = (dotProduct p.1 p.2).val) (s : O2.Ket ℂ n) (hs : O2.IsStab s) :
    let project : O2.Ket ℂ n →ₗ[ℂ] O2.Ket ℂ n := LinearMap.id - pauliLinear Complex.I p phase
let projected := project s
projected = 0 ∨ O2.IsStab projected := by
  classical
  intro project projected
  by_cases hzero : projected = 0
  · exact Or.inl hzero
  right
  obtain ⟨hne, labels, hdim, hfix⟩ := hs
  let pair := pairingLinear p
  have hself : pair p = 0 := by
    change pairing p p = 0
    rw [pairing, dotProduct_comm p.2 p.1, CharTwo.add_self_eq_zero]
  have houtside : ∀ label ∈ labels, pair label ≠ 0 → p ∉ labels := by
    intro label hlabel hnoncomm hp
    exact hnoncomm (fixing_labels_are_isotropic s hne labels hfix p hp label hlabel)
  let central := labels ⊓ LinearMap.ker pair
  let updated := if central = labels then labels else central ⊔ Submodule.span (ZMod 2) {p}
  have hupdate : Module.finrank (ZMod 2) updated = Module.finrank (ZMod 2) labels ∧
      updated ≤ central ⊔ Submodule.span (ZMod 2) {p} :=
    pauli_measurement_label_space labels p pair hself houtside
  have hcentral : central ≤ fixingLabelSpace projected := by
    intro label hlabel
    have hmem : label ∈ labels ∧ label ∈ LinearMap.ker pair := Submodule.mem_inf.mp hlabel
    obtain ⟨angle, hangle⟩ := hfix label hmem.1
    change pauliLinear Complex.I label angle s = s at hangle
    have hpair : pairing p label = 0 := hmem.2
    have hcomm := (pauli_square_and_commutator p label phase angle).2
    simp only [hpair, ZMod.val_zero, pow_zero, one_smul] at hcomm
    have happly := LinearMap.congr_fun hcomm s
    simp only [LinearMap.comp_apply, hangle] at happly
    refine ⟨angle, ?_⟩
    change pauliLinear Complex.I label angle (s - pauliLinear Complex.I p phase s) =
      s - pauliLinear Complex.I p phase s
    rw [map_sub, hangle, ← happly]
  have hpfix : p ∈ fixingLabelSpace projected := by
    have hparity : (phase.val + (dotProduct p.1 p.2).val) % 2 = 0 := by omega
    have hsquare := (pauli_square_and_commutator p p phase phase).1
    rw [neg_one_pow_eq_pow_mod_two, hparity, pow_zero, one_smul] at hsquare
    have happly := LinearMap.congr_fun hsquare s
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at happly
    refine ⟨phase + 2, ?_⟩
    change pauliLinear Complex.I p (phase + 2) (s - pauliLinear Complex.I p phase s) =
      s - pauliLinear Complex.I p phase s
    rw [pauli_phase_plus_two, LinearMap.neg_apply, map_sub, happly, neg_sub]
  have hspan : Submodule.span (ZMod 2) {p} ≤ fixingLabelSpace projected :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpfix)
  refine ⟨hzero, updated, hupdate.1.trans hdim, ?_⟩
  intro label hlabel
  exact sup_le hcentral hspan (hupdate.2 hlabel)
