import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.Conjugation

open O2 Matrix
open scoped BigOperators

private def cliffordLabelMap {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : Bits n) :
    (Bits n × Bits n) →ₗ[ZMod 2] (Bits n × Bits n) where
  toFun label := (label.1 ∘ perm, label.2 ∘ perm + fun index => flips index * label.1 (perm index))
  map_add' left right := by
    apply Prod.ext <;> funext index <;> simp [Function.comp_apply, mul_add, add_add_add_comm]
  map_smul' scalar label := by
    apply Prod.ext <;> funext index <;> simp [Function.comp_apply, smul_eq_mul, mul_left_comm]

private theorem cliffordLabelMap_injective {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : Bits n) :
    Function.Injective (cliffordLabelMap perm flips) := by
  intro left right heq
  have hshift : left.1 = right.1 := by
    funext index
    simpa [cliffordLabelMap, Function.comp_apply] using
      congrFun (congrArg Prod.fst heq) (perm.symm index)
  refine Prod.ext hshift ?_
  funext index
  simpa [cliffordLabelMap, Function.comp_apply, hshift] using
    congrFun (congrArg Prod.snd heq) (perm.symm index)

private theorem cliffordKet_ne_zero {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : Bits n)
    (ket : Ket ℂ n) (hne : ket ≠ 0) : O2M2.localClifford perm flips ket ≠ 0 := by
  intro hzero
  apply hne
  funext point
  let preimage : Bits n := point ∘ perm - flips
  have hpoint : (preimage + flips) ∘ perm.symm = point := by
    dsimp only [preimage]
    rw [sub_add_cancel]
    funext index
    simp [Function.comp_apply]
  have hvalue := congrFun hzero preimage
  change Complex.I ^ (∑ index, (flips index).val * (preimage index).val) *
    ket ((preimage + flips) ∘ perm.symm) = 0 at hvalue
  rw [hpoint] at hvalue
  exact (mul_eq_zero.mp hvalue).resolve_left (pow_ne_zero _ Complex.I_ne_zero)

theorem O2M2.local_clifford_preserves_stabilizer {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : O2.Bits n) (s : O2.Ket ℂ n) (hs : O2.IsStab s) :
    O2.IsStab (localClifford perm flips s) := by
  obtain ⟨hne, labels, hdim, hfixed⟩ := hs
  let transport := cliffordLabelMap perm flips
  refine ⟨cliffordKet_ne_zero perm flips s hne, labels.map transport, ?_, ?_⟩
  · exact (Submodule.equivMapOfInjective transport (cliffordLabelMap_injective perm flips)
      labels).finrank_eq.symm.trans hdim
  · intro label' hlabel'
    obtain ⟨label, hlabel, rfl⟩ := Submodule.mem_map.mp hlabel'
    obtain ⟨phase, hfix⟩ := hfixed label hlabel
    let image := conjugated perm flips label phase
    refine ⟨image.2, ?_⟩
    change pauliLinear Complex.I label phase s = s at hfix
    change pauliLinear Complex.I image.1 image.2 (localClifford perm flips s) =
      localClifford perm flips s
    simpa only [LinearMap.comp_apply, hfix] using
      (DFunLike.congr_fun (local_clifford_conjugates_pauli perm flips label phase) s).symm
