import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

theorem O2.pauli_translation_mask_dimensions {n : ℕ} (labels : Submodule (ZMod 2) (Bits n × Bits n)) (hdim : Module.finrank (ZMod 2) labels = n) :
    let shifts := labels.map (LinearMap.fst (ZMod 2) (Bits n) (Bits n))
let masks := labels.comap (LinearMap.inr (ZMod 2) (Bits n) (Bits n))
let orth := (masks.map (dotProductEquiv (ZMod 2) (Fin n)).toLinearMap).dualCoannihilator
Module.finrank (ZMod 2) shifts + Module.finrank (ZMod 2) masks = n ∧
Module.finrank (ZMod 2) orth = Module.finrank (ZMod 2) shifts := by
  intro shifts masks orth
  let projection := (LinearMap.fst (ZMod 2) (Bits n) (Bits n)).comp labels.subtype
  let includeMask := LinearMap.inr (ZMod 2) (Bits n) (Bits n)
  have hRange : LinearMap.range projection = shifts := by
    dsimp only [projection, shifts]
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hMappedKer : (LinearMap.ker projection).map labels.subtype = masks.map includeMask := by
    dsimp only [projection, masks, includeMask]
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype, LinearMap.ker_fst,
      Submodule.map_comap_eq, inf_comm]
  have hKer : Module.finrank (ZMod 2) (LinearMap.ker projection) =
      Module.finrank (ZMod 2) masks := by
    rw [← Submodule.finrank_map_subtype_eq labels (LinearMap.ker projection), hMappedKer]
    exact (Submodule.equivMapOfInjective includeMask LinearMap.inr_injective masks).finrank_eq.symm
  have hSum : Module.finrank (ZMod 2) shifts + Module.finrank (ZMod 2) masks = n := by
    have hRank := projection.finrank_range_add_finrank_ker
    rw [hRange, hKer, hdim] at hRank
    exact hRank
  refine ⟨hSum, ?_⟩
  have hOrth : Module.finrank (ZMod 2) masks + Module.finrank (ZMod 2) orth = n := by
    simpa only [LinearEquiv.finrank_map_eq, Module.finrank_pi, Fintype.card_fin] using
      Subspace.finrank_add_finrank_dualCoannihilator_eq
        (masks.map (dotProductEquiv (ZMod 2) (Fin n)).toLinearMap)
  omega
