import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

theorem O2.binary_coordinate_chart {n : ℕ} (D : Submodule (ZMod 2) (Bits n)) :
    ∃ (d : ℕ) (pivot : Fin d → Fin n) (dirs : Fin d → Bits n),
  d ≤ n ∧ StrictMono pivot ∧ (∀ j, dirs j ∈ D) ∧
  (∀ j k, dirs j (pivot k) = if j = k then 1 else 0) ∧
  ∀ x ∈ D, x = ∑ j, x (pivot j) • dirs j := by
  classical
  let coord (index : Fin n) : Module.Dual (ZMod 2) D :=
    (LinearMap.proj index).comp D.subtype
  have coord_span : Submodule.span (ZMod 2) (Set.range coord) = ⊤ := by
    let ambient := (Pi.basisFun (ZMod 2) (Fin n)).dualBasis
    have restricted : D.subtype.dualMap ∘ ambient = coord := by
      funext index
      ext vector
      change ambient index (vector : Bits n) = (vector : Bits n) index
      exact (Pi.basisFun (ZMod 2) (Fin n)).dualBasis_apply index vector |>.trans
        (Pi.basisFun_repr (ZMod 2) (Fin n) vector index)
    rw [← restricted, Set.range_comp, ← Submodule.map_span, ambient.span_eq,
      Submodule.map_top, LinearMap.range_eq_top]
    exact LinearMap.dualMap_surjective_of_injective D.injective_subtype
  have empty_indep : LinearIndepOn (ZMod 2) coord (∅ : Set (Fin n)) :=
    linearIndependent_empty_type
  obtain ⟨indices, -, -, spans, indep⟩ :=
    exists_linearIndepOn_extension empty_indep (Set.empty_subset Set.univ)
  let selected := indices.toFinite.toFinset
  let pivot : Fin selected.card → Fin n := selected.orderEmbOfFin rfl
  have pivot_mono : StrictMono pivot := (selected.orderEmbOfFin rfl).strictMono
  have pivot_range : Set.range pivot = indices :=
    (selected.range_orderEmbOfFin rfl).trans indices.toFinite.coe_toFinset
  have pivot_indep : LinearIndependent (ZMod 2) (coord ∘ pivot) := by
    let toIndices (index : Fin selected.card) : indices :=
      ⟨pivot index, pivot_range ▸ Set.mem_range_self index⟩
    exact indep.comp toIndices (fun _ _ equal =>
      pivot_mono.injective (congrArg (fun index : indices => index.val) equal))
  have pivot_span : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (coord ∘ pivot)) := by
    rw [Set.range_comp, pivot_range, ← coord_span]
    exact Submodule.span_le.mpr (by simpa only [Set.image_univ] using spans)
  let dual := Module.Basis.mk pivot_indep pivot_span
  let chart := (Module.evalEquiv (ZMod 2) D).trans dual.dualBasis.equivFun
  have chart_coord (vector : D) (index : Fin selected.card) :
      chart vector index = (vector : Bits n) (pivot index) := by
    change dual.dualBasis.equivFun (Module.evalEquiv (ZMod 2) D vector) index = _
    rw [Module.Basis.dualBasis_equivFun, Module.evalEquiv_apply, Module.Dual.eval_apply,
      Module.Basis.mk_apply]
    rfl
  let basis := Module.Basis.ofEquivFun chart
  have basis_coord (vector : D) (index : Fin selected.card) :
      basis.equivFun vector index = (vector : Bits n) (pivot index) := by
    simpa only [basis, Module.Basis.equivFun_ofEquivFun] using chart_coord vector index
  refine ⟨selected.card, pivot, fun index => (basis index : Bits n),
    (Finset.card_le_univ selected).trans_eq (Fintype.card_fin n),
    pivot_mono, fun index => (basis index).property, ?_, ?_⟩
  · intro left right
    exact (basis_coord (basis left) right).symm.trans (basis.equivFun_self left right)
  · intro x hx
    let vector : D := ⟨x, hx⟩
    have expansion := basis.sum_equivFun vector
    simp_rw [basis_coord] at expansion
    have result := congrArg D.subtype expansion
    simp only [map_sum, map_smul] at result
    exact result.symm
