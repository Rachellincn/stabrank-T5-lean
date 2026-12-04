import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

theorem O2M3.small_cover_produces_spanning_anchors {K : Type} [Field K] {n k : ℕ} (pool : Set (O2.Ket K n)) (columns : Fin 2 → O2.Ket K n) (hcols : LinearIndependent K columns) (atoms : Finset (O2.Ket K n)) (hcard : atoms.card ≤ k) (hpool : (↑atoms : Set (O2.Ket K n)) ⊆ pool) (hspan : ∀ b, columns b ∈ Submodule.span K (↑atoms : Set (O2.Ket K n))) :
    ∃ (r : ℕ) (anchors : Fin r → O2.Ket K n),
  2 + r ≤ k ∧ (∀ j, anchors j ∈ atoms) ∧
  let W := Submodule.span K (Set.range columns ∪ Set.range anchors)
  W = Submodule.span K (↑atoms : Set (O2.Ket K n)) ∧
  Module.finrank K W = 2 + r ∧ Submodule.span K (pool ∩ (W : Set (O2.Ket K n))) = W := by
  classical
  let V := Submodule.span K (↑atoms : Set (O2.Ket K n))
  let plane := Submodule.span K (Set.range columns)
  let projection := plane.mkQ
  let images := projection '' (↑atoms : Set (O2.Ket K n))
  let r := Module.finrank K (Submodule.span K images)
  have hplaneV : plane ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr hspan)
  have hker : LinearMap.ker projection = plane := plane.ker_mkQ
  have hmapV : V.map projection = Submodule.span K images := Submodule.map_span _ _
  obtain ⟨projected, hprojected, hprojectedSpan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K images
  change ∀ index, ∃ atom ∈ atoms, projection atom = projected index at hprojected
  choose anchors hanchors hprojection using hprojected
  let W := Submodule.span K (Set.range columns ∪ Set.range anchors)
  have hplaneW : plane ≤ W := Submodule.span_mono Set.subset_union_left
  have hWV : W ≤ V := Submodule.span_le.mpr <|
    Set.union_subset (Set.range_subset_iff.mpr hspan)
      (Set.range_subset_iff.mpr fun index => Submodule.subset_span (hanchors index))
  have hmapW : W.map projection = V.map projection := by
    refine le_antisymm (Submodule.map_mono hWV) ?_
    rw [hmapV, ← hprojectedSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨index, rfl⟩
    exact Submodule.mem_map.mpr
      ⟨anchors index, Submodule.subset_span (Or.inr (Set.mem_range_self index)), hprojection index⟩
  have hWEq : W = V := by
    have hkerW : LinearMap.ker projection ≤ W := hker.symm ▸ hplaneW
    have hkerV : LinearMap.ker projection ≤ V := hker.symm ▸ hplaneV
    calc
      W = (W.map projection).comap projection := (Submodule.comap_map_eq_self hkerW).symm
      _ = (V.map projection).comap projection := congrArg (Submodule.comap projection) hmapW
      _ = V := Submodule.comap_map_eq_self hkerV
  have hdimPlane : Module.finrank K plane = 2 := by
    simpa [plane] using finrank_span_eq_card hcols
  have hdimKer : Module.finrank K (LinearMap.ker (projection.domRestrict V)) = 2 := by
    rw [LinearMap.ker_domRestrict, hker]
    exact (Submodule.comapSubtypeEquivOfLe hplaneV).finrank_eq.trans hdimPlane
  have hdimV : Module.finrank K V = 2 + r := by
    have hdim := (projection.domRestrict V).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, hmapV, hdimKer, Nat.add_comm] at hdim
    exact hdim.symm
  refine ⟨r, anchors, ?_, hanchors, hWEq, ?_, ?_⟩
  · rw [← hdimV]
    exact (finrank_span_finset_le_card (R := K) atoms).trans hcard
  · change Module.finrank K W = 2 + r
    rw [hWEq, hdimV]
  · change Submodule.span K (pool ∩ (W : Set (O2.Ket K n))) = W
    rw [hWEq]
    exact le_antisymm (Submodule.span_le.mpr Set.inter_subset_right)
      (Submodule.span_mono fun _ hAtom => ⟨hpool hAtom, Submodule.subset_span hAtom⟩)
