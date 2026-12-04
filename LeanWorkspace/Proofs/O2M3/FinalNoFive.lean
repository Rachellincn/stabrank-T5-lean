import LeanWorkspace.Proofs.O2M3.Defs
import LeanWorkspace.Proofs.O2M3.AnchorSpan
import LeanWorkspace.Proofs.O2M3.FinalSym
import LeanWorkspace.Proofs.O2M3.Final0
import LeanWorkspace.Proofs.O2M3.Final1
import LeanWorkspace.Proofs.O2M3.Final2
import LeanWorkspace.Proofs.O2M3.Final3
import LeanWorkspace.Proofs.O2M3.Final4
import LeanWorkspace.Proofs.O2M3.Final5
import LeanWorkspace.Proofs.O2M3.Final6

open O2 Matrix
open scoped BigOperators

open O2M3

theorem O2M3.independent_survivors_do_not_cover (u : Fin 5 → O2.Ket F 5) (hu : ∀ j, u j ∈ survivors) (hi : LinearIndependent F u) :
    ¬ (∀ b : Fin 2, O2.parityKet (256 : F) b ∈ Submodule.span F (Set.range u)) := by
  classical
  intro hcover
  let V := Submodule.span F (Set.range u)
  have hdimV : Module.finrank F V = 5 := by
    simpa only [V, Fintype.card_fin] using finrank_span_eq_card hi
  let columns : Fin 2 → Ket F 5 := parityKet 256
  have hcolumns : columns = ![parityKet 256 0, parityKet 256 1] := by
    funext b
    fin_cases b <;> rfl
  have hcols : LinearIndependent F columns := by
    rw [hcolumns]
    exact (parity_vectors_in_quotient_kernel (256 : F) 4).1
  let atoms := Finset.univ.image u
  have hatoms : (↑atoms : Set (Ket F 5)) = Set.range u := by
    change (↑(Finset.univ.image u) : Set (Ket F 5)) = Set.range u
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hcard : atoms.card ≤ 5 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := u))
  have hpool : (↑atoms : Set (Ket F 5)) ⊆ survivors := by
    rw [hatoms]
    exact Set.range_subset_iff.mpr hu
  have hspan (b : Fin 2) : columns b ∈ Submodule.span F (↑atoms : Set (Ket F 5)) := by
    rw [hatoms]
    exact hcover b
  obtain ⟨r, anchors, _, hanchors, hspanAnchors, hdimAnchors, _⟩ :=
    small_cover_produces_spanning_anchors survivors columns hcols atoms hcard hpool hspan
  rw [hatoms] at hspanAnchors
  rw [hspanAnchors, hdimV] at hdimAnchors
  have hr : r = 3 := by omega
  subst r
  have hsurvivor (j : Fin 3) : anchors j ∈ survivors := hpool (hanchors j)
  obtain ⟨T, kind, scale, hscale, hfirst, hpreservesSurvivors, hpreservesPlane⟩ :=
    move_survivor_to_orbit_anchor (anchors 0) (hsurvivor 0)
  let v := T (anchors 1)
  let w := T (anchors 2)
  have hv : v ∈ survivors := hpreservesSurvivors ⟨anchors 1, hsurvivor 1, rfl⟩
  have hw : w ∈ survivors := hpreservesSurvivors ⟨anchors 2, hsurvivor 2, rfl⟩
  let W := Submodule.span F (Set.range columns ∪ {anchor kind, v, w})
  have himage : T.toLinearMap '' Set.range anchors = {scale • anchor kind, v, w} := by
    rw [← Set.range_comp]
    ext x
    simp only [Set.mem_range, Function.comp_apply, LinearEquiv.coe_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl hfirst
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, hfirst⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hmap : V.map T.toLinearMap = W := by
    change (Submodule.span F (Set.range u)).map T.toLinearMap = W
    rw [← hspanAnchors, Submodule.span_union, Submodule.map_sup, hpreservesPlane,
      Submodule.map_span, himage]
    dsimp only [W]
    rw [Submodule.span_union, Submodule.span_insert, Submodule.span_insert (anchor kind),
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hscale)]
  have hdimW : Module.finrank F W = 5 := by
    rw [← hmap, T.finrank_map_eq, hdimV]
  have hspanImage : W = Submodule.span F (T.toLinearMap '' Set.range u) := by
    rw [← Submodule.map_span]
    exact hmap.symm
  have hle : W ≤ Submodule.span F (survivors ∩ (W : Set (Ket F 5))) := by
    refine (le_of_eq hspanImage).trans (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨hpreservesSurvivors ⟨u j, hu j, rfl⟩, ?_⟩
    change T (u j) ∈ W
    rw [hspanImage]
    exact Submodule.subset_span ⟨u j, Set.mem_range_self j, rfl⟩
  have hlower := Submodule.finrank_mono hle
  rw [hdimW] at hlower
  have hupper : Module.finrank F (Submodule.span F (survivors ∩ (W : Set (Ket F 5)))) < 5 := by
    fin_cases kind
    · exact survivor_anchor_0_obstruction v w hv hw hdimW
    · exact survivor_anchor_1_obstruction v w hv hw hdimW
    · exact survivor_anchor_2_obstruction v w hv hw hdimW
    · exact survivor_anchor_3_obstruction v w hv hw hdimW
    · exact survivor_anchor_4_obstruction v w hv hw hdimW
    · exact survivor_anchor_5_obstruction v w hv hw hdimW
    · exact survivor_anchor_6_obstruction v w hv hw hdimW
  exact (not_lt_of_ge hlower) hupper
