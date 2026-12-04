import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

theorem O2.dimension_of_projected_cover {F M N : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] {k : ℕ} (atoms : Fin k → M) (plane : Fin 2 → M) (Q : M →ₗ[F] N) (hind : LinearIndependent F plane) (hplane : ∀ j, plane j ∈ Submodule.span F (Set.range atoms)) (hker : ∀ j, Q (plane j) = 0) :
    2 + Module.finrank F (Submodule.span F (Set.range (fun j => Q (atoms j)))) ≤ k := by
  let cover := Submodule.span F (Set.range atoms)
  let _ : Module.Finite F cover := Module.Finite.span_of_finite F (Set.finite_range atoms)
  let restricted := Q.domRestrict cover
  have hrange : LinearMap.range restricted =
      Submodule.span F (Set.range (fun j => Q (atoms j))) := by
    rw [LinearMap.range_domRestrict]
    change (Submodule.span F (Set.range atoms)).map Q = _
    rw [Submodule.map_span, Set.range_comp' (Q : M → N) atoms]
  let planeInKer : Fin 2 → LinearMap.ker restricted := fun j =>
    ⟨⟨plane j, hplane j⟩, LinearMap.mem_ker.mpr (hker j)⟩
  have hindKer : LinearIndependent F planeInKer := by
    apply LinearIndependent.of_comp (cover.subtype.comp (LinearMap.ker restricted).subtype)
    exact hind
  have hnullity : 2 ≤ Module.finrank F (LinearMap.ker restricted) := by
    simpa only [Fintype.card_fin] using hindKer.fintype_card_le_finrank
  rw [← hrange]
  calc
    2 + Module.finrank F (LinearMap.range restricted) ≤
        Module.finrank F (LinearMap.ker restricted) +
          Module.finrank F (LinearMap.range restricted) := Nat.add_le_add_right hnullity _
    _ = Module.finrank F cover := by
      rw [Nat.add_comm, LinearMap.finrank_range_add_finrank_ker]
    _ ≤ k := by
      change (Set.range atoms).finrank F ≤ k
      simpa only [Fintype.card_fin] using finrank_range_le_card (R := F) atoms
