import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.StabNormal
import LeanWorkspace.Proofs.O2.MagicPlane

open Matrix
open scoped BigOperators

open O2

theorem O2.pauli_cover_gives_gaussian_plane_cover {n k : ℕ} (hcover : StabCover (magic n) k) :
    ∃ g : Fin k → Ket GaussianInt n,
  (∀ j, IsQuadraticKet (⟨0, 1⟩ : GaussianInt) (g j)) ∧
  parityKet Complex.I 0 ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ))) ∧
  parityKet Complex.I 1 ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ))) := by
  obtain ⟨atoms, hstab, hmagic⟩ := hcover
  choose scale g _hscale hquadratic hrepr using
    fun index => stab_has_quadratic_normal_form (atoms index) (hstab index)
  have hle : Submodule.span ℂ (Set.range atoms) ≤
      Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨index, rfl⟩
    rw [hrepr index]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self index))
  exact ⟨g, hquadratic, magic_span_contains_parity_plane g (hle hmagic)⟩
