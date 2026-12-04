import LeanWorkspace.Proofs.O2M3.Defs
import LeanWorkspace.Proofs.O2M3.Det
import LeanWorkspace.Proofs.O2M3.Pivot
import LeanWorkspace.Proofs.O2M3.Cramer

open O2 Matrix
open scoped BigOperators
open O2M3 (F)

private theorem exists_reduced_pivot {n k : ℕ} (hk : k ≤ 5)
    (ρ : GaussianInt →+* F) (hρ : ρ ⟨0, 1⟩ = 256) (g : Fin k → O2.Ket GaussianInt n)
    (hg : ∀ j, O2.IsQuadraticKet (⟨0, 1⟩ : GaussianInt) (g j))
    (hi : LinearIndependent ℂ (fun j x => (g j x : ℂ))) :
    ∃ rows : Fin k → O2.Bits n,
      ρ (Matrix.of fun (j : Fin k) (l : Fin k) => g l (rows j)).det ≠ 0 := by
  obtain ⟨rows, hrows⟩ := O2M3.independent_columns_have_nonsingular_rows
    (fun j x => (g j x : ℂ)) hi
  let minor : Matrix (Fin k) (Fin k) GaussianInt := Matrix.of fun row col => g col (rows row)
  have hdet : minor.det ≠ 0 := by
    intro hzero
    change (GaussianInt.toComplex.mapMatrix minor).det ≠ 0 at hrows
    exact hrows (by rw [← GaussianInt.toComplex.map_det, hzero, map_zero])
  have himag : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  have hunit (row col : Fin k) : ‖(minor row col : ℂ)‖ ≤ 1 := by
    change ‖(g col (rows row) : ℂ)‖ ≤ 1
    obtain ⟨d, pivot, base, dirs, phase, quad, _, _, _, _, heq⟩ := hg col
    rw [heq]
    dsimp only [quadraticKet]
    split
    · change ‖GaussianInt.toComplex (_ ^ _)‖ ≤ 1
      simp only [map_pow, himag, norm_pow, Complex.norm_I, one_pow, le_refl]
    · change ‖GaussianInt.toComplex 0‖ ≤ 1
      simp
  exact ⟨rows, O2M3.small_gaussian_det_reduces_nonzero hk minor hunit ρ hρ hdet⟩

theorem O2M3.reduce_small_quadratic_cover {n k : ℕ} (hk : k ≤ 5) (ρ : GaussianInt →+* F) (hρ : ρ ⟨0, 1⟩ = 256) (g : Fin k → O2.Ket GaussianInt n) (hg : ∀ j, O2.IsQuadraticKet (⟨0, 1⟩ : GaussianInt) (g j)) (columns : Fin 2 → O2.Ket GaussianInt n) (hspan : ∀ b, (fun x => (columns b x : ℂ)) ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ)))) :
    (∀ b, (fun x => ρ (columns b x)) ∈ Submodule.span F (Set.range (fun j x => ρ (g j x)))) ∧
  (LinearIndependent ℂ (fun j x => (g j x : ℂ)) → LinearIndependent F (fun j x => ρ (g j x))) := by
  constructor
  · let complex : Fin k → O2.Ket ℂ n := fun j x => (g j x : ℂ)
    let r := Module.finrank ℂ (Submodule.span ℂ (Set.range complex))
    have hr : r ≤ k := by
      simpa only [r, Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℂ) complex
    obtain ⟨basis, hbasis, hbasisSpan, hbasisIndependent⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range complex)
    choose index hindex using hbasis
    let selected : Fin r → O2.Ket GaussianInt n := g ∘ index
    have hselected : (fun j x => (selected j x : ℂ)) = basis := funext hindex
    have hi : LinearIndependent ℂ (fun j x => (selected j x : ℂ)) := by
      rwa [hselected]
    obtain ⟨rows, hrows⟩ := exists_reduced_pivot (hr.trans hk) ρ hρ selected
      (fun j => hg (index j)) hi
    intro b
    have hb : (fun x => (columns b x : ℂ)) ∈
        Submodule.span ℂ (Set.range (fun j x => (selected j x : ℂ))) := by
      rw [hselected, hbasisSpan]
      exact hspan b
    have hreduce := O2M3.reduce_span_via_pivot_minor selected (columns b) rows ρ hrows hb
    refine (Submodule.span_mono ?_) hreduce
    rintro _ ⟨j, rfl⟩
    exact ⟨index j, rfl⟩
  · intro hi
    obtain ⟨rows, hrows⟩ := exists_reduced_pivot hk ρ hρ g hg hi
    let restrict : O2.Ket F n →ₗ[F] (Fin k → F) :=
      LinearMap.pi fun row : Fin k => LinearMap.proj (rows row)
    let minor : Matrix (Fin k) (Fin k) GaussianInt := Matrix.of fun row col => g col (rows row)
    apply LinearIndependent.of_comp restrict
    exact Matrix.linearIndependent_cols_of_det_ne_zero (A := ρ.mapMatrix minor)
      (by rwa [← ρ.map_det])
