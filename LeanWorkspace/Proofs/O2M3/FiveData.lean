import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

private theorem computationalBasis_isStab {n : ℕ} (base : Bits n) :
    IsStab (Pi.basisFun ℂ (Bits n) base) := by
  classical
  apply O2.quadratic_normal_form_is_stab
  refine ⟨0, Fin.elim0, base, 0, 0, 0, Nat.zero_le n, ?_, ?_, ?_, ?_⟩
  · intro index
    exact Fin.elim0 index
  · intro index
    exact Fin.elim0 index
  · intro index
    exact Fin.elim0 index
  · funext point
    simp [Pi.basisFun_apply, Pi.single_apply, quadraticKet, quadraticPhase]

private theorem computationalBasis_cover {n : ℕ} (ket : Ket ℂ n) :
    StabCover ket (Fintype.card (Bits n)) := by
  let index := Fintype.equivFin (Bits n)
  refine ⟨(Pi.basisFun ℂ (Bits n)) ∘ index.symm, ?_, ?_⟩
  · intro position
    exact computationalBasis_isStab (index.symm position)
  · rw [Set.range_comp, index.symm.range_eq_univ, Set.image_univ,
      (Pi.basisFun ℂ (Bits n)).span_eq]
    exact Submodule.mem_top

theorem O2M3.rank_below_six_gives_independent_gaussian_atoms (h : O2.stabRank (O2.magic 5) < 6) :
    ∃ g : Fin 5 → O2.Ket GaussianInt 5,
  (∀ j, O2.IsQuadraticKet (⟨0, 1⟩ : GaussianInt) (g j)) ∧
  LinearIndependent ℂ (fun j x => (g j x : ℂ)) ∧
  (∀ b : Fin 2, O2.parityKet Complex.I b ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ)))) := by
  classical
  have hrank : stabRank (magic 5) = 5 := by
    have hlower := O2M2.stabRank_T5_ge_5
    omega
  have hnonempty : {size | StabCover (magic 5) size}.Nonempty :=
    ⟨_, computationalBasis_cover (magic 5)⟩
  have hcover : StabCover (magic 5) (stabRank (magic 5)) := Nat.sInf_mem hnonempty
  rw [hrank] at hcover
  obtain ⟨gaussian, hquadratic, heven, hodd⟩ := O2.pauli_cover_gives_gaussian_plane_cover hcover
  let atoms : Fin 5 → Ket ℂ 5 := fun index point => (gaussian index point : ℂ)
  have hparity (parity : Fin 2) : parityKet Complex.I parity ∈ Submodule.span ℂ (Set.range atoms) := by
    fin_cases parity
    · exact heven
    · exact hodd
  refine ⟨gaussian, hquadratic, ?_, hparity⟩
  change LinearIndependent ℂ atoms
  by_contra hdependent
  rw [linearIndependent_iff_notMem_span] at hdependent
  obtain ⟨removed, hremoved⟩ := not_forall.mp hdependent
  let remaining : Fin 4 → Ket ℂ 5 := atoms ∘ removed.succAbove
  have hrange : Set.range remaining = atoms '' (Set.univ \ {removed}) := by
    simp only [remaining, Set.range_comp, Fin.range_succAbove, Set.compl_eq_univ_sdiff]
  have hremovedSpan : atoms removed ∈ Submodule.span ℂ (Set.range remaining) := by
    rw [hrange]
    exact not_not.mp hremoved
  have hspan : Submodule.span ℂ (Set.range atoms) ≤ Submodule.span ℂ (Set.range remaining) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨index, rfl⟩
    by_cases heq : index = removed
    · simpa [heq] using hremovedSpan
    · apply Submodule.subset_span
      rw [hrange]
      exact ⟨index, by simp [heq], rfl⟩
  apply O2M2.five_qubit_no_small_pauli_cover
  refine ⟨remaining, ?_, ?_⟩
  · intro position
    have himag : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
      simp [GaussianInt.toComplex_def']
    apply O2.quadratic_normal_form_is_stab
    rw [← himag]
    exact (O2.ring_map_chart_and_parity_quotient GaussianInt.toComplex
      (⟨0, 1⟩ : GaussianInt)).1 _ (hquadratic (removed.succAbove position))
  · rw [(O2.magic_parity_expansion 5).2.2]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hspan heven)
      (Submodule.smul_mem _ _ (hspan hodd)))
