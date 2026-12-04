import LeanWorkspace.Proofs.O2M2.Defs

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

private theorem padCover {n smaller larger : ℕ} {ket : Ket ℂ n}
    (hle : smaller ≤ larger) (cover : StabCover ket smaller) : StabCover ket larger := by
  obtain ⟨atoms, hstab, hspan⟩ := cover
  let padded (position : Fin larger) : Ket ℂ n :=
    if bound : position.val < smaller then atoms ⟨position.val, bound⟩
    else Pi.basisFun ℂ (Bits n) 0
  refine ⟨padded, ?_, ?_⟩
  · intro position
    unfold padded
    split
    · exact hstab _
    · exact computationalBasis_isStab 0
  · refine Submodule.span_mono (R := ℂ) ?_ hspan
    rintro _ ⟨position, rfl⟩
    exact ⟨Fin.castLE hle position, dite_eq_left position.isLt⟩

theorem O2M2.rank_lower_bound_iff_no_four_atom_cover  :
    5 ≤ O2.stabRank (O2.magic 5) ↔ ¬ O2.StabCover (O2.magic 5) 4 := by
  constructor
  · intro hlower
    exact Nat.notMem_of_lt_sInf hlower
  · intro hnoFour
    by_contra! hlower
    have hnonempty : {size | StabCover (magic 5) size}.Nonempty :=
      ⟨_, computationalBasis_cover (magic 5)⟩
    have hminimal : StabCover (magic 5) (stabRank (magic 5)) := Nat.sInf_mem hnonempty
    exact hnoFour (padCover (by omega) hminimal)
