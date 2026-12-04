import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

theorem O2M2.two_column_cover_quotient_rank_bound {K : Type} [Field K] {n k : ℕ} (cols : Fin 2 → O2.Ket K n) (rows : Fin 2 → O2.Bits n) (hd : cols 0 (rows 0) * cols 1 (rows 1) ≠ cols 0 (rows 1) * cols 1 (rows 0)) (atoms : Fin k → O2.Ket K n) (hspan : ∀ b, cols b ∈ Submodule.span K (Set.range atoms)) :
    let Q := quotientPair cols rows
2 ≤ k ∧ (k ≤ 2 → ∀ j, Q (atoms j) = 0) ∧
  (k ≤ 3 → ∀ i j, O2.MinorsZero (Q (atoms i)) (Q (atoms j))) := by
  let delta := cols 0 (rows 0) * cols 1 (rows 1) - cols 0 (rows 1) * cols 1 (rows 0)
  have deltaNonzero : delta ≠ 0 := sub_ne_zero.mpr hd
  have independent : LinearIndependent K cols := by
    rw [Fintype.linearIndependent_iff]
    intro coeff combination
    rw [Fin.sum_univ_two] at combination
    have firstRow := congrFun combination (rows 0)
    have secondRow := congrFun combination (rows 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at firstRow secondRow
    have firstZero : coeff 0 = 0 := by
      apply (mul_eq_zero.mp (show delta * coeff 0 = 0 from ?_)).resolve_left deltaNonzero
      dsimp only [delta]
      linear_combination cols 1 (rows 1) * firstRow - cols 1 (rows 0) * secondRow
    have secondZero : coeff 1 = 0 := by
      apply (mul_eq_zero.mp (show delta * coeff 1 = 0 from ?_)).resolve_left deltaNonzero
      dsimp only [delta]
      linear_combination cols 0 (rows 0) * secondRow - cols 0 (rows 1) * firstRow
    exact Fin.forall_fin_two.mpr ⟨firstZero, secondZero⟩
  have inKernel : ∀ index : Fin 2, quotientPair cols rows (cols index) = 0 := by
    rw [Fin.forall_fin_two]
    constructor <;> funext coord <;>
      simp only [quotientPair, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] <;> ring
  let projected : Fin k → Ket K n := fun index => quotientPair cols rows (atoms index)
  let projectedSpan := Submodule.span K (Set.range projected)
  let _ : Module.Finite K projectedSpan := Module.Finite.span_of_finite K (Set.finite_range projected)
  have dimensionBound : 2 + Module.finrank K projectedSpan ≤ k :=
    O2.dimension_of_projected_cover atoms cols (quotientPair cols rows) independent hspan inKernel
  have member (index : Fin k) : projected index ∈ projectedSpan :=
    Submodule.subset_span (Set.mem_range_self index)
  refine ⟨by omega, ?_, ?_⟩
  · intro bound index
    have rankZero : Module.finrank K projectedSpan = 0 := by omega
    have spanZero : projectedSpan = ⊥ := Submodule.finrank_eq_zero.mp rankZero
    have inSpan := member index
    rw [spanZero] at inSpan
    simpa using inSpan
  · intro bound first second left right
    have rankAtMostOne : Module.finrank K projectedSpan ≤ 1 := by omega
    obtain ⟨generator, multiples⟩ := finrank_le_one_iff.mp rankAtMostOne
    obtain ⟨firstCoeff, firstMultiple⟩ := multiples ⟨projected first, member first⟩
    obtain ⟨secondCoeff, secondMultiple⟩ := multiples ⟨projected second, member second⟩
    have firstEq : firstCoeff • (generator : Ket K n) = projected first :=
      congrArg Subtype.val firstMultiple
    have secondEq : secondCoeff • (generator : Ket K n) = projected second :=
      congrArg Subtype.val secondMultiple
    change projected first left * projected second right =
      projected first right * projected second left
    rw [← firstEq, ← secondEq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
