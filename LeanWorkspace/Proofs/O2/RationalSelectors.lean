import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

theorem O2.rational_coordinate_selectors  :
    ∃ even odd : ℝ →ₗ[ℚ] ℚ,
  even 1 = 1 ∧ even invSqrtTwo = 0 ∧ odd 1 = 0 ∧ odd invSqrtTwo = 1 := by
  classical
  have irrational : Irrational invSqrtTwo := irrational_inv_iff.mpr irrational_sqrt_two
  have independent : LinearIndepOn ℚ id ({1, invSqrtTwo} : Set ℝ) :=
    linearIndepOn_id_pair one_ne_zero fun coeff heq =>
      irrational ⟨coeff, by simpa only [Rat.smul_one_eq_cast] using heq⟩
  let basis := Module.Basis.extend independent
  let evenIndex : independent.extend (Set.subset_univ _) :=
    ⟨1, independent.subset_extend _ (by simp)⟩
  let oddIndex : independent.extend (Set.subset_univ _) :=
    ⟨invSqrtTwo, independent.subset_extend _ (by simp)⟩
  have distinct : evenIndex ≠ oddIndex := by
    intro heq
    exact irrational ⟨1, by simpa only [Rat.cast_one] using congrArg Subtype.val heq⟩
  have evenVector : basis evenIndex = 1 := Module.Basis.extend_apply_self _ _
  have oddVector : basis oddIndex = invSqrtTwo := Module.Basis.extend_apply_self _ _
  suffices coordinates :
      basis.coord evenIndex (basis evenIndex) = 1 ∧
        basis.coord evenIndex (basis oddIndex) = 0 ∧
        basis.coord oddIndex (basis evenIndex) = 0 ∧
        basis.coord oddIndex (basis oddIndex) = 1 by
    exact ⟨basis.coord evenIndex, basis.coord oddIndex,
      by simpa only [evenVector, oddVector] using coordinates⟩
  simp [Module.Basis.coord_apply, distinct, Ne.symm distinct]
