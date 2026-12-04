import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.FiniteObstruction
import LeanWorkspace.Proofs.O2M2.Pivots
import LeanWorkspace.Proofs.O2M2.BaseChange
import LeanWorkspace.Proofs.O2M2.ReflectRays

open O2 Matrix
open scoped BigOperators

open O2M2

theorem O2M2.complex_branch_has_no_zero_or_triple (kind : Fin 4) (u v w : O2.Ket GaussianInt 4) (hu : O2.IsQuadraticKet ⟨0, 1⟩ u) (hv : O2.IsQuadraticKet ⟨0, 1⟩ v) (hw : O2.IsQuadraticKet ⟨0, 1⟩ w) :
    let uc : O2.Ket ℂ 4 := fun x => u x
let vc : O2.Ket ℂ 4 := fun x => v x
let wc : O2.Ket ℂ 4 := fun x => w x
let Q := branchQuotient Complex.I kind
(target Complex.I kind 0 (pivotRows kind 0) * target Complex.I kind 1 (pivotRows kind 1) ≠
  target Complex.I kind 0 (pivotRows kind 1) * target Complex.I kind 1 (pivotRows kind 0)) ∧
Q uc ≠ 0 ∧ (O2.MinorsZero (Q uc) (Q vc) → O2.MinorsZero (Q uc) (Q wc) →
  O2.MinorsZero uc vc ∨ O2.MinorsZero uc wc ∨ O2.MinorsZero vc wc) := by
  dsimp only
  obtain ⟨_, ρ, hρ⟩ := O2.fermat_prime_gaussian_reduction
  have himag : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  obtain ⟨complexTarget, complexQuotient⟩ :=
    branch_quotient_commutes_with_ring_maps GaussianInt.toComplex ⟨0, 1⟩ kind
  obtain ⟨reducedTarget, reducedQuotient⟩ :=
    branch_quotient_commutes_with_ring_maps ρ ⟨0, 1⟩ kind
  rw [himag] at complexTarget complexQuotient
  rw [hρ] at reducedTarget reducedQuotient
  have reduceQuadratic := (O2.ring_map_chart_and_parity_quotient ρ ⟨0, 1⟩).1 (n := 4)
  rw [hρ] at reduceQuadratic
  obtain ⟨finiteNonzero, finiteTriple⟩ := finite_branch_has_no_zero_or_triple kind
    (fun x => ρ (u x)) (fun x => ρ (v x)) (fun x => ρ (w x))
    (reduceQuadratic u hu) (reduceQuadratic v hv) (reduceQuadratic w hw)
  have reduceMinors (left right : O2.Ket GaussianInt 4)
      (hminors : O2.MinorsZero (branchQuotient Complex.I kind (fun x => (left x : ℂ)))
        (branchQuotient Complex.I kind (fun x => (right x : ℂ)))) :
      O2.MinorsZero (branchQuotient (256 : F) kind (fun x => ρ (left x)))
        (branchQuotient (256 : F) kind (fun x => ρ (right x))) := by
    intro coord other
    rw [← reducedQuotient left coord, ← reducedQuotient right other,
      ← reducedQuotient left other, ← reducedQuotient right coord, ← map_mul, ← map_mul]
    apply congrArg ρ
    apply GaussianInt.toComplex_injective
    simpa only [map_mul, complexQuotient] using hminors coord other
  refine ⟨?_, ?_, ?_⟩
  · intro hsingular
    apply branch_pivots_are_nonsingular kind
    rw [← reducedTarget, ← reducedTarget, ← reducedTarget, ← reducedTarget,
      ← map_mul, ← map_mul]
    apply congrArg ρ
    apply GaussianInt.toComplex_injective
    simpa only [map_mul, complexTarget] using hsingular
  · intro hzero
    apply finiteNonzero
    funext coord
    rw [← reducedQuotient u coord]
    have hzeroGaussian : branchQuotient (⟨0, 1⟩ : GaussianInt) kind u coord = 0 := by
      apply GaussianInt.toComplex_injective
      rw [complexQuotient, map_zero]
      exact congrFun hzero coord
    rw [hzeroGaussian, map_zero, Pi.zero_apply]
  · intro huv huw
    rcases finiteTriple (reduceMinors u v huv) (reduceMinors u w huw) with huv | huw | hvw
    · exact Or.inl (finite_quadratic_ray_equality_reflects_to_complex ρ hρ u v hu hv huv)
    · exact Or.inr (Or.inl (finite_quadratic_ray_equality_reflects_to_complex ρ hρ u w hu hw huw))
    · exact Or.inr (Or.inr (finite_quadratic_ray_equality_reflects_to_complex ρ hρ v w hv hw hvw))
