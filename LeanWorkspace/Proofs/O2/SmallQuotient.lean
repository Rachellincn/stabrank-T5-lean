import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.CoverDimension
import LeanWorkspace.Proofs.O2.ParityQuotient

open Matrix
open scoped BigOperators

open O2

theorem O2.small_parity_cover_has_small_quotient {F : Type} [Field F] {n k : ℕ} (imag : F) (atoms : Fin k → Ket F (n+1)) (he : parityKet imag 0 ∈ Submodule.span F (Set.range atoms)) (ho : parityKet imag 1 ∈ Submodule.span F (Set.range atoms)) :
    2 ≤ k ∧
(k ≤ 2 → ∀ j, quotientKet imag (atoms j) = 0) ∧
(k ≤ 3 → ∀ j l, MinorsZero (quotientKet imag (atoms j)) (quotientKet imag (atoms l))) := by
  let plane : Fin 2 → Ket F (n+1) := ![parityKet imag 0, parityKet imag 1]
  let projected : Fin k → Ket F (n+1) := fun index => quotientKet imag (atoms index)
  let projectedSpan := Submodule.span F (Set.range projected)
  let _ : Module.Finite F projectedSpan := Module.Finite.span_of_finite F (Set.finite_range projected)
  obtain ⟨independent, evenInKernel, oddInKernel⟩ := parity_vectors_in_quotient_kernel imag n
  have dimensionBound : 2 + Module.finrank F projectedSpan ≤ k := by
    apply dimension_of_projected_cover atoms plane (quotientKet imag) independent
    · intro index
      fin_cases index
      · simpa [plane] using he
      · simpa [plane] using ho
    · intro index
      fin_cases index
      · simpa [plane] using evenInKernel
      · simpa [plane] using oddInKernel
  have member (index : Fin k) : projected index ∈ projectedSpan :=
    Submodule.subset_span (Set.mem_range_self index)
  refine ⟨by omega, ?_, ?_⟩
  · intro bound index
    have rankZero : Module.finrank F projectedSpan = 0 := by omega
    have spanZero : projectedSpan = ⊥ := Submodule.finrank_eq_zero.mp rankZero
    have inSpan := member index
    rw [spanZero] at inSpan
    simpa using inSpan
  · intro bound first second left right
    have rankAtMostOne : Module.finrank F projectedSpan ≤ 1 := by omega
    obtain ⟨generator, multiples⟩ := finrank_le_one_iff.mp rankAtMostOne
    obtain ⟨firstCoeff, firstMultiple⟩ := multiples ⟨projected first, member first⟩
    obtain ⟨secondCoeff, secondMultiple⟩ := multiples ⟨projected second, member second⟩
    have firstEq : firstCoeff • (generator : Ket F (n+1)) = projected first :=
      congrArg Subtype.val firstMultiple
    have secondEq : secondCoeff • (generator : Ket F (n+1)) = projected second :=
      congrArg Subtype.val secondMultiple
    change projected first left * projected second right =
      projected first right * projected second left
    rw [← firstEq, ← secondEq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
