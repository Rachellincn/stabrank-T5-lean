import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

theorem O2.parity_vectors_in_quotient_kernel {R : Type} [Field R] (imag : R) (n : ℕ) :
    LinearIndependent R (![parityKet imag 0, parityKet imag 1] : Fin 2 → Ket R (n+1)) ∧
  quotientKet imag (parityKet imag 0 : Ket R (n+1)) = 0 ∧
  quotientKet imag (parityKet imag 1 : Ket R (n+1)) = 0 := by
  let firstBit : Bits (n+1) := Pi.single (0 : Fin (n+1)) 1
  have weightZero : weight (0 : Bits (n+1)) = 0 := by
    simp [weight]
  have weightFirstBit : weight firstBit = 1 := by
    simp [firstBit, weight, Fin.sum_univ_succ, Pi.single_eq_of_ne, ZMod.val_one]
  have evenAtZero : parityKet imag 0 (0 : Bits (n+1)) = 1 := by
    simp [parityKet, weightZero]
  have oddAtZero : parityKet imag 1 (0 : Bits (n+1)) = 0 := by
    simp [parityKet, weightZero]
  have evenAtFirstBit : parityKet imag 0 firstBit = 0 := by
    simp [parityKet, weightFirstBit]
  have oddAtFirstBit : parityKet imag 1 firstBit = 1 := by
    simp [parityKet, weightFirstBit]
  refine ⟨linearIndependent_fin2.mpr ⟨?_, ?_⟩, ?_⟩
  · intro vanishes
    exact (one_ne_zero : (1 : R) ≠ 0) (by
      simpa [oddAtFirstBit] using congrFun vanishes firstBit)
  · intro coeff equal
    exact (zero_ne_one : (0 : R) ≠ 1) (by
      simpa [Pi.smul_apply, oddAtZero, evenAtZero] using congrFun equal (0 : Bits (n+1)))
  · constructor <;>
      simp only [quotientKet, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, LinearMap.proj_apply] <;>
      change _ - parityKet imag _ (0 : Bits (n+1)) • _ - parityKet imag _ firstBit • _ = 0 <;>
      simp [evenAtZero, oddAtZero, evenAtFirstBit, oddAtFirstBit]
