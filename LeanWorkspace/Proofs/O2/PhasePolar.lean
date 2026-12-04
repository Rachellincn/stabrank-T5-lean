import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

private def phaseDouble : ZMod 2 →+ ZMod 4 where
  toFun bit := 2 * (bit.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

private theorem phaseDouble_natCast (number : ℕ) :
    phaseDouble (number : ZMod 2) = 2 * (number : ZMod 4) := by
  calc
    phaseDouble (number : ZMod 2) = phaseDouble (number • (1 : ZMod 2)) := by rw [nsmul_one]
    _ = number • phaseDouble 1 := map_nsmul _ _ _
    _ = 2 * (number : ZMod 4) := by
      rw [show phaseDouble 1 = 2 from rfl, nsmul_eq_mul, mul_comm]

private theorem phase_mul_add (coeff : ZMod 4) (left right : ZMod 2) :
    coeff * ((left + right).val : ZMod 4) =
      coeff * left.val + coeff * right.val + phaseDouble ((coeff.val : ZMod 2) * right * left) := by
  revert coeff left right
  decide

theorem O2.quadratic_phase_polarization {d : ℕ} (phase : Fin d → ZMod 4) (quad : Fin d → Fin d → ZMod 2) :
    ∃ B : Bits d →ₗ[ZMod 2] Bits d, ∀ x y : Bits d,
  quadraticPhase phase quad (x + y) = quadraticPhase phase quad x +
    quadraticPhase phase quad y + 2 * (dotProduct (B y) x).val := by
  let upper (row col : Fin d) := if row < col then quad row col else 0
  let diag : Bits d →ₗ[ZMod 2] Bits d :=
    LinearMap.pi fun idx => ((phase idx).val : ZMod 2) • LinearMap.proj idx
  let cross (row col : Fin d) : Bits d →ₗ[ZMod 2] Bits d :=
    (LinearMap.proj col).smulRight (Pi.single row (upper row col)) +
      (LinearMap.proj row).smulRight (Pi.single col (upper row col))
  let B := diag + ∑ row, ∑ col, cross row col
  refine ⟨B, ?_⟩
  intro x y
  let linearPart (bits : Bits d) : ZMod 4 := ∑ idx, phase idx * (bits idx).val
  let quadPart (bits : Bits d) : ZMod 2 := ∑ row, ∑ col, upper row col * bits row * bits col
  let diagPolar : ZMod 2 := ∑ idx, ((phase idx).val : ZMod 2) * y idx * x idx
  let crossPolar : ZMod 2 := ∑ row, ∑ col, upper row col * (x row * y col + y row * x col)
  have splitPhase (bits : Bits d) :
      quadraticPhase phase quad bits = linearPart bits + phaseDouble (quadPart bits) := by
    rw [quadraticPhase, ← phaseDouble_natCast]
    congr 2
    simp only [quadPart, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro col _
    by_cases order : row < col <;> simp [upper, order, Nat.cast_mul]
  have linearAdd :
      linearPart (x + y) = linearPart x + linearPart y + phaseDouble diagPolar := by
    simp only [linearPart, diagPolar, map_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun idx _ => phase_mul_add (phase idx) (x idx) (y idx)
  have quadAdd : quadPart (x + y) = quadPart x + quadPart y + crossPolar := by
    simp only [quadPart, crossPolar, ← Finset.sum_add_distrib, Pi.add_apply]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro col _
    ring
  have crossDot (row col : Fin d) :
      dotProduct (cross row col y) x = upper row col * (x row * y col + y row * x col) := by
    simp only [cross, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    ring
  have dotB : dotProduct (B y) x = diagPolar + crossPolar := by
    have diagDot : dotProduct (diag y) x = diagPolar := rfl
    simp only [B, LinearMap.add_apply, LinearMap.sum_apply, add_dotProduct, sum_dotProduct,
      diagDot, crossDot, crossPolar]
  change quadraticPhase phase quad (x + y) =
    quadraticPhase phase quad x + quadraticPhase phase quad y + phaseDouble (dotProduct (B y) x)
  simp only [splitPhase, linearAdd, quadAdd, dotB, map_add]
  abel
