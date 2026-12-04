import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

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

theorem O2M2.symmetric_polarization {d : ℕ} (phase : Fin d → ZMod 4) (quad : Fin d → Fin d → ZMod 2) :
    ∃ B : O2.Bits d →ₗ[ZMod 2] O2.Bits d,
  (∀ x y, O2.quadraticPhase phase quad (x + y) = O2.quadraticPhase phase quad x +
    O2.quadraticPhase phase quad y + 2 * (dotProduct (B y) x).val) ∧
  (∀ x y, dotProduct (B x) y = dotProduct (B y) x) := by
  let upper (row col : Fin d) := if row < col then quad row col else 0
  let diag : Bits d →ₗ[ZMod 2] Bits d :=
    LinearMap.pi fun idx => ((phase idx).val : ZMod 2) • LinearMap.proj idx
  let cross (row col : Fin d) : Bits d →ₗ[ZMod 2] Bits d :=
    (LinearMap.proj col).smulRight (Pi.single row (upper row col)) +
      (LinearMap.proj row).smulRight (Pi.single col (upper row col))
  let polarMap := diag + ∑ row, ∑ col, cross row col
  let linearPart (bits : Bits d) : ZMod 4 := ∑ idx, phase idx * (bits idx).val
  let quadPart (bits : Bits d) : ZMod 2 := ∑ row, ∑ col, upper row col * bits row * bits col
  let diagPolar (left right : Bits d) : ZMod 2 :=
    ∑ idx, ((phase idx).val : ZMod 2) * right idx * left idx
  let crossPolar (left right : Bits d) : ZMod 2 :=
    ∑ row, ∑ col, upper row col * (left row * right col + right row * left col)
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
  have dotPolar (left right : Bits d) :
      dotProduct (polarMap right) left = diagPolar left right + crossPolar left right := by
    have diagDot : dotProduct (diag right) left = diagPolar left right := rfl
    have crossDot (row col : Fin d) :
        dotProduct (cross row col right) left =
          upper row col * (left row * right col + right row * left col) := by
      simp only [cross, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
      ring
    simp only [polarMap, LinearMap.add_apply, LinearMap.sum_apply, add_dotProduct, sum_dotProduct,
      diagDot, crossDot, crossPolar]
  refine ⟨polarMap, ?_, ?_⟩
  · intro left right
    have linearAdd :
        linearPart (left + right) = linearPart left + linearPart right +
          phaseDouble (diagPolar left right) := by
      simp only [linearPart, diagPolar, map_sum, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_congr rfl fun idx _ => phase_mul_add (phase idx) (left idx) (right idx)
    have quadAdd : quadPart (left + right) = quadPart left + quadPart right + crossPolar left right := by
      simp only [quadPart, crossPolar, ← Finset.sum_add_distrib, Pi.add_apply]
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro col _
      ring
    change quadraticPhase phase quad (left + right) = quadraticPhase phase quad left +
      quadraticPhase phase quad right + phaseDouble (dotProduct (polarMap right) left)
    simp only [splitPhase, linearAdd, quadAdd, dotPolar, map_add]
    abel
  · intro left right
    simp only [dotPolar, diagPolar, crossPolar]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro idx _
      ring
    · apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro col _
      ring
