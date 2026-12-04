import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

-- The parity check has the all-ones mask. The other five checks
-- have both their shift and their mask supported on {0, g}.
private def atom2Labels (g : Fin 6) : O2.Bits 6 × O2.Bits 6 :=
  (O2M2.point ((![0, 3, 5, 9, 17, 33] : Fin 6 → ℕ) g),
   O2M2.point ((![63, 3, 5, 9, 17, 33] : Fin 6 → ℕ) g))

private def atom2Phase (g : Fin 6) : ZMod 4 :=
  if g = 0 then 0 else 2

private theorem atom2Labels_independent : LinearIndependent (ZMod 2) atom2Labels := by
  have shiftEntry : ∀ (g : Fin 6) (j : Fin 5),
      (atom2Labels g).1 j.succ = if g = j.succ then 1 else 0 := by decide
  have maskEntry : ∀ g : Fin 6, (atom2Labels g).2 0 = 1 := by decide
  rw [Fintype.linearIndependent_iff]
  intro coeff h
  have tailZero (j : Fin 5) : coeff j.succ = 0 := by
    let coord := (LinearMap.proj j.succ).comp
      (LinearMap.fst (ZMod 2) (O2.Bits 6) (O2.Bits 6))
    have hcoord := congrArg coord h
    simpa [coord, map_sum, shiftEntry, mul_ite] using hcoord
  have headZero : coeff 0 = 0 := by
    let coord := (LinearMap.proj (0 : Fin 6)).comp
      (LinearMap.snd (ZMod 2) (O2.Bits 6) (O2.Bits 6))
    have hcoord := congrArg coord h
    simpa [coord, map_sum, maskEntry, Fin.sum_univ_succ, tailZero] using hcoord
  exact Fin.cases headZero tailZero

private theorem atom2Points_surjective :
    Function.Surjective (fun i : Fin 64 => O2M2.point (n := 6) i.val) := by
  have indexPoint : ∀ i : Fin 64, O2.bitIndex (O2M2.point (n := 6) i.val) = i.val := by
    decide
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩).2
  · intro i j h
    apply Fin.ext
    simpa only [indexPoint] using congrArg O2.bitIndex h
  · simp [ZMod.card]

private theorem atom2Fixed_coordinates : ∀ (g : Fin 6) (i : Fin 64),
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (atom2Labels g) (atom2Phase g)
        (O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 2) (O2M2.point i.val) =
      O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 2 (O2M2.point i.val) := by
  decide

theorem O2M4.qpg_atom2_certificate  :
    ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 2 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 2) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 2 := by
  refine ⟨atom2Labels, atom2Phase, O2M2.point 0, atom2Labels_independent, by decide, ?_⟩
  intro g
  funext x
  obtain ⟨i, rfl⟩ := atom2Points_surjective x
  exact atom2Fixed_coordinates g i
