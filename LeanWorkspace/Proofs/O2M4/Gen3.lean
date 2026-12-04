import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

private def atom3Sample : O2.Bits 6 := Pi.single 0 1

/-- The signed all-qubit X shift and five signed Z checks on pairs containing qubit 0. -/
private def atom3Labels (g : Fin 6) : O2.Bits 6 × O2.Bits 6 :=
  if g = 0 then (1, 0) else (0, atom3Sample + Pi.single g 1)

private def atom3Read (g : Fin 6) : (O2.Bits 6 × O2.Bits 6) →ₗ[ZMod 2] ZMod 2 :=
  if g = 0 then (LinearMap.proj 0).comp (LinearMap.fst _ _ _)
  else (LinearMap.proj g).comp (LinearMap.snd _ _ _)

private theorem atom3Read_label (g h : Fin 6) :
    atom3Read g (atom3Labels h) = if h = g then 1 else 0 := by
  decide +revert

private theorem atom3Independent : LinearIndependent (ZMod 2) atom3Labels := by
  rw [Fintype.linearIndependent_iff]
  intro coeff vanish g
  have hg := congrArg (atom3Read g) vanish
  simpa only [map_sum, map_smul, map_zero, atom3Read_label, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hg

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem atom3Fixed : ∀ (g : Fin 6) (x : O2.Bits 6),
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (atom3Labels g) 2
      (O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 3) x =
        O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 3 x := by
  decide +kernel

theorem O2M4.qpg_atom3_certificate  :
    ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 3 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 3) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 3 := by
  refine ⟨atom3Labels, fun _ => 2, atom3Sample, atom3Independent, ?_, ?_⟩
  · decide
  · intro g
    funext x
    exact atom3Fixed g x
