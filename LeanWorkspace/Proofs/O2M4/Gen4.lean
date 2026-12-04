import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

private def atom4Sample : O2.Bits 6 := Pi.single 0 1

/-- The all-qubit parity check and the five shifts on pairs containing qubit 0,
with a phase mask at qubit 0 for each shift. -/
private def atom4Labels (g : Fin 6) : O2.Bits 6 × O2.Bits 6 :=
  if g = 0 then (0, 1) else (atom4Sample + Pi.single g 1, atom4Sample)

private def atom4Phase (g : Fin 6) : ZMod 4 :=
  if g = 0 then 2 else 3

private def atom4Read (g : Fin 6) : (O2.Bits 6 × O2.Bits 6) →ₗ[ZMod 2] ZMod 2 :=
  if g = 0 then (LinearMap.proj 1).comp (LinearMap.snd _ _ _)
  else (LinearMap.proj g).comp (LinearMap.fst _ _ _)

private theorem atom4Read_label (g h : Fin 6) :
    atom4Read g (atom4Labels h) = if h = g then 1 else 0 := by
  decide +revert

private theorem atom4Independent : LinearIndependent (ZMod 2) atom4Labels := by
  rw [Fintype.linearIndependent_iff]
  intro coeff vanish g
  have hg := congrArg (atom4Read g) vanish
  simpa only [map_sum, map_smul, map_zero, atom4Read_label, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hg

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem atom4Fixed : ∀ (g : Fin 6) (x : O2.Bits 6),
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (atom4Labels g) (atom4Phase g)
      (O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 4) x =
        O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 4 x := by
  decide +kernel

theorem O2M4.qpg_atom4_certificate  :
    ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 4 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 4) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 4 := by
  refine ⟨atom4Labels, atom4Phase, atom4Sample, atom4Independent, ?_, ?_⟩
  · decide
  · intro g
    funext x
    exact atom4Fixed g x
