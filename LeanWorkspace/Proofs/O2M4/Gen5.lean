import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

-- The parity check uses every Z bit. Each other generator flips bits 0 and g
-- and has its Z mask on bit g.
private def atom5Labels (g : Fin 6) : O2.Bits 6 × O2.Bits 6 :=
  if g = 0 then (0, 1) else (Pi.single 0 1 + Pi.single g 1, Pi.single g 1)

private def atom5Phase (g : Fin 6) : ZMod 4 :=
  if g = 0 then 2 else 3

private theorem atom5Independent : LinearIndependent (ZMod 2) atom5Labels := by
  let project : (O2.Bits 6 × O2.Bits 6) →ₗ[ZMod 2] O2.Bits 6 :=
    LinearMap.pi fun j =>
      if j = 0 then (LinearMap.proj j).comp (LinearMap.snd _ _ _)
      else (LinearMap.proj j).comp (LinearMap.fst _ _ _)
  have hproject : project ∘ atom5Labels = fun g : Fin 6 => Pi.single g (1 : ZMod 2) := by
    funext g j
    decide +revert
  apply LinearIndependent.of_comp project
  rw [hproject]
  exact Pi.linearIndependent_single_one (Fin 6) (ZMod 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem atom5Fixed : ∀ (g : Fin 6) (x : O2.Bits 6),
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (atom5Labels g) (atom5Phase g)
      (O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 5) x =
        O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 5 x := by
  decide +kernel

theorem O2M4.qpg_atom5_certificate  :
    ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 5 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 5) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 5 := by
  refine ⟨atom5Labels, atom5Phase, Pi.single 0 1, atom5Independent, by decide, ?_⟩
  intro g
  funext x
  exact atom5Fixed g x
