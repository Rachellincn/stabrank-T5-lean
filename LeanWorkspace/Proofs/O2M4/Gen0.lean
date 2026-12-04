import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

private def atom0Labels (g : Fin 6) : O2.Bits 6 × O2.Bits 6 :=
  if g = 0 then (fun _ => 1, Pi.single 0 1)
  else (0, Pi.single 0 1 + Pi.single g 1)

private def atom0Phase (g : Fin 6) : ZMod 4 :=
  if g = 0 then 1 else 0

private def atom0Read (g : Fin 6) : (O2.Bits 6 × O2.Bits 6) →ₗ[ZMod 2] ZMod 2 :=
  if g = 0 then (LinearMap.proj 0).comp (LinearMap.fst _ _ _)
  else (LinearMap.proj g).comp (LinearMap.snd _ _ _)

private theorem atom0Read_label (g h : Fin 6) :
    atom0Read g (atom0Labels h) = if h = g then 1 else 0 := by
  decide +revert

private theorem atom0Independent : LinearIndependent (ZMod 2) atom0Labels := by
  rw [Fintype.linearIndependent_iff]
  intro coeff vanish g
  have hg := congrArg (atom0Read g) vanish
  simpa only [map_sum, map_smul, map_zero, atom0Read_label, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hg

private theorem atom0Fixed : ∀ (g : Fin 6) (x : O2.Bits 6),
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (atom0Labels g) (atom0Phase g)
      (O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 0) x =
        O2M4.qpgAtoms (⟨0, 1⟩ : GaussianInt) 0 x := by
  decide +kernel

theorem O2M4.qpg_atom0_certificate  :
    ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 0 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 0) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 0 := by
  refine ⟨atom0Labels, atom0Phase, 0, atom0Independent, ?_, ?_⟩
  · decide
  · intro g
    funext x
    exact atom0Fixed g x
