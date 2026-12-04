import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

open O2M4

/-- The all-qubit Z mask and the five X shifts on pairs containing qubit 0. -/
private def atom1Labels (g : Fin 6) : O2.Bits 6 × O2.Bits 6 :=
  if g = 0 then (0, 1) else (Pi.single 0 1 + Pi.single g 1, 0)

private theorem atom1Labels_independent : LinearIndependent (ZMod 2) atom1Labels := by
  let project : (O2.Bits 6 × O2.Bits 6) →ₗ[ZMod 2] O2.Bits 6 :=
    LinearMap.pi fun j =>
      if j = 0 then (LinearMap.proj (0 : Fin 6)).comp (LinearMap.snd _ _ _)
      else (LinearMap.proj j).comp (LinearMap.fst _ _ _)
  have hproject : project ∘ atom1Labels = fun g : Fin 6 => Pi.single g (1 : ZMod 2) := by
    funext g j
    by_cases hg : g = 0 <;> by_cases hj : j = 0 <;>
      simp [project, atom1Labels, hg, hj, Pi.single_apply, Ne.symm]
  apply LinearIndependent.of_comp project
  rw [hproject]
  exact Pi.linearIndependent_single_one (Fin 6) (ZMod 2)

private theorem atom1_apply (x : O2.Bits 6) :
    qpgAtoms (⟨0, 1⟩ : GaussianInt) 1 x = if ∑ j, x j = 0 then 1 else 0 := by
  have hweight : (O2.weight x : ZMod 2) = ∑ j, x j := by
    simp only [O2.weight, Nat.cast_sum, ZMod.natCast_zmod_val]
  have hparity : O2.weight x % 2 = 0 ↔ (∑ j, x j) = 0 := by
    rw [← ZMod.val_natCast, ZMod.val_eq_zero, hweight]
  change (if O2.weight x % 2 = 0 then 1 else 0) = _
  simp only [hparity]

theorem O2M4.qpg_atom1_certificate  :
    ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 1 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 1) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 1 := by
  refine ⟨atom1Labels, fun _ => 0, 0, atom1Labels_independent, ?_, ?_⟩
  · simp [atom1_apply]
  · intro g
    funext x
    simp only [O2M2.pauliLinear, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      ZMod.val_zero, pow_zero, one_mul, smul_eq_mul, atom1_apply]
    by_cases hg : g = 0
    · simp only [atom1Labels, hg, ite_true, add_zero, dotProduct, Pi.one_apply, one_mul]
      by_cases hx : (∑ j, x j) = 0 <;> simp [hx]
    · have hshift : (∑ j, (x + (Pi.single 0 1 + Pi.single g 1) : O2.Bits 6) j) =
          ∑ j, x j := by
        simp [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply,
          show (1 : ZMod 2) + 1 = 0 by decide]
      simp only [atom1Labels, hg, ite_false, zero_dotProduct, ZMod.val_zero, pow_zero, one_mul,
        hshift]
