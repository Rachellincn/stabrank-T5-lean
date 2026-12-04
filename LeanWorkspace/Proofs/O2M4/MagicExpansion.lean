import LeanWorkspace.Proofs.O2M4.Defs
import LeanWorkspace.Proofs.O2M4.MapAmplitudes
import LeanWorkspace.Proofs.O2M4.EvenCoords
import LeanWorkspace.Proofs.O2M4.OddCoords

open Matrix
open scoped BigOperators

theorem O2M4.qpg_magic6_expansion  :
    ∃ c : Fin 6 → ℂ, (∑ j, c j • qpgAtoms Complex.I j) = O2.magic 6 := by
  let normalization : ℂ := (O2.invSqrtTwo : ℂ) ^ 6
  let evenScale : ℂ := normalization / 2
  let oddScale : ℂ := normalization * O2.omega / (2 * Complex.I)
  have even_cancel : evenScale * 2 = normalization :=
    div_mul_cancel₀ _ (by norm_num)
  have odd_cancel : oddScale * (2 * Complex.I) = normalization * O2.omega :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  refine ⟨![evenScale * 4, evenScale * (Complex.I - 1), evenScale * (-1 - Complex.I),
    oddScale * 4, oddScale * (Complex.I - 1), oddScale * (-1 - Complex.I)], ?_⟩
  rw [(O2.magic_parity_expansion 6).2.2]
  funext x
  have atom_cast (j : Fin 6) :
      GaussianInt.toComplex (qpgAtoms (⟨0, 1⟩ : GaussianInt) j x) = qpgAtoms Complex.I j x := by
    calc
      _ = qpgAtoms (GaussianInt.toComplex ⟨0, 1⟩) j x := by
        simp only [qpgAtoms]
        generalize j.val % 3 = index
        rcases index with _ | (_ | index) <;> split_ifs <;>
          simp only [map_mul, map_pow, map_neg, map_one, map_zero]
      _ = _ := qpg_gaussian_amplitudes_cast.1 j x
  have parity_cast (b : Fin 2) :
      GaussianInt.toComplex (O2.parityKet (⟨0, 1⟩ : GaussianInt) b x) =
        O2.parityKet Complex.I b x := by
    calc
      _ = O2.parityKet (GaussianInt.toComplex ⟨0, 1⟩) b x := by
        simp only [O2.parityKet]
        split_ifs <;> simp only [map_pow, map_zero]
      _ = _ := qpg_gaussian_amplitudes_cast.2 b x
  have imag_cast : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  have even_coords :
      2 * O2.parityKet Complex.I 0 x =
        4 * qpgAtoms Complex.I 0 x + (Complex.I - 1) * qpgAtoms Complex.I 1 x +
          (-1 - Complex.I) * qpgAtoms Complex.I 2 x := by
    simpa only [map_mul, map_add, map_sub, map_neg, map_one, map_ofNat,
      imag_cast, atom_cast, parity_cast] using
      congrArg GaussianInt.toComplex (qpg_even_coordinates x)
  have odd_coords :
      2 * Complex.I * O2.parityKet Complex.I 1 x =
        4 * qpgAtoms Complex.I 3 x + (Complex.I - 1) * qpgAtoms Complex.I 4 x +
          (-1 - Complex.I) * qpgAtoms Complex.I 5 x := by
    simpa only [map_mul, map_add, map_sub, map_neg, map_one, map_ofNat,
      imag_cast, atom_cast, parity_cast] using
      congrArg GaussianInt.toComplex (qpg_odd_coordinates x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  calc
    _ = evenScale * (4 * qpgAtoms Complex.I 0 x + (Complex.I - 1) * qpgAtoms Complex.I 1 x +
          (-1 - Complex.I) * qpgAtoms Complex.I 2 x) +
        oddScale * (4 * qpgAtoms Complex.I 3 x + (Complex.I - 1) * qpgAtoms Complex.I 4 x +
          (-1 - Complex.I) * qpgAtoms Complex.I 5 x) := by
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Fin.isValue, Matrix.cons_val,
        Matrix.cons_val_one]
      ring
    _ = normalization * (O2.parityKet Complex.I 0 x + O2.omega * O2.parityKet Complex.I 1 x) := by
      rw [← even_coords, ← odd_coords, ← mul_assoc evenScale, ← mul_assoc oddScale,
        even_cancel, odd_cancel, mul_add, mul_assoc]
