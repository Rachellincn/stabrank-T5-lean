import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators
open O2M3 (F)

theorem O2M3.small_gaussian_det_reduces_nonzero {k : ℕ} (hk : k ≤ 5) (A : Matrix (Fin k) (Fin k) GaussianInt) (hunit : ∀ row col, ‖(A row col : ℂ)‖ ≤ 1) (ρ : GaussianInt →+* F) (hρ : ρ ⟨0, 1⟩ = 256) (hnz : A.det ≠ 0) :
    ρ A.det ≠ 0 := by
  have hfactorial : k.factorial ≤ 120 :=
    (Nat.factorial_le hk).trans (by norm_num [Nat.factorial])
  have hdet : ‖(A.det : ℂ)‖ ≤ 120 := by
    rw [GaussianInt.toComplex.map_det]
    calc
      ‖(GaussianInt.toComplex.mapMatrix A).det‖ ≤ (k.factorial : ℝ) := by
        simpa [NormedField.toAbsoluteValue] using
          (Matrix.det_le (A := GaussianInt.toComplex.mapMatrix A)
            (abv := NormedField.toAbsoluteValue ℂ) (x := (1 : ℝ)) hunit)
      _ ≤ 120 := by exact_mod_cast hfactorial
  have hnorm : A.det.norm ≤ 14400 := by
    have hsquare : (A.det.norm : ℝ) ≤ 14400 := calc
      (A.det.norm : ℝ) = ‖(A.det : ℂ)‖ ^ 2 := by
        rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
      _ ≤ (120 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdet 2
      _ = 14400 := by norm_num
    exact_mod_cast hsquare
  intro hzero
  let determinant := A.det
  have himage : (determinant.re : F) + 256 * determinant.im = 0 := by
    have hdecompose : determinant = (determinant.re : GaussianInt) +
        (⟨0, 1⟩ : GaussianInt) * (determinant.im : GaussianInt) := Zsqrtd.decompose
    change ρ determinant = 0 at hzero
    rwa [hdecompose, map_add, map_mul, map_intCast, map_intCast, hρ] at hzero
  have hroot : (256 : F) * 256 = -1 := by decide
  have hcast : (determinant.norm : F) = 0 := calc
    (determinant.norm : F) =
        (determinant.re : F) * determinant.re - (-1 : F) * determinant.im * determinant.im := by
      simp only [Zsqrtd.norm_def, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_one]
    _ = ((determinant.re : F) + 256 * determinant.im) *
        ((determinant.re : F) - 256 * determinant.im) := by
      rw [← hroot]
      ring
    _ = 0 := by rw [himage, zero_mul]
  have hdvd : (65537 : ℤ) ∣ A.det.norm :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 65537).mp hcast
  have hlower := Int.le_of_dvd (GaussianInt.norm_pos.mpr hnz) hdvd
  omega
