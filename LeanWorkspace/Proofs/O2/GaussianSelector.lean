import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

theorem O2.gaussian_integer_selector_linearity (f : ℝ →ₗ[ℚ] ℚ) (c : ℂ) (z : GaussianInt) :
    let lift : ℂ → ℂ := fun w => ⟨(f w.re : ℝ), (f w.im : ℝ)⟩
lift (c * (z : ℂ)) = lift c * (z : ℂ) := by
  dsimp only
  have map_mul_int (value : ℝ) (coeff : ℤ) :
      (f (value * (coeff : ℝ)) : ℝ) = (f value : ℝ) * (coeff : ℝ) := by
    simpa only [zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_comm] using
      congrArg (fun result : ℚ => (result : ℝ)) (map_zsmul f coeff value)
  rw [GaussianInt.toComplex_def₂]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, map_sub, map_add,
      Rat.cast_sub, Rat.cast_add, map_mul_int]
