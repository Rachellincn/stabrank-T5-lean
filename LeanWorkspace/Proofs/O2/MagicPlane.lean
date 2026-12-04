import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.MagicParities
import LeanWorkspace.Proofs.O2.RationalSelectors
import LeanWorkspace.Proofs.O2.GaussianSelector

open Matrix
open scoped BigOperators

open O2

private def liftSelector (selector : ℝ →ₗ[ℚ] ℚ) : ℂ →+ ℂ where
  toFun value := ⟨(selector value.re : ℝ), (selector value.im : ℝ)⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' left right := by apply Complex.ext <;> simp

private theorem liftSelector_mem_span {n k : ℕ} (g : Fin k → Ket GaussianInt n)
    (selector : ℝ →ₗ[ℚ] ℚ) {ket : Ket ℂ n}
    (hket : ket ∈ Submodule.span ℂ (Set.range (fun column bits => (g column bits : ℂ)))) :
    (fun bits => liftSelector selector (ket bits)) ∈
      Submodule.span ℂ (Set.range (fun column bits => (g column bits : ℂ))) := by
  obtain ⟨coeff, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hket
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    ⟨fun column => liftSelector selector (coeff column), ?_⟩
  funext bits
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
  exact Finset.sum_congr rfl fun column _ =>
    (gaussian_integer_selector_linearity selector (coeff column) (g column bits)).symm

private theorem liftSelector_mul_parity {n : ℕ} (selector : ℝ →ₗ[ℚ] ℚ)
    (scalar : ℂ) (parity : Fin 2) (bits : Bits n) :
    liftSelector selector (scalar * parityKet Complex.I parity bits) =
      liftSelector selector scalar * parityKet Complex.I parity bits := by
  have imag_cast : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  have parity_cast :
      GaussianInt.toComplex (parityKet (⟨0, 1⟩ : GaussianInt) parity bits) =
        parityKet Complex.I parity bits := by
    by_cases hparity : weight bits % 2 = parity.val
    · simp only [parityKet, hparity, ite_true, map_pow, imag_cast]
    · simp only [parityKet, hparity, ite_false, map_zero]
  rw [← parity_cast]
  exact gaussian_integer_selector_linearity _ _ _

theorem O2.magic_span_contains_parity_plane {n k : ℕ} (g : Fin k → Ket GaussianInt n) (hspan : magic n ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ)))) :
    parityKet Complex.I 0 ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ))) ∧
parityKet Complex.I 1 ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ))) := by
  let span := Submodule.span ℂ (Set.range (fun column bits => (g column bits : ℂ)))
  obtain ⟨hinv, _, hexpansion⟩ := magic_parity_expansion n
  have hscale : (invSqrtTwo : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hinv)
  have hnormalized : parityKet Complex.I 0 + omega • parityKet Complex.I 1 ∈ span := by
    have hscaled := span.smul_mem (((invSqrtTwo : ℂ) ^ n)⁻¹) hspan
    rwa [hexpansion, smul_smul, inv_mul_cancel₀ hscale, one_smul] at hscaled
  have hselected (selector : ℝ →ₗ[ℚ] ℚ) :
      liftSelector selector 1 • parityKet Complex.I 0 +
        liftSelector selector omega • parityKet Complex.I 1 ∈ span := by
    have heq :
        (fun bits => liftSelector selector
          ((parityKet Complex.I 0 + omega • parityKet Complex.I 1 : Ket ℂ n) bits)) =
        liftSelector selector 1 • parityKet Complex.I 0 +
          liftSelector selector omega • parityKet Complex.I 1 := by
      funext bits
      have heven := liftSelector_mul_parity selector 1 0 bits
      simp only [one_mul] at heven
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, heven,
        liftSelector_mul_parity]
    rw [← heq]
    exact liftSelector_mem_span g selector hnormalized
  have eval_one (selector : ℝ →ₗ[ℚ] ℚ) :
      liftSelector selector 1 = ((selector 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [liftSelector]
  have eval_omega (selector : ℝ →ₗ[ℚ] ℚ) :
      liftSelector selector omega = ((selector invSqrtTwo : ℝ) : ℂ) * (1 + Complex.I) := by
    apply Complex.ext <;> simp [liftSelector, omega, Complex.mul_re, Complex.mul_im]
  obtain ⟨even, odd, heven_one, heven_inv, hodd_one, hodd_inv⟩ := rational_coordinate_selectors
  refine ⟨?_, ?_⟩
  · simpa [eval_one, eval_omega, heven_one, heven_inv] using hselected even
  · have hodd : (1 + Complex.I) • parityKet Complex.I 1 ∈ span := by
      simpa [eval_one, eval_omega, hodd_one, hodd_inv] using hselected odd
    have hnonzero : (1 + Complex.I : ℂ) ≠ 0 := by
      intro heq
      have hre := congrArg Complex.re heq
      norm_num [Complex.add_re] at hre
    simpa [smul_smul, hnonzero] using span.smul_mem (1 + Complex.I)⁻¹ hodd
