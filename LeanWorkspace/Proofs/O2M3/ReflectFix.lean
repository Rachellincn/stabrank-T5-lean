import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

private def phaseValue {R : Type*} [Semiring R] (imag : R) : Option (Fin 4) → R
  | none => 0
  | some exponent => imag ^ exponent.val

private theorem map_phaseValue {R S : Type*} [Semiring R] [Semiring S]
    (ρ : R →+* S) (imag : R) (code : Option (Fin 4)) :
    ρ (phaseValue imag code) = phaseValue (ρ imag) code := by
  cases code <;> simp [phaseValue]

private theorem finite_phaseValue_injective :
    Function.Injective (phaseValue (256 : O2M3.F)) := by
  change ∀ left right : Option (Fin 4), phaseValue (256 : O2M3.F) left =
    phaseValue 256 right → left = right
  decide

private theorem reflect_phase_eq (ρ : GaussianInt →+* O2M3.F) (hρ : ρ ⟨0, 1⟩ = 256)
    {left right : GaussianInt}
    (hleft : ∃ code, left = phaseValue (⟨0, 1⟩ : GaussianInt) code)
    (hright : ∃ code, right = phaseValue (⟨0, 1⟩ : GaussianInt) code)
    (heq : ρ left = ρ right) : left = right := by
  obtain ⟨leftCode, rfl⟩ := hleft
  obtain ⟨rightCode, rfl⟩ := hright
  simp only [map_phaseValue, hρ] at heq
  exact congrArg _ (finite_phaseValue_injective heq)

theorem O2M3.finite_pauli_fix_reflects_to_complex {n : ℕ} (ρ : GaussianInt →+* F) (hρ : ρ ⟨0, 1⟩ = 256) (g : O2.Ket GaussianInt n) (hg : O2.IsQuadraticKet (⟨0, 1⟩ : GaussianInt) g) (label : SignedPauli n) (hfix : O2M2.pauliLinear 256 label.1 label.2 (fun x => ρ (g x)) = fun x => ρ (g x)) :
    O2M2.pauliLinear Complex.I label.1 label.2 (fun x => (g x : ℂ)) = fun x => (g x : ℂ) := by
  have himag_sq : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by decide
  have himag_four : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by decide
  have hcoord (point : Bits n) (exponent : ℕ) :
      ∃ code, (⟨0, 1⟩ : GaussianInt) ^ exponent * g point =
        phaseValue (⟨0, 1⟩ : GaussianInt) code := by
    obtain ⟨dim, pivot, base, dirs, phase, quad, _, _, _, _, rfl⟩ := hg
    simp only [quadraticKet]
    split_ifs
    · rw [← pow_add]
      let totalExponent := exponent + (quadraticPhase phase quad (fun j => point (pivot j))).val
      exact ⟨some ⟨totalExponent % 4, Nat.mod_lt _ (by decide)⟩,
        pow_eq_pow_mod totalExponent himag_four⟩
    · exact ⟨none, mul_zero _⟩
  funext point
  have hfinite := congrFun hfix point
  simp only [O2M2.pauliLinear, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul] at hfinite ⊢
  have hgaussian :
      (⟨0, 1⟩ : GaussianInt) ^ label.2.val * (-1 : GaussianInt) ^
        (dotProduct label.1.2 point).val * g (point + label.1.1) = g point := by
    apply reflect_phase_eq ρ hρ
    · rw [← himag_sq, ← pow_mul, ← pow_add]
      exact hcoord _ _
    · simpa only [pow_zero, one_mul] using hcoord point 0
    · simpa only [map_mul, map_pow, map_neg, map_one, hρ] using hfinite
  have himag_complex : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  simpa only [map_mul, map_pow, map_neg, map_one, himag_complex] using
    congrArg GaussianInt.toComplex hgaussian
