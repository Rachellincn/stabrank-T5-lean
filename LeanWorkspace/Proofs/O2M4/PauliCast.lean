import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

theorem O2M4.gaussian_pauli_fix_to_complex {n : ℕ} (p : O2.Bits n × O2.Bits n) (a : ZMod 4) (s : O2.Ket GaussianInt n) (h : O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) p a s = s) :
    O2.pauli p.1 p.2 a (fun x => (s x : ℂ)) = (fun x => (s x : ℂ)) := by
  have himag : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  funext x
  have hx := congrFun h x
  simp only [O2M2.pauliLinear, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul] at hx
  simpa only [O2.pauli, map_mul, map_pow, map_neg, map_one, himag] using
    congrArg GaussianInt.toComplex hx
