import LeanWorkspace.Proofs.O2M3.Defs
import LeanWorkspace.Proofs.O2M3.ComplexCut

open O2 Matrix
open scoped BigOperators

private theorem O2M3.map_negativeBranch_apply {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (imag : R) {n : ℕ} (cut : Cut n) (u : Ket R (n + 1)) (x : Bits n) :
    ρ (negativeBranch imag cut u x) = negativeBranch (ρ imag) cut (fun y => ρ (u y)) x := by
  simp only [negativeBranch, O2M2.pauliLinear, LinearMap.comp_apply, LinearMap.pi_apply,
    LinearMap.proj_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    smul_eq_mul, map_sub, map_mul, map_pow, map_neg, map_one]

theorem O2M3.finite_cut_is_quadratic_ray_or_zero {n : ℕ} (cut : Cut n) (hcut : HermitianPauli cut.label) (u : O2.Ket F (n + 1)) (hu : u ∈ quadraticRays (n + 1)) :
    negativeBranch 256 cut u = 0 ∨ ∃ v ∈ quadraticRays n, ∃ scale : F, negativeBranch 256 cut u = scale • v := by
  obtain ⟨_, ρ, hρ⟩ := fermat_prime_gaussian_reduction
  let imag : GaussianInt := ⟨0, 1⟩
  have himag : GaussianInt.toComplex imag = Complex.I := by
    simp [imag, GaussianInt.toComplex_def']
  change ρ imag = 256 at hρ
  change IsQuadraticKet (256 : F) u at hu
  obtain ⟨d, pivot, base, dirs, phase, quad, hd, hpivot, hbase, hdirs, hchart⟩ := hu
  let g := quadraticKet imag pivot base dirs phase quad
  have hg : IsQuadraticKet imag g := ⟨d, pivot, base, dirs, phase, quad, hd, hpivot, hbase, hdirs, rfl⟩
  have hreduce : (fun x => ρ (g x)) = u := by
    rw [hchart]
    funext x
    simp only [g, quadraticKet]
    split_ifs <;> simp only [map_pow, hρ, map_zero]
  have hstab : IsStab (fun x => GaussianInt.toComplex (g x)) := by
    apply quadratic_normal_form_is_stab
    rw [← himag]
    exact (ring_map_chart_and_parity_quotient GaussianInt.toComplex imag).1 g hg
  let branch := negativeBranch imag cut g
  have hcomplexBranch (x : Bits n) : GaussianInt.toComplex (branch x) =
      negativeBranch Complex.I cut (fun y => GaussianInt.toComplex (g y)) x := by
    rw [← himag]
    exact map_negativeBranch_apply GaussianInt.toComplex imag cut g x
  have hfiniteBranch (x : Bits n) : ρ (branch x) = negativeBranch 256 cut u x := by
    rw [← hρ, ← hreduce]
    exact map_negativeBranch_apply ρ imag cut g x
  rcases complex_cut_preserves_stabilizer_or_zero cut hcut _ hstab with hzero | hnonzero
  · left
    funext x
    rw [← hfiniteBranch]
    have hbranchZero : branch x = 0 := by
      apply GaussianInt.toComplex_injective
      rw [hcomplexBranch, hzero, map_zero, Pi.zero_apply]
    rw [hbranchZero, map_zero, Pi.zero_apply]
  · obtain ⟨scale, v, _, hv, hscaled⟩ := stab_has_quadratic_normal_form _ hnonzero
    obtain ⟨origin, horigin⟩ : ∃ origin, v origin = 1 := by
      obtain ⟨_, pivot, base, dirs, phase, quad, _, _, hbase, _, rfl⟩ := hv
      exact ⟨base, by simp [quadraticKet, hbase, quadraticPhase]⟩
    have hscale : GaussianInt.toComplex (branch origin) = scale := by
      rw [hcomplexBranch]
      have hvalue := congrFun hscaled origin
      change _ = scale * GaussianInt.toComplex (v origin) at hvalue
      simpa only [horigin, map_one, mul_one] using hvalue
    have hbranchScaled (x : Bits n) : branch x = branch origin * v x := by
      apply GaussianInt.toComplex_injective
      rw [map_mul, hscale, hcomplexBranch]
      exact congrFun hscaled x
    have hfiniteV : (fun x => ρ (v x)) ∈ quadraticRays n := by
      change IsQuadraticKet (256 : F) (fun x => ρ (v x))
      rw [← hρ]
      exact (ring_map_chart_and_parity_quotient ρ imag).1 v hv
    right
    refine ⟨(fun x => ρ (v x)), hfiniteV, ρ (branch origin), ?_⟩
    funext x
    change negativeBranch 256 cut u x = ρ (branch origin) * ρ (v x)
    rw [← hfiniteBranch, hbranchScaled, map_mul]
