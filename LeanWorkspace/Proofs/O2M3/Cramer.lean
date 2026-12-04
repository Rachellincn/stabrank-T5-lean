import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators
open O2M3 (F)

theorem O2M3.reduce_span_via_pivot_minor {n k : ℕ} (g : Fin k → O2.Ket GaussianInt n) (column : O2.Ket GaussianInt n) (rows : Fin k → O2.Bits n) (ρ : GaussianInt →+* F) (hnz : ρ (Matrix.of fun (j : Fin k) (l : Fin k) => g l (rows j)).det ≠ 0) (hspan : (fun x => (column x : ℂ)) ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ)))) :
    (fun x => ρ (column x)) ∈ Submodule.span F (Set.range (fun j x => ρ (g j x))) := by
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  let pivot : Matrix (Fin k) (Fin k) GaussianInt := Matrix.of fun row index => g index (rows row)
  let values : Fin k → GaussianInt := column ∘ rows
  let numerators : Fin k → GaussianInt := pivot.adjugate *ᵥ values
  have hcolumn (point : Bits n) :
      (column point : ℂ) = ∑ index, coeff index * (g index point : ℂ) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcoeff.symm point
  have hvalues : GaussianInt.toComplex ∘ values = pivot.map GaussianInt.toComplex *ᵥ coeff := by
    funext row
    change (column (rows row) : ℂ) = ∑ index, (g index (rows row) : ℂ) * coeff index
    simpa only [mul_comm] using hcolumn (rows row)
  have hnumerators : GaussianInt.toComplex ∘ numerators = GaussianInt.toComplex pivot.det • coeff := by
    calc
      GaussianInt.toComplex ∘ numerators =
          pivot.adjugate.map GaussianInt.toComplex *ᵥ (GaussianInt.toComplex ∘ values) := by
        funext index
        exact RingHom.map_mulVec GaussianInt.toComplex pivot.adjugate values index
      _ = GaussianInt.toComplex pivot.det • coeff := by
        rw [hvalues, Matrix.mulVec_mulVec, ← Matrix.map_mul (f := GaussianInt.toComplex),
          Matrix.adjugate_mul,
          Matrix.map_smul' GaussianInt.toComplex _ _ (map_mul GaussianInt.toComplex),
          Matrix.map_one _ (map_zero GaussianInt.toComplex) (map_one GaussianInt.toComplex),
          Matrix.smul_mulVec, Matrix.one_mulVec]
  have hclear (point : Bits n) :
      pivot.det * column point = ∑ index, numerators index * g index point := by
    apply GaussianInt.toComplex_injective
    simp only [map_mul, map_sum]
    change (pivot.det : ℂ) * (column point : ℂ) =
      ∑ index, (GaussianInt.toComplex ∘ numerators) index * (g index point : ℂ)
    rw [hnumerators, hcolumn point, Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine (Submodule.mem_span_range_iff_exists_fun F).mpr
    ⟨fun index => (ρ pivot.det)⁻¹ * ρ (numerators index), ?_⟩
  funext point
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hreduce := congrArg ρ (hclear point)
  simp only [map_mul, map_sum] at hreduce
  rw [← hreduce, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
