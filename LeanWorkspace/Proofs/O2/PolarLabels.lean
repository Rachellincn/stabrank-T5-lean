import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

theorem O2.binary_label_space_of_polarization {n d : ℕ} (pivot : Fin d → Fin n) (dirs : Fin d → Bits n) (hpivot : StrictMono pivot) (hidentity : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0) (B : Bits d →ₗ[ZMod 2] Bits d) :
    ∃ labels : Submodule (ZMod 2) (Bits n × Bits n),
  Module.finrank (ZMod 2) labels = n ∧
  ∀ pair ∈ labels, ∃ y : Bits d,
    pair.1 = (∑ j, y j • dirs j) ∧
    ∀ t : Bits d, dotProduct pair.2 (∑ j, t j • dirs j) = dotProduct (B y) t := by
  classical
  let coord : Bits n →ₗ[ZMod 2] Bits d := LinearMap.funLeft (ZMod 2) (ZMod 2) pivot
  let expand : Bits d →ₗ[ZMod 2] Bits n := Fintype.linearCombination (ZMod 2) dirs
  let lift : Bits d →ₗ[ZMod 2] Bits n :=
    Fintype.linearCombination (ZMod 2) (fun index => Pi.single (pivot index) 1)
  let pairing : Bits n →ₗ[ZMod 2] Bits d :=
    LinearMap.pi fun index => (dotProductBilin (ZMod 2) (ZMod 2)).flip (dirs index)
  have coord_expand (coeffs : Bits d) : coord (expand coeffs) = coeffs := by
    funext index
    change (∑ j, coeffs j • dirs j) (pivot index) = coeffs index
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hidentity, mul_ite]
  have coord_lift (coeffs : Bits d) : coord (lift coeffs) = coeffs := by
    funext index
    change (∑ j, coeffs j • (Pi.single (pivot j) (1 : ZMod 2))) (pivot index) = coeffs index
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, hpivot.injective.eq_iff,
      smul_eq_mul, mul_ite]
  have pairing_lift (coeffs : Bits d) : pairing (lift coeffs) = coeffs := by
    funext index
    change dotProduct (∑ j, coeffs j • Pi.single (pivot j) (1 : ZMod 2)) (dirs index) = _
    simp [sum_dotProduct, smul_eq_mul, hidentity, mul_ite]
  let mask : Bits n →ₗ[ZMod 2] Bits n := LinearMap.id + lift.comp (B.comp coord - pairing)
  let label : Bits n →ₗ[ZMod 2] (Bits n × Bits n) := (expand.comp coord).prod mask
  have label_injective : Function.Injective label := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro vector hzero
    have hshift : expand (coord vector) = 0 := congrArg Prod.fst hzero
    have hcoord : coord vector = 0 := by
      simpa only [coord_expand, map_zero] using congrArg coord hshift
    let correction := B (coord vector) - pairing vector
    have hmask : vector + lift correction = 0 := congrArg Prod.snd hzero
    have hcorrection : correction = 0 := by
      simpa only [map_add, coord_lift, hcoord, zero_add, map_zero] using congrArg coord hmask
    simpa only [hcorrection, map_zero, add_zero] using hmask
  refine ⟨LinearMap.range label, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj label_injective, Module.finrank_fin_fun]
  · intro pair hpair
    obtain ⟨vector, rfl⟩ := LinearMap.mem_range.mp hpair
    refine ⟨coord vector, rfl, ?_⟩
    intro t
    have hpairing : pairing (mask vector) = B (coord vector) := by
      change pairing (vector + lift (B (coord vector) - pairing vector)) = _
      rw [map_add, pairing_lift]
      abel
    have hreading (index : Fin d) :
        dotProduct (mask vector) (dirs index) = B (coord vector) index := congrFun hpairing index
    change dotProduct (mask vector) (∑ j, t j • dirs j) = _
    simp only [dotProduct_sum, dotProduct_smul, hreading, smul_eq_mul]
    exact Finset.sum_congr rfl fun index _ => mul_comm _ _
