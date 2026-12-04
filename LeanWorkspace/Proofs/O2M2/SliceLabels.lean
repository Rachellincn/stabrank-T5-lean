import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

private def sliceReduction {n : ℕ} (tail : O2.Bits n) :
    (O2.Bits (n + 1) × O2.Bits (n + 1)) →ₗ[ZMod 2] (O2.Bits n × O2.Bits n) where
  toFun label := (fun j => label.1 j.succ, fun j => label.2 j.succ + label.2 0 * tail j)
  map_add' left right := by
    apply Prod.ext
    · rfl
    · funext j
      change (left.2 j.succ + right.2 j.succ) + (left.2 0 + right.2 0) * tail j =
        (left.2 j.succ + left.2 0 * tail j) + (right.2 j.succ + right.2 0 * tail j)
      ring
  map_smul' scalar label := by
    apply Prod.ext
    · rfl
    · funext j
      change scalar * label.2 j.succ + (scalar * label.2 0) * tail j =
        scalar * (label.2 j.succ + label.2 0 * tail j)
      ring

private theorem eq_smul_normal_of_sliceReduction_eq_zero {n : ℕ} (tail : O2.Bits n)
    (label : O2.Bits (n + 1) × O2.Bits (n + 1))
    (hparallel : dotProduct (Fin.cons 1 tail) label.1 = 0)
    (hzero : sliceReduction tail label = 0) :
    label = label.2 0 • (0, Fin.cons 1 tail) := by
  have hshift (j : Fin n) : label.1 j.succ = 0 :=
    congrFun (congrArg Prod.fst hzero) j
  have hhead : label.1 0 = 0 := by
    simpa [dotProduct, Fin.sum_univ_succ, hshift] using hparallel
  apply Prod.ext
  · funext j
    change label.1 j = label.2 0 * 0
    rw [mul_zero]
    exact Fin.cases hhead hshift j
  · funext j
    change label.2 j = label.2 0 * (Fin.cons 1 tail : O2.Bits (n + 1)) j
    refine Fin.cases ?_ (fun index => ?_) j
    · simp
    · have hmask : label.2 index.succ + label.2 0 * tail index = 0 :=
        congrFun (congrArg Prod.snd hzero) index
      simpa only [Fin.cons_succ, ZMod.neg_eq_self_mod_two] using
        (eq_neg_iff_add_eq_zero.mpr hmask)

theorem O2M2.affine_slice_label_dimension {n : ℕ} (tail : O2.Bits n) (L : Submodule (ZMod 2) (O2.Bits (n + 1) × O2.Bits (n + 1))) (hdim : Module.finrank (ZMod 2) L = n + 1) (hiso : ∀ p ∈ L, ∀ q ∈ L, pairing p q = 0) :
    ∃ M : Submodule (ZMod 2) (O2.Bits n × O2.Bits n),
  Module.finrank (ZMod 2) M = n ∧
  ∀ q ∈ M, ∃ p ∈ L, dotProduct (Fin.cons 1 tail) p.1 = 0 ∧
    q = (fun j => p.1 j.succ, fun j => p.2 j.succ + p.2 0 * tail j) := by
  classical
  let normal : O2.Bits (n + 1) × O2.Bits (n + 1) := (0, Fin.cons 1 tail)
  obtain ⟨cut, hparallel, hzero⟩ : ∃ cut : L →ₗ[ZMod 2] ZMod 2,
      (∀ label ∈ cut.ker, dotProduct (Fin.cons 1 tail) label.val.1 = 0) ∧
      (∀ label ∈ cut.ker, sliceReduction tail label.val = 0 → label = 0) := by
    by_cases hnormal : normal ∈ L
    · let cut : L →ₗ[ZMod 2] ZMod 2 :=
        (LinearMap.proj 0).comp ((LinearMap.snd _ _ _).comp L.subtype)
      have hparallel (label : L) : dotProduct (Fin.cons 1 tail) label.val.1 = 0 := by
        simpa [normal, pairing] using hiso normal hnormal label.val label.property
      refine ⟨cut, fun label _ => hparallel label, ?_⟩
      intro label hcut hreduce
      have hhead : label.val.2 0 = 0 := hcut
      apply Subtype.ext
      simpa [hhead] using eq_smul_normal_of_sliceReduction_eq_zero tail label (hparallel label)
        hreduce
    · let cut : L →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun label => dotProduct (Fin.cons 1 tail) label.val.1
          map_add' := fun left right => dotProduct_add _ left.val.1 right.val.1
          map_smul' := fun scalar label => dotProduct_smul scalar _ label.val.1 }
      refine ⟨cut, fun _ hcut => hcut, ?_⟩
      intro label hcut hreduce
      have heq : label.val = label.val.2 0 • normal :=
        eq_smul_normal_of_sliceReduction_eq_zero tail label hcut hreduce
      by_contra hlabel
      have hhead : label.val.2 0 ≠ 0 := by
        intro hhead
        exact hlabel (Subtype.ext (by simpa [hhead] using heq))
      apply hnormal
      have hmultiple : label.val.2 0 • normal ∈ L := heq ▸ label.property
      have hmem := L.smul_mem (label.val.2 0)⁻¹ hmultiple
      rwa [smul_smul, inv_mul_cancel₀ hhead, one_smul] at hmem
  have hcutRank : Module.finrank (ZMod 2) cut.range ≤ 1 := by
    simpa only [CommSemiring.finrank_self] using cut.range.finrank_le
  have hkerRank : n ≤ Module.finrank (ZMod 2) cut.ker := by
    have htotal := cut.finrank_range_add_finrank_ker
    omega
  let reduce := (sliceReduction tail).comp (L.subtype.comp cut.ker.subtype)
  have hinj : Function.Injective reduce := by
    intro first second heq
    let diff := first - second
    have hdiff : reduce diff = 0 := calc
      reduce diff = reduce first - reduce second := reduce.map_sub first second
      _ = 0 := sub_eq_zero.mpr heq
    exact sub_eq_zero.mp (Subtype.ext (hzero diff.val diff.property hdiff))
  have hrange : Module.finrank (ZMod 2) (O2.Bits n) ≤
      Module.finrank (ZMod 2) reduce.range := by
    rw [Module.finrank_fin_fun, LinearMap.finrank_range_of_inj hinj]
    exact hkerRank
  obtain ⟨embed, hembed⟩ := finrank_le_iff_exists_linearMap.mp hrange
  let includeLabels := reduce.range.subtype.comp embed
  have hinclude : Function.Injective includeLabels := by
    intro first second heq
    exact hembed (Subtype.ext heq)
  refine ⟨includeLabels.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinclude, Module.finrank_fin_fun]
  · intro q hq
    obtain ⟨point, rfl⟩ := LinearMap.mem_range.mp hq
    obtain ⟨label, hlabel⟩ := LinearMap.mem_range.mp (embed point).property
    exact ⟨label.val.val, label.val.property, hparallel label.val label.property, hlabel.symm⟩
