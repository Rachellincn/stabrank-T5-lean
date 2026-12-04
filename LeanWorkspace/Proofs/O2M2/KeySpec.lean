import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

open O2M2

private theorem point_four_surjective :
    ∀ row : Bits 4, ∃ index : Fin 16, point index.val = row := by
  decide +kernel

private theorem radixKey_eq_ofDigits (u : Ket F 4) :
    radixKey u = Nat.ofDigits 65537 (List.ofFn fun index : Fin 16 => (u (point index.val)).val) := by
  simp only [radixKey, Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn,
    List.length_ofFn, List.get_ofFn, Fin.val_cast, List.sum_ofFn]

private theorem radixKey_injective : Function.Injective radixKey := by
  intro u v hkey
  have digit_lt (w : Ket F 4) (digit : ℕ)
      (hmem : digit ∈ List.ofFn fun index : Fin 16 => (w (point index.val)).val) :
      digit < 65537 := by
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    exact ZMod.val_lt _
  rw [radixKey_eq_ofDigits, radixKey_eq_ofDigits] at hkey
  have hdigits := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 65537)
    (by simp) (digit_lt u) (digit_lt v) hkey
  have hcoords := List.ofFn_injective hdigits
  funext row
  obtain ⟨index, rfl⟩ := point_four_surjective row
  exact ZMod.val_injective 65537 (congrFun hcoords index)

private def leadingIndex (u : Ket F 4) : Option (Fin 16) :=
  (List.finRange 16).find? (fun index => u (point index.val) != 0)

private theorem leadingIndex_exists (u : Ket F 4) (hu : u ≠ 0) :
    ∃ index, leadingIndex u = some index ∧ u (point index.val) ≠ 0 := by
  cases hlead : leadingIndex u with
  | none =>
    exfalso
    apply hu
    funext row
    obtain ⟨index, rfl⟩ := point_four_surjective row
    delta leadingIndex at hlead
    have hzero := List.find?_eq_none.mp hlead index (List.mem_finRange index)
    simpa only [bne_iff_ne, not_not, Pi.zero_apply] using hzero
  | some index =>
    delta leadingIndex at hlead
    have hnonzero := List.find?_some hlead
    exact ⟨index, rfl, bne_iff_ne.mp hnonzero⟩

private theorem projectiveNormalize_at {u : Ket F 4} {index : Fin 16}
    (hlead : leadingIndex u = some index) :
    projectiveNormalize u = (u (point index.val))⁻¹ • u := by
  unfold projectiveNormalize
  delta leadingIndex at hlead
  rw [hlead]

theorem O2M2.projective_keys_reflect_rays (u v : O2.Ket F 4) (hu : u ≠ 0) (hv : v ≠ 0) :
    radixKey u ≠ 0 ∧ (radixKey (projectiveNormalize u) = radixKey (projectiveNormalize v) ↔ O2.MinorsZero u v) := by
  let prime : Fact (Nat.Prime 65537) := ⟨O2.fermat_prime_gaussian_reduction.1⟩
  constructor
  · intro hkey
    apply hu
    apply radixKey_injective
    simpa [radixKey] using hkey
  obtain ⟨left, hleft, hulead⟩ := leadingIndex_exists u hu
  obtain ⟨right, hright, hvlead⟩ := leadingIndex_exists v hv
  constructor
  · intro hkey
    have hnorm := radixKey_injective hkey
    apply (O2.zero_minors_iff_scalar_multiple u v hv).2
    refine ⟨u (point left.val) * (v (point right.val))⁻¹, ?_⟩
    calc
      u = u (point left.val) • projectiveNormalize u := by
        rw [projectiveNormalize_at hleft, smul_inv_smul₀ hulead]
      _ = (u (point left.val) * (v (point right.val))⁻¹) • v := by
        rw [hnorm, projectiveNormalize_at hright, mul_smul]
  · intro hminors
    obtain ⟨scalar, hscalar⟩ := (O2.zero_minors_iff_scalar_multiple u v hv).1 hminors
    have hscalar_ne : scalar ≠ 0 := by
      rintro rfl
      exact hu (hscalar.trans (zero_smul F v))
    have hlead : leadingIndex u = leadingIndex v := by
      unfold leadingIndex
      apply List.find?_congr rfl
      intro index _
      apply Bool.eq_iff_iff.mpr
      simp [bne_iff_ne, hscalar, Pi.smul_apply, smul_eq_mul, hscalar_ne]
    rw [hleft, hright] at hlead
    have hindex := Option.some.inj hlead
    subst right
    apply congrArg radixKey
    rw [projectiveNormalize_at hleft, projectiveNormalize_at hright]
    exact (O2.normalize_projective_representatives u v (point left.val) hulead hvlead).1 hminors
