import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.Atlas
import LeanWorkspace.Proofs.O2M2.KeySpec
import LeanWorkspace.Proofs.O2M2.SortedCertificate
import LeanWorkspace.Proofs.O2M2.Buckets0
import LeanWorkspace.Proofs.O2M2.Buckets1
import LeanWorkspace.Proofs.O2M2.Buckets2
import LeanWorkspace.Proofs.O2M2.Buckets3

open O2 Matrix
open scoped BigOperators

open O2M2

private theorem branch_certificate (kind : Fin 4) :
    let images := atlas4.map (branchQuotient (256 : F) kind)
    let entries := atlas4.zipWith
      (fun u q => (radixKey (projectiveNormalize q), radixKey (projectiveNormalize u))) images
    (images.all (fun q => radixKey q != 0) = true) ∧
      ∃ rows : List (ℕ × ℕ), (∀ entry ∈ entries, entry ∈ rows) ∧
        rows.Pairwise (fun a b => a.1 ≤ b.1) ∧ rows.Nodup ∧
        (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true := by
  fin_cases kind
  · exact z4_finite_branch_certificate
  · exact x2z2_finite_branch_certificate
  · exact positive_x4_finite_branch_certificate
  · exact negative_x4_finite_branch_certificate

theorem O2M2.finite_branch_has_no_zero_or_triple (kind : Fin 4) (u v w : O2.Ket F 4) (hu : O2.IsQuadraticKet 256 u) (hv : O2.IsQuadraticKet 256 v) (hw : O2.IsQuadraticKet 256 w) :
    let Q := branchQuotient (256 : F) kind
Q u ≠ 0 ∧ (O2.MinorsZero (Q u) (Q v) → O2.MinorsZero (Q u) (Q w) →
  O2.MinorsZero u v ∨ O2.MinorsZero u w ∨ O2.MinorsZero v w) := by
  intro Q
  obtain ⟨nonzero, rows, covered, ordered, unique, windows⟩ := branch_certificate kind
  have image_nonzero (ket : Ket F 4) (hket : ket ∈ atlas4) : Q ket ≠ 0 := by
    have hkey := List.all_eq_true.mp nonzero (Q ket) (List.mem_map_of_mem hket)
    change (radixKey (Q ket) != 0) = true at hkey
    intro hzero
    rw [hzero] at hkey
    simp [radixKey] at hkey
  have input_nonzero {ket : Ket F 4} (hket : Q ket ≠ 0) : ket ≠ 0 := by
    rintro rfl
    exact hket (map_zero Q)
  let key (ket : Ket F 4) := radixKey (projectiveNormalize ket)
  rw [List.zipWith_map_right, List.zipWith_self] at covered
  have row_mem (ket : Ket F 4) (hket : ket ∈ atlas4) : (key (Q ket), key ket) ∈ rows :=
    covered _ (List.mem_map_of_mem hket)
  have hu_atlas := atlas_contains_quadratic_representatives u hu
  have hv_atlas := atlas_contains_quadratic_representatives v hv
  have hw_atlas := atlas_contains_quadratic_representatives w hw
  have hu_image := image_nonzero u hu_atlas
  have hv_image := image_nonzero v hv_atlas
  have hw_image := image_nonzero w hw_atlas
  refine ⟨hu_image, ?_⟩
  intro huv_image huw_image
  have huv_key : key (Q u) = key (Q v) :=
    (projective_keys_reflect_rays (Q u) (Q v) hu_image hv_image).2.mpr huv_image
  have huw_key : key (Q u) = key (Q w) :=
    (projective_keys_reflect_rays (Q u) (Q w) hu_image hw_image).2.mpr huw_image
  have hv_row : (key (Q u), key v) ∈ rows := by
    rw [huv_key]
    exact row_mem v hv_atlas
  have hw_row : (key (Q u), key w) ∈ rows := by
    rw [huw_key]
    exact row_mem w hw_atlas
  have hu_ne := input_nonzero hu_image
  have hv_ne := input_nonzero hv_image
  have hw_ne := input_nonzero hw_image
  rcases sorted_certificate_limits_fibers rows ordered unique windows
      (key (Q u)) (key u) (key v) (key w) (row_mem u hu_atlas) hv_row hw_row with
    huv_input | huw_input | hvw_input
  · exact Or.inl ((projective_keys_reflect_rays u v hu_ne hv_ne).2.mp huv_input)
  · exact Or.inr (Or.inl ((projective_keys_reflect_rays u w hu_ne hw_ne).2.mp huw_input))
  · exact Or.inr (Or.inr ((projective_keys_reflect_rays v w hv_ne hw_ne).2.mp hvw_input))
