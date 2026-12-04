import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.MagicParities
import LeanWorkspace.Proofs.O2.NormalStab

open Matrix
open scoped BigOperators

open O2

private def firstBlock (bits : Bits 4) : Bits 2 := ![bits 0, bits 1]

private def secondBlock (bits : Bits 4) : Bits 2 := ![bits 2, bits 3]

private def blockParityProduct (left right : Fin 2) : Ket ℂ 4 :=
  fun bits => parityKet Complex.I left (firstBlock bits) *
    parityKet Complex.I right (secondBlock bits)

private def blockPivots : Fin 2 → Fin 4 := ![0, 2]

private def blockBase (left right : Fin 2) : Bits 4 :=
  ![0, (left.val : ZMod 2), 0, (right.val : ZMod 2)]

private def blockDirs : Fin 2 → Bits 4 := ![![1, 1, 0, 0], ![0, 0, 1, 1]]

private def blockPhase (left right : Fin 2) : Fin 2 → ZMod 4 :=
  ![if left = 0 then 1 else 0, if right = 0 then 1 else 0]

private theorem blockParityProduct_isStab (left right : Fin 2) :
    IsStab (blockParityProduct left right) := by
  apply quadratic_normal_form_is_stab
  refine ⟨2, blockPivots, blockBase left right, blockDirs, blockPhase left right, 0,
    by decide, ?_, ?_, by decide, ?_⟩
  · show ∀ ⦃first second : Fin 2⦄, first < second → blockPivots first < blockPivots second
    decide
  · revert left right
    decide
  funext bits
  have support :
      (bits = blockBase left right + ∑ j, bits (blockPivots j) • blockDirs j) ↔
        weight (firstBlock bits) % 2 = left.val ∧ weight (secondBlock bits) % 2 = right.val := by
    revert left right bits
    decide
  have phase :
      weight (firstBlock bits) % 2 = left.val → weight (secondBlock bits) % 2 = right.val →
      (quadraticPhase (blockPhase left right) 0 (fun j => bits (blockPivots j))).val =
        weight (firstBlock bits) / 2 + weight (secondBlock bits) / 2 := by
    clear support
    revert left right bits
    decide
  simp only [blockParityProduct, parityKet, quadraticKet, support]
  by_cases hleft : weight (firstBlock bits) % 2 = left.val
  · by_cases hright : weight (secondBlock bits) % 2 = right.val
    · simp [hleft, hright, phase hleft hright, pow_add]
    · simp [hleft, hright]
  · simp [hleft]

private theorem magic_blocks (bits : Bits 4) :
    magic 4 bits = magic 2 (firstBlock bits) * magic 2 (secondBlock bits) := by
  have hweight : weight bits = weight (firstBlock bits) + weight (secondBlock bits) := by
    simp [weight, Fin.sum_univ_four, Fin.sum_univ_two, firstBlock, secondBlock, add_assoc]
  simp only [magic, hweight, pow_add]
  ring

theorem O2.four_qubit_pauli_cover  :
    StabCover (magic 4) 4 := by
  let atoms : Fin 4 → Ket ℂ 4 := ![blockParityProduct 0 0, blockParityProduct 0 1,
    blockParityProduct 1 0, blockParityProduct 1 1]
  refine ⟨atoms, ?_, ?_⟩
  · intro index
    fin_cases index <;> apply blockParityProduct_isStab
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  let scale : ℂ := (invSqrtTwo : ℂ) ^ 4
  refine ⟨![scale, scale * omega, scale * omega, scale * omega ^ 2], ?_⟩
  funext bits
  have hexpansion := (magic_parity_expansion 2).2.2
  simp [magic_blocks, hexpansion, Fin.sum_univ_four, atoms, blockParityProduct, scale]
  ring
