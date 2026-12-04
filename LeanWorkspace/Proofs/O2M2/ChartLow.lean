import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

private def bitZ (bit : Bool) : ZMod 2 := if bit then 1 else 0

private theorem bitZ_injective : Function.Injective bitZ := by decide

private theorem bitZ_decide (value : ZMod 2) : bitZ (decide (value = 1)) = value := by
  revert value
  decide

private theorem bitZ_and (left right : Bool) : bitZ (left && right) = bitZ left * bitZ right := by
  revert left right
  decide

private theorem bitZ_xor (left right : Bool) :
    bitZ (Bool.xor left right) = bitZ left + bitZ right := by
  revert left right
  decide

private theorem bitZ_not (bit : Bool) : bitZ (!bit) = 1 - bitZ bit := by
  revert bit
  decide

private theorem bitZ_val (bit : Bool) : (bitZ bit).val = bit.toNat := by
  revert bit
  decide

private theorem point_bitZ {n : ℕ} (word : ℕ) (coord : Fin n) :
    O2M2.point word coord = bitZ (word.testBit coord.val) := rfl

private theorem point_xor {n : ℕ} (left right : ℕ) :
    O2M2.point (n := n) (left ^^^ right) = O2M2.point left + O2M2.point right := by
  funext coord
  simp only [Pi.add_apply, point_bitZ, Nat.testBit_xor, bitZ_xor]

private def selected (delta coord row : ℕ) : ℕ := if delta.testBit coord then row else 0

private theorem point_selected {d n : ℕ} (delta row : ℕ) (coord : Fin d) :
    O2M2.point (n := n) (selected delta coord.val row) =
      O2M2.point delta coord • O2M2.point row := by
  funext pos
  cases hbit : delta.testBit coord.val <;>
    simp [selected, point_bitZ, hbit, bitZ, Pi.smul_apply]

private def countFive (word : ℕ) : ℕ :=
  (word.testBit 0).toNat + (word.testBit 1).toNat + (word.testBit 2).toNat +
    (word.testBit 3).toNat + (word.testBit 4).toNat

private def parityFive (word : ℕ) : Bool :=
  Bool.xor (word.testBit 0) (Bool.xor (word.testBit 1) (Bool.xor (word.testBit 2)
    (Bool.xor (word.testBit 3) (word.testBit 4))))

private theorem countFive_eq (word : ℕ) : countFive word = weight (O2M2.point (n := 5) word) := by
  simp only [countFive, weight, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    point_bitZ, bitZ_val, Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  ac_rfl

private theorem dot_bits (mask row : ℕ) : bitZ (parityFive (mask &&& row)) =
    dotProduct (O2M2.point (n := 5) mask) (O2M2.point row) := by
  simp only [parityFive, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    point_bitZ, Nat.testBit_and, bitZ_xor, bitZ_and]
  rfl

private def checkWeights (shift mask : ℕ) : Bool :=
  let shiftWeight := countFive shift
  let pureZ := countFive ((31 ^^^ shift) &&& mask)
  (shiftWeight == 0 && pureZ == 4) || (shiftWeight == 2 && pureZ == 2) ||
    (shiftWeight == 4 && pureZ == 0)

private theorem checkWeights_sound {shift mask : ℕ} (valid : checkWeights shift mask = true) :
    O2M2.branchWeights (O2M2.point shift, O2M2.point mask) := by
  have ones (pos : Fin 5) : (31 : ℕ).testBit pos.val = true := by
    revert pos
    decide
  have pureZ : O2M2.point (n := 5) ((31 ^^^ shift) &&& mask) =
      fun pos => (1 - O2M2.point shift pos) * O2M2.point mask pos := by
    funext pos
    simp only [point_bitZ, Nat.testBit_and, Nat.testBit_xor, ones, Bool.true_xor,
      bitZ_and, bitZ_not]
  simpa only [checkWeights, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    countFive_eq, pureZ, or_assoc, O2M2.branchWeights] using valid

private theorem point_surj (row : Bits 5) : ∃ word : Fin 32, O2M2.point word.val = row := by
  revert row
  decide +kernel

private def freeWords (pivots : ℕ) : List ℕ :=
  (List.range 5).foldl (fun words coord =>
    if pivots.testBit coord then words else words ++ words.map (· ||| 2 ^ coord)) [0]

private theorem freeWords_spec (pivots : Fin 32) :
    freeWords pivots.val = (List.range 32).filter (fun word => word &&& pivots.val == 0) := by
  revert pivots
  decide +kernel

private def rowWords (pivots anchor : ℕ) : List ℕ :=
  (freeWords pivots).map (· ^^^ 2 ^ anchor)

private theorem pivot_word_lt (anchor : Fin 5) : 2 ^ anchor.val < 32 := by
  revert anchor
  decide

private theorem row_mem {pivots : ℕ} {word : Fin 32} {anchor : Fin 5}
    (hpivots : pivots < 32)
    (hrow : ∀ pos : Fin 5, pivots.testBit pos.val = true →
      O2M2.point word.val pos = if pos = anchor then 1 else 0) :
    word.val ∈ rowWords pivots anchor.val := by
  let free := word.val ^^^ 2 ^ anchor.val
  have hfree : free < 32 := Nat.xor_lt_two_pow (n := 5) word.isLt (pivot_word_lt anchor)
  have clear : free &&& pivots = 0 := by
    apply Nat.eq_of_testBit_eq
    intro coord
    simp only [free, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hbit : pivots.testBit coord = true
    · have hcoord : coord < 5 := by
        by_contra h
        have hpow : pivots < 2 ^ coord :=
          lt_of_lt_of_le hpivots (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt h))
        simp [Nat.testBit_lt_two_pow hpow] at hbit
      let pos : Fin 5 := ⟨coord, hcoord⟩
      have expected : word.val.testBit coord = decide (anchor.val = coord) := by
        apply bitZ_injective
        have h := hrow pos hbit
        by_cases heq : pos = anchor
        · have hval : anchor.val = coord := (congrArg Fin.val heq).symm
          simpa [point_bitZ, heq, hval, pos, bitZ] using h
        · have hval : anchor.val ≠ coord := fun eq => heq (Fin.ext eq.symm)
          simpa [point_bitZ, heq, hval, pos, bitZ] using h
      simp [hbit, expected]
    · simp [Bool.eq_false_iff.mpr hbit]
  refine List.mem_map.mpr ⟨free, ?_, ?_⟩
  · rw [freeWords_spec ⟨pivots, hpivots⟩]
    simp [List.mem_filter, List.mem_range, hfree, clear]
  · simp [free]

private def basisBit {d : ℕ} (index : Fin d) : Bits d := Pi.single index 1

private theorem apply_basis {d : ℕ} (B : Bits d →ₗ[ZMod 2] Bits d) (delta : Bits d) (pos : Fin d) :
    B delta pos = ∑ index, delta index * B (basisBit index) pos := by
  have expand : (∑ index, delta index • basisBit index) = delta := by
    funext coord
    simp [Finset.sum_apply, Pi.smul_apply, basisBit, Pi.single_apply, mul_ite]
  calc
    B delta pos = B (∑ index, delta index • basisBit index) pos := by rw [expand]
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private def checkBlock {α : Type} (check : α → ℕ → Bool) : List α → ℕ → Bool
  | [], _ => true
  | input :: rest, data => check input (data &&& 255) && checkBlock check rest (data >>> 8)

private theorem exists_checked {α : Type} {check : α → ℕ → Bool} {inputs : List α} {input : α}
    {data : ℕ} (mem : input ∈ inputs) (valid : checkBlock check inputs data = true) :
    ∃ code, check input code = true := by
  induction inputs generalizing data with
  | nil => simp at mem
  | cons head rest ih =>
    rw [checkBlock, Bool.and_eq_true] at valid
    rcases List.mem_cons.mp mem with rfl | hrest
    · exact ⟨_, valid.1⟩
    · exact ih hrest valid.2

private def checkOne (diagonal : Bool) (row code : ℕ) : Bool :=
  let delta := code >>> 5
  let mask := code &&& 31
  checkWeights (selected delta 0 row) mask &&
    (parityFive (mask &&& row) == (diagonal && delta.testBit 0))

private def inputsTwo (left right : ℕ) : List (ℕ × ℕ × Bool × Bool) :=
  let pivots := 2 ^ left ||| 2 ^ right
  (rowWords pivots left).flatMap fun first => (rowWords pivots right).flatMap fun second =>
    [(first, second, false, false), (first, second, true, false),
      (first, second, false, true), (first, second, true, true)]

private def checkTwo (high : Bool) (input : ℕ × ℕ × Bool × Bool) (code : ℕ) : Bool :=
  let (first, second, diagonal, cross) := input
  let delta := code >>> 5
  let mask := code &&& 31
  let active0 := delta.testBit 0
  let active1 := delta.testBit 1
  let shift := selected delta 0 first ^^^ selected delta 1 second
  checkWeights shift mask &&
    (parityFive (mask &&& first) == Bool.xor (diagonal && active0) (cross && active1)) &&
    (parityFive (mask &&& second) == Bool.xor (cross && active0) (high && active1))

private def tableOne : ℕ → Bool → ℕ
  | 0, false => 0x0f1d1b0f170f0f170f17170f1b0f0f1e
  | 0, true => 0x0f1d1b0f170f0f170f17170f1b0f0f1e
  | 1, false => 0x0f1e1b0f170f0f170f17170f1b0f0f1d
  | 1, true => 0x0f1e1b0f170f0f170f17170f1b0f0f1d
  | 2, false => 0x0f1e1d0f170f0f170f17170f1b0f0f1b
  | 2, true => 0x0f1e1d0f170f0f170f17170f1b0f0f1b
  | 3, false => 0x0f1e1d0f1b0f0f1b0f17170f170f0f17
  | 3, true => 0x0f1e1d0f1b0f0f1b0f17170f170f0f17
  | 4, false => 0x0f1e1d0f1b0f0f1b170f0f170f17170f
  | 4, true => 0x0f1e1d0f1b0f0f1b170f0f170f17170f
  | _, _ => 0

private def tableTwo : ℕ → ℕ → Bool → ℕ
  | 0, 1, false =>
    0x242521201d1d1d1d1d1d1d1d303121201d1d1d1d28292120242521201d1d1d1d1e1e1e1e0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f626361601e1e1e1e0f0f0f0f0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f0f0f0f0f6263616036372726171717171b1b1b1b17171717171717171b1b1b1b171717171d1d1d1d1e1e1e1e171717171b1b1b1b17171717171717171b1b1b1b17171717626361602e2f27260f0f0f0f0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f0f0f0f0f1d1d1d1d2e2f2b2a0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f1d1d1d1d1e1e1e1e62636160626361601e1e1e1e626361601e1e1e1e1e1e1e1e6e6f6d6c
  | 0, 1, true =>
    0x242521201d1d1d1d1d1d1d1d303121201d1d1d1d28292120242521201d1d1d1d1e1e1e1e0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f606163621e1e1e1e0f0f0f0f0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f0f0f0f0f6061636236372726171717171b1b1b1b17171717171717171b1b1b1b171717171d1d1d1d1e1e1e1e171717171b1b1b1b17171717171717171b1b1b1b17171717606163622e2f27260f0f0f0f0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f0f0f0f0f1d1d1d1d2e2f2b2a0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f1d1d1d1d1e1e1e1e60616362606163621e1e1e1e606163621e1e1e1e1e1e1e1e6c6d6f6e
  | 0, 2, false =>
    0x222321201b1b1b1b1b1b1b1b303121201b1b1b1b28292120222321201b1b1b1b1e1e1e1e0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f646561601e1e1e1e0f0f0f0f0f0f0f0f1d1d1d1d1d1d1d1d0f0f0f0f0f0f0f0f6465616036372726171717171b1b1b1b17171717171717171d1d1d1d171717171b1b1b1b1e1e1e1e171717171d1d1d1d17171717171717171d1d1d1d17171717646561602e2f27260f0f0f0f0f0f0f0f1d1d1d1d1b1b1b1b0f0f0f0f0f0f0f0f1b1b1b1b2e2f2d2c0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f1b1b1b1b1e1e1e1e64656160626361601e1e1e1e626361601e1e1e1e1e1e1e1e6e6f6b6a
  | 0, 2, true =>
    0x222321201b1b1b1b1b1b1b1b303121201b1b1b1b28292120222321201b1b1b1b1e1e1e1e0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f606165641e1e1e1e0f0f0f0f0f0f0f0f1d1d1d1d1d1d1d1d0f0f0f0f0f0f0f0f6061656436372726171717171b1b1b1b17171717171717171d1d1d1d171717171b1b1b1b1e1e1e1e171717171d1d1d1d17171717171717171d1d1d1d17171717606165642e2f27260f0f0f0f0f0f0f0f1d1d1d1d1b1b1b1b0f0f0f0f0f0f0f0f1b1b1b1b2e2f2d2c0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f1b1b1b1b1e1e1e1e60616564606163621e1e1e1e606163621e1e1e1e1e1e1e1e6a6b6f6e
  | 0, 3, false =>
    0x22232120171717171717171730312120171717172425212022232120171717171e1e1e1e0f0f0f0f0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f0f0f0f0f686961601e1e1e1e0f0f0f0f0f0f0f0f1d1d1d1d1d1d1d1d0f0f0f0f0f0f0f0f686961603637272617171717171717171b1b1b1b171717171d1d1d1d1b1b1b1b171717171e1e1e1e1b1b1b1b1d1d1d1d1b1b1b1b1b1b1b1b1d1d1d1d1b1b1b1b686961602e2f2b2a0f0f0f0f0f0f0f0f1d1d1d1d171717170f0f0f0f0f0f0f0f171717172e2f2d2c0f0f0f0f0f0f0f0f1b1b1b1b171717170f0f0f0f0f0f0f0f171717171e1e1e1e64656160626361601e1e1e1e626361601e1e1e1e1e1e1e1e6e6f6766
  | 0, 3, true =>
    0x22232120171717171717171730312120171717172425212022232120171717171e1e1e1e0f0f0f0f0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f0f0f0f0f606169681e1e1e1e0f0f0f0f0f0f0f0f1d1d1d1d1d1d1d1d0f0f0f0f0f0f0f0f606169683637272617171717171717171b1b1b1b171717171d1d1d1d1b1b1b1b171717171e1e1e1e1b1b1b1b1d1d1d1d1b1b1b1b1b1b1b1b1d1d1d1d1b1b1b1b606169682e2f2b2a0f0f0f0f0f0f0f0f1d1d1d1d171717170f0f0f0f0f0f0f0f171717172e2f2d2c0f0f0f0f0f0f0f0f1b1b1b1b171717170f0f0f0f0f0f0f0f171717171e1e1e1e60616564606163621e1e1e1e606163621e1e1e1e1e1e1e1e66676f6e
  | 0, 4, false =>
    0x222321200f0f0f0f0f0f0f0f282921200f0f0f0f24252120222321200f0f0f0f1e1e1e1e17171717171717171b1b1b1b1b1b1b1b1717171717171717707161601e1e1e1e17171717171717171d1d1d1d1d1d1d1d1717171717171717707161602e2f27260f0f0f0f0f0f0f0f1b1b1b1b0f0f0f0f1d1d1d1d1b1b1b1b0f0f0f0f1e1e1e1e1b1b1b1b1d1d1d1d1b1b1b1b1b1b1b1b1d1d1d1d1b1b1b1b707161602e2f2b2a0f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f17171717171717170f0f0f0f2e2f2d2c0f0f0f0f0f0f0f0f1b1b1b1b0f0f0f0f17171717171717170f0f0f0f1e1e1e1e64656160626361601e1e1e1e626361601e1e1e1e1e1e1e1e76776766
  | 0, 4, true =>
    0x222321200f0f0f0f0f0f0f0f282921200f0f0f0f24252120222321200f0f0f0f1e1e1e1e17171717171717171b1b1b1b1b1b1b1b1717171717171717606171701e1e1e1e17171717171717171d1d1d1d1d1d1d1d1717171717171717606171702e2f27260f0f0f0f0f0f0f0f1b1b1b1b0f0f0f0f1d1d1d1d1b1b1b1b0f0f0f0f1e1e1e1e1b1b1b1b1d1d1d1d1b1b1b1b1b1b1b1b1d1d1d1d1b1b1b1b606171702e2f2b2a0f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f17171717171717170f0f0f0f2e2f2d2c0f0f0f0f0f0f0f0f1b1b1b1b0f0f0f0f17171717171717170f0f0f0f1e1e1e1e60616564606163621e1e1e1e606163621e1e1e1e1e1e1e1e66677776
  | 1, 2, false =>
    0x212322201b1b1b1b1b1b1b1b303121201b1b1b1b28292120212322201b1b1b1b1d1d1d1d0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f646662601d1d1d1d0f0f0f0f0f0f0f0f1d1d1d1d1e1e1e1e0f0f0f0f0f0f0f0f6465616035372725171717171b1b1b1b17171717171717171e1e1e1e171717171b1b1b1b1d1d1d1d171717171e1e1e1e17171717171717171d1d1d1d17171717646561602d2f27250f0f0f0f0f0f0f0f1e1e1e1e1b1b1b1b0f0f0f0f0f0f0f0f1b1b1b1b2d2f2e2c0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f1b1b1b1b1d1d1d1d64666260616362601d1d1d1d616362601d1d1d1d1d1d1d1d6d6f6b69
  | 1, 2, true =>
    0x212322201b1b1b1b1b1b1b1b303121201b1b1b1b28292120212322201b1b1b1b1d1d1d1d0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f606266641d1d1d1d0f0f0f0f0f0f0f0f1d1d1d1d1e1e1e1e0f0f0f0f0f0f0f0f6061656435372725171717171b1b1b1b17171717171717171e1e1e1e171717171b1b1b1b1d1d1d1d171717171e1e1e1e17171717171717171d1d1d1d17171717606165642d2f27250f0f0f0f0f0f0f0f1e1e1e1e1b1b1b1b0f0f0f0f0f0f0f0f1b1b1b1b2d2f2e2c0f0f0f0f0f0f0f0f17171717171717170f0f0f0f0f0f0f0f1b1b1b1b1d1d1d1d60626664606263611d1d1d1d606263611d1d1d1d1d1d1d1d696b6f6d
  | 1, 3, false =>
    0x21232220171717171717171730312120171717172425212021232220171717171d1d1d1d0f0f0f0f0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f0f0f0f0f686a62601d1d1d1d0f0f0f0f0f0f0f0f1d1d1d1d1e1e1e1e0f0f0f0f0f0f0f0f686961603537272517171717171717171b1b1b1b171717171e1e1e1e1b1b1b1b171717171d1d1d1d1b1b1b1b1e1e1e1e1b1b1b1b1b1b1b1b1d1d1d1d1b1b1b1b686961602d2f2b290f0f0f0f0f0f0f0f1e1e1e1e171717170f0f0f0f0f0f0f0f171717172d2f2e2c0f0f0f0f0f0f0f0f1b1b1b1b171717170f0f0f0f0f0f0f0f171717171d1d1d1d64666260616362601d1d1d1d616362601d1d1d1d1d1d1d1d6d6f6765
  | 1, 3, true =>
    0x21232220171717171717171730312120171717172425212021232220171717171d1d1d1d0f0f0f0f0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f0f0f0f0f60626a681d1d1d1d0f0f0f0f0f0f0f0f1d1d1d1d1e1e1e1e0f0f0f0f0f0f0f0f606169683537272517171717171717171b1b1b1b171717171e1e1e1e1b1b1b1b171717171d1d1d1d1b1b1b1b1e1e1e1e1b1b1b1b1b1b1b1b1d1d1d1d1b1b1b1b606169682d2f2b290f0f0f0f0f0f0f0f1e1e1e1e171717170f0f0f0f0f0f0f0f171717172d2f2e2c0f0f0f0f0f0f0f0f1b1b1b1b171717170f0f0f0f0f0f0f0f171717171d1d1d1d60626664606263611d1d1d1d606263611d1d1d1d1d1d1d1d65676f6d
  | 1, 4, false =>
    0x212322200f0f0f0f0f0f0f0f282921200f0f0f0f24252120212322200f0f0f0f1d1d1d1d17171717171717171b1b1b1b1b1b1b1b1717171717171717707262601d1d1d1d17171717171717171d1d1d1d1e1e1e1e1717171717171717707161602d2f27250f0f0f0f0f0f0f0f1b1b1b1b0f0f0f0f1e1e1e1e1b1b1b1b0f0f0f0f1d1d1d1d1b1b1b1b1e1e1e1e1b1b1b1b1b1b1b1b1d1d1d1d1b1b1b1b707161602d2f2b290f0f0f0f0f0f0f0f1e1e1e1e0f0f0f0f17171717171717170f0f0f0f2d2f2e2c0f0f0f0f0f0f0f0f1b1b1b1b0f0f0f0f17171717171717170f0f0f0f1d1d1d1d64666260616362601d1d1d1d616362601d1d1d1d1d1d1d1d75776765
  | 1, 4, true =>
    0x212322200f0f0f0f0f0f0f0f282921200f0f0f0f24252120212322200f0f0f0f1d1d1d1d17171717171717171b1b1b1b1b1b1b1b1717171717171717606272701d1d1d1d17171717171717171d1d1d1d1e1e1e1e1717171717171717606171702d2f27250f0f0f0f0f0f0f0f1b1b1b1b0f0f0f0f1e1e1e1e1b1b1b1b0f0f0f0f1d1d1d1d1b1b1b1b1e1e1e1e1b1b1b1b1b1b1b1b1d1d1d1d1b1b1b1b606171702d2f2b290f0f0f0f0f0f0f0f1e1e1e1e0f0f0f0f17171717171717170f0f0f0f2d2f2e2c0f0f0f0f0f0f0f0f1b1b1b1b0f0f0f0f17171717171717170f0f0f0f1d1d1d1d60626664606263611d1d1d1d606263611d1d1d1d1d1d1d1d65677775
  | 2, 3, false =>
    0x21252420171717171717171730312120171717172223212021232220171717171b1b1b1b0f0f0f0f0f0f0f0f1b1b1b1b1d1d1d1d0f0f0f0f0f0f0f0f686a62601b1b1b1b0f0f0f0f0f0f0f0f1b1b1b1b1e1e1e1e0f0f0f0f0f0f0f0f686961603337272317171717171717171d1d1d1d171717171e1e1e1e1d1d1d1d171717171b1b1b1b1d1d1d1d1e1e1e1e1b1b1b1b1d1d1d1d1b1b1b1b1b1b1b1b686961602b2f2d290f0f0f0f0f0f0f0f1e1e1e1e171717170f0f0f0f0f0f0f0f171717172b2f2e2a0f0f0f0f0f0f0f0f1d1d1d1d171717170f0f0f0f0f0f0f0f171717171b1b1b1b62666460616564601b1b1b1b616564601b1b1b1b1b1b1b1b6b6f6763
  | 2, 3, true =>
    0x21252420171717171717171730312120171717172223212021232220171717171b1b1b1b0f0f0f0f0f0f0f0f1b1b1b1b1d1d1d1d0f0f0f0f0f0f0f0f60626a681b1b1b1b0f0f0f0f0f0f0f0f1b1b1b1b1e1e1e1e0f0f0f0f0f0f0f0f606169683337272317171717171717171d1d1d1d171717171e1e1e1e1d1d1d1d171717171b1b1b1b1d1d1d1d1e1e1e1e1b1b1b1b1d1d1d1d1b1b1b1b1b1b1b1b606169682b2f2d290f0f0f0f0f0f0f0f1e1e1e1e171717170f0f0f0f0f0f0f0f171717172b2f2e2a0f0f0f0f0f0f0f0f1d1d1d1d171717170f0f0f0f0f0f0f0f171717171b1b1b1b60646662606465611b1b1b1b606465611b1b1b1b1b1b1b1b63676f6b
  | 2, 4, false =>
    0x212524200f0f0f0f0f0f0f0f282921200f0f0f0f22232120212322200f0f0f0f1b1b1b1b17171717171717171b1b1b1b1d1d1d1d1717171717171717707262601b1b1b1b17171717171717171b1b1b1b1e1e1e1e1717171717171717707161602b2f27230f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f1e1e1e1e1d1d1d1d0f0f0f0f1b1b1b1b1d1d1d1d1e1e1e1e1b1b1b1b1d1d1d1d1b1b1b1b1b1b1b1b707161602b2f2d290f0f0f0f0f0f0f0f1e1e1e1e0f0f0f0f17171717171717170f0f0f0f2b2f2e2a0f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f17171717171717170f0f0f0f1b1b1b1b62666460616564601b1b1b1b616564601b1b1b1b1b1b1b1b73776763
  | 2, 4, true =>
    0x212524200f0f0f0f0f0f0f0f282921200f0f0f0f22232120212322200f0f0f0f1b1b1b1b17171717171717171b1b1b1b1d1d1d1d1717171717171717606272701b1b1b1b17171717171717171b1b1b1b1e1e1e1e1717171717171717606171702b2f27230f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f1e1e1e1e1d1d1d1d0f0f0f0f1b1b1b1b1d1d1d1d1e1e1e1e1b1b1b1b1d1d1d1d1b1b1b1b1b1b1b1b606171702b2f2d290f0f0f0f0f0f0f0f1e1e1e1e0f0f0f0f17171717171717170f0f0f0f2b2f2e2a0f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f17171717171717170f0f0f0f1b1b1b1b60646662606465611b1b1b1b606465611b1b1b1b1b1b1b1b63677773
  | 3, 4, false =>
    0x212928200f0f0f0f0f0f0f0f242521200f0f0f0f22232120212322200f0f0f0f171717171b1b1b1b1b1b1b1b171717171d1d1d1d171717171717171770726260171717171b1b1b1b1b1b1b1b171717171e1e1e1e171717171717171770716160272f2b230f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f1e1e1e1e1d1d1d1d0f0f0f0f171717171d1d1d1d1e1e1e1e171717171d1d1d1d171717171717171770716160272f2d250f0f0f0f0f0f0f0f1e1e1e1e0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f272f2e260f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f17171717626a68606169686017171717616968601717171717171717737b6b63
  | 3, 4, true =>
    0x212928200f0f0f0f0f0f0f0f242521200f0f0f0f22232120212322200f0f0f0f171717171b1b1b1b1b1b1b1b171717171d1d1d1d171717171717171760627270171717171b1b1b1b1b1b1b1b171717171e1e1e1e171717171717171760617170272f2b230f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f1e1e1e1e1d1d1d1d0f0f0f0f171717171d1d1d1d1e1e1e1e171717171d1d1d1d171717171717171760617170272f2d250f0f0f0f0f0f0f0f1e1e1e1e0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f272f2e260f0f0f0f0f0f0f0f1d1d1d1d0f0f0f0f1b1b1b1b1b1b1b1b0f0f0f0f1717171760686a626068696117171717606869611717171717171717636b7b73
  | _, _, _ => 0

private theorem checkedOne (pivot : Fin 5) (diagonal : Bool) :
    checkBlock (checkOne diagonal) (rowWords (2 ^ pivot.val) pivot.val)
      (tableOne pivot.val diagonal) = true := by
  fin_cases pivot <;> cases diagonal <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkedTwo (left right : Fin 5) (ordered : left < right) (high : Bool) :
    checkBlock (checkTwo high) (inputsTwo left.val right.val)
      (tableTwo left.val right.val high) = true := by
  fin_cases left <;> fin_cases right <;>
    first | (exfalso; revert ordered; decide) | (cases high <;> rfl)

private theorem supportOne (pivot : Fin 1 → Fin 5) (dirs : Fin 1 → Bits 5)
    (hd : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0)
    (B : Bits 1 →ₗ[ZMod 2] Bits 1) :
    ∃ (delta : Bits 1) (mask : Bits 5),
      (∀ j, dotProduct mask (dirs j) = B delta j) ∧
      O2M2.branchWeights ((∑ j, delta j • dirs j), mask) := by
  obtain ⟨row, hrow⟩ := point_surj (dirs 0)
  have mem : row.val ∈ rowWords (2 ^ (pivot 0).val) (pivot 0).val := by
    apply row_mem (pivot_word_lt (pivot 0))
    intro pos hpos
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hpos
    have eq : pos = pivot 0 := Fin.ext hpos.symm
    subst pos
    simpa only [hrow, ite_eq_left rfl] using hd 0 0
  let diagonal := decide (B (basisBit 0) 0 = 1)
  obtain ⟨code, valid⟩ := exists_checked mem (checkedOne (pivot 0) diagonal)
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq] at valid
  refine ⟨O2M2.point (code >>> 5), O2M2.point (code &&& 31), ?_, ?_⟩
  · intro index
    have eq : index = 0 := Subsingleton.elim _ _
    subst index
    rw [apply_basis, Fin.sum_univ_one, ← hrow, point_bitZ]
    simpa only [dot_bits, bitZ_and, diagonal, bitZ_decide, mul_comm, Fin.val_zero] using
      congrArg bitZ valid.2
  · have select := point_selected (n := 5) (code >>> 5) row.val (0 : Fin 1)
    simp only [Fin.val_zero] at select
    simpa only [select, hrow, Fin.sum_univ_one] using
      checkWeights_sound valid.1

private theorem supportTwo (pivot : Fin 2 → Fin 5) (dirs : Fin 2 → Bits 5)
    (hp : StrictMono pivot) (hd : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0)
    (B : Bits 2 →ₗ[ZMod 2] Bits 2)
    (symm : ∀ x y, dotProduct (B x) y = dotProduct (B y) x) :
    ∃ (delta : Bits 2) (mask : Bits 5),
      (∀ j, dotProduct mask (dirs j) = B delta j) ∧
      O2M2.branchWeights ((∑ j, delta j • dirs j), mask) := by
  choose rows hrows using fun index => point_surj (dirs index)
  let pivots := 2 ^ (pivot 0).val ||| 2 ^ (pivot 1).val
  have hpivots : pivots < 32 :=
    Nat.or_lt_two_pow (n := 5) (pivot_word_lt (pivot 0)) (pivot_word_lt (pivot 1))
  have memRow (index : Fin 2) : (rows index).val ∈ rowWords pivots (pivot index).val := by
    apply row_mem hpivots
    intro pos hpos
    simp only [pivots, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
      at hpos
    obtain ⟨other, rfl⟩ : ∃ other, pivot other = pos := by
      exact hpos.elim (fun eq => ⟨0, Fin.ext eq⟩) (fun eq => ⟨1, Fin.ext eq⟩)
    simp only [hrows, hd, hp.injective.eq_iff, eq_comm (a := other)]
  let diagonal := decide (B (basisBit 0) 0 = 1)
  let cross := decide (B (basisBit 1) 0 = 1)
  let high := decide (B (basisBit 1) 1 = 1)
  have mem : ((rows 0).val, (rows 1).val, diagonal, cross) ∈
      inputsTwo (pivot 0).val (pivot 1).val := by
    apply List.mem_flatMap.mpr
    refine ⟨_, memRow 0, List.mem_flatMap.mpr ⟨_, memRow 1, ?_⟩⟩
    cases diagonal <;> cases cross <;> simp
  have hcross : B (basisBit 0) 1 = B (basisBit 1) 0 := by
    simpa only [basisBit, dotProduct_single_one] using symm (basisBit 0) (basisBit 1)
  obtain ⟨code, valid⟩ := exists_checked mem (checkedTwo (pivot 0) (pivot 1) (hp (by decide)) high)
  simp only [checkTwo, Bool.and_eq_true, beq_iff_eq] at valid
  refine ⟨O2M2.point (code >>> 5), O2M2.point (code &&& 31), ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    constructor
    · rw [apply_basis, Fin.sum_univ_two, ← hrows 0, point_bitZ, point_bitZ]
      simpa only [dot_bits, bitZ_xor, bitZ_and, diagonal, cross, bitZ_decide, mul_comm,
        Fin.val_zero, Fin.val_one] using
        congrArg bitZ valid.1.2
    · rw [apply_basis, Fin.sum_univ_two, ← hrows 1, point_bitZ, point_bitZ, hcross]
      simpa only [dot_bits, bitZ_xor, bitZ_and, cross, high, bitZ_decide, mul_comm,
        Fin.val_zero, Fin.val_one] using
        congrArg bitZ valid.2
  · have selectZero := point_selected (n := 5) (code >>> 5) (rows 0).val (0 : Fin 2)
    have selectOne := point_selected (n := 5) (code >>> 5) (rows 1).val (1 : Fin 2)
    simp only [Fin.val_zero] at selectZero
    simp only [Fin.val_one] at selectOne
    simpa only [point_xor, selectZero, selectOne, hrows, Fin.sum_univ_two] using
      checkWeights_sound valid.1.1

theorem O2M2.good_pauli_label_support_low (d : ℕ) (hsize : d ≤ 2) (pivot : Fin d → Fin 5) (dirs : Fin d → O2.Bits 5) (hp : StrictMono pivot) (hd : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0) (B : O2.Bits d →ₗ[ZMod 2] O2.Bits d) (symm : ∀ x y, dotProduct (B x) y = dotProduct (B y) x) :
    ∃ (delta : O2.Bits d) (mask : O2.Bits 5),
  let shift := ∑ j, delta j • dirs j
  (∀ j, dotProduct mask (dirs j) = B delta j) ∧ branchWeights (shift, mask) := by
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  · refine ⟨0, O2M2.point 15, fun index => index.elim0, ?_⟩
    rw [Fin.sum_univ_zero]
    have zeroPoint : O2M2.point (n := 5) 0 = 0 := by
      funext pos
      simp [O2M2.point]
    rw [← zeroPoint]
    exact checkWeights_sound (by rfl : checkWeights 0 15 = true)
  · exact supportOne pivot dirs hd B
  · exact supportTwo pivot dirs hp hd B symm
