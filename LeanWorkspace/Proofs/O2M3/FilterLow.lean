import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

open O2M3
open O2M2 (point)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def bitValue (bit : Bool) : ZMod 2 := if bit then 1 else 0

private theorem bitValue_xor (left right : Bool) :
    bitValue (left ^^ right) = bitValue left + bitValue right := by decide +revert

private theorem bitValue_and (left right : Bool) :
    bitValue (left && right) = bitValue left * bitValue right := by decide +revert

private theorem point_zero {dim : ℕ} : point 0 = (0 : Bits dim) := by
  funext index
  simp [point]

private theorem point_xor {dim : ℕ} (left right : ℕ) :
    point (left ^^^ right) = (point left + point right : Bits dim) := by
  funext index
  exact (congrArg bitValue (Nat.testBit_xor left right index.val)).trans (bitValue_xor _ _)

private theorem point_and {dim : ℕ} (left right : ℕ) :
    point (left &&& right) = (point left * point right : Bits dim) := by
  funext index
  exact (congrArg bitValue (Nat.testBit_and left right index.val)).trans (bitValue_and _ _)

private theorem packBits {dim : ℕ} (bits : Bits dim) :
    ∃ code : Fin (2 ^ dim), point code.val = bits := by
  let digits := List.ofFn fun index => (bits index).val
  have hdigits : ∀ digit ∈ digits, digit < 2 := by
    intro digit hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    exact ZMod.val_lt (bits index)
  refine ⟨⟨Nat.ofDigits 2 digits, ?_⟩, ?_⟩
  · simpa [digits] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2) hdigits
  · funext index
    have hindex : index.val < digits.length := by simp [digits]
    have hread : Nat.ofDigits 2 digits / 2 ^ index.val % 2 = (bits index).val := by
      rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide : 0 < 2) _ hdigits,
        List.drop_eq_getElem_cons hindex, Nat.ofDigits_mod_eq_head!]
      simpa [digits] using Nat.mod_eq_of_lt (ZMod.val_lt (bits index))
    change bitValue ((Nat.ofDigits 2 digits).testBit index.val) = bits index
    rw [Nat.testBit_eq_decide_div_mod_eq, hread]
    exact (show ∀ digit : ZMod 2, bitValue (decide (digit.val = 1)) = digit by decide) _

private def unitBit {dim : ℕ} (index : Fin dim) : Bits dim := Pi.single index 1

private theorem point_power {dim : ℕ} (index : Fin dim) :
    point (2 ^ index.val) = unitBit index := by
  funext pos
  simp [point, unitBit, Nat.testBit_two_pow, Fin.val_inj, Pi.single_apply, eq_comm (a := index)]

private theorem sum_unitBit {dim : ℕ} (coeffs : Bits dim) :
    ∑ index, coeffs index • unitBit index = coeffs := by
  funext index
  simp [unitBit, Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

private def selectWord (coeffs index word : ℕ) : ℕ :=
  if coeffs.testBit index then word else 0

private theorem point_selectWord {dim : ℕ} (coeffs index word : ℕ) :
    point (selectWord coeffs index word) =
      (bitValue (coeffs.testBit index) • point word : Bits dim) := by
  cases hbit : coeffs.testBit index <;> simp [selectWord, bitValue, hbit, point_zero]

private def xorSum : (dim : ℕ) → (Fin dim → ℕ) → ℕ
  | 0, _ => 0
  | dim + 1, words => words 0 ^^^ xorSum dim (fun index => words index.succ)

private theorem point_xorSum {ambient dim : ℕ} (words : Fin dim → ℕ) :
    point (xorSum dim words) = (∑ index, point (words index) : Bits ambient) := by
  induction dim with
  | zero => simp [xorSum, point_zero]
  | succ dim ih => rw [xorSum, point_xor, ih, Fin.sum_univ_succ]

private def expandWord (coeffs : ℕ) (dirs : List ℕ) : ℕ :=
  xorSum dirs.length (fun index => selectWord coeffs index.val (dirs.get index))

private def expand {dim : ℕ} (dirs : Fin dim → Bits 5) : Bits dim →ₗ[ZMod 2] Bits 5 :=
  Fintype.linearCombination (ZMod 2) dirs

private theorem point_expandWord (dirs : List ℕ) (coeffs : ℕ) :
    point (expandWord coeffs dirs) =
      expand (fun index => point (dirs.get index)) (point coeffs) := by
  simp only [expandWord, point_xorSum, point_selectWord]
  rfl

private theorem expansion_in_range {dim : ℕ} (dirs : Fin dim → Bits 5)
    (coeffs : Bits dim) : expand dirs coeffs ∈ LinearMap.range (expand dirs) :=
  ⟨coeffs, rfl⟩

private def projection {dim : ℕ} (pivot : Fin dim → Fin 5) : Bits 5 →ₗ[ZMod 2] Bits dim :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) pivot

private theorem projection_expand {dim : ℕ} (pivot : Fin dim → Fin 5)
    (dirs : Fin dim → Bits 5) (hdirs : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0)
    (coeffs : Bits dim) : projection pivot (expand dirs coeffs) = coeffs := by
  funext index
  change (∑ j, coeffs j • dirs j) (pivot index) = coeffs index
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdirs, mul_ite]

private def phasePower (phase : ZMod 4) : F := (256 : F) ^ phase.val

private theorem imag_square : (256 : F) ^ 2 = -1 := by decide

private theorem imag_fourth : (256 : F) ^ 4 = 1 := by decide

private theorem phasePower_ne_zero (phase : ZMod 4) : phasePower phase ≠ 0 :=
  pow_ne_zero _ (by decide : (256 : F) ≠ 0)

private theorem phasePower_add (left right : ZMod 4) :
    phasePower (left + right) = phasePower left * phasePower right := by
  simp only [phasePower, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ imag_fourth).symm

private theorem phasePower_double (bit : ZMod 2) :
    phasePower (2 * (bit.val : ZMod 4)) = (-1 : F) ^ bit.val := by
  rw [← Nat.cast_two, ← Nat.cast_mul, phasePower, ZMod.val_natCast,
    ← pow_eq_pow_mod (2 * bit.val) imag_fourth, pow_mul, imag_square]

private theorem phase_cancel (value shiftPhase : ZMod 4) (baseMask polarMask : ZMod 2) :
    -(shiftPhase + 2 * (baseMask.val : ZMod 4)) + 2 * ((baseMask + polarMask).val : ZMod 4) +
      (value + shiftPhase + 2 * (polarMask.val : ZMod 4)) = value := by decide +revert

private theorem bits_add_self {dim : ℕ} (bits : Bits dim) : bits + bits = 0 := by
  funext index
  exact (show ∀ bit : ZMod 2, bit + bit = 0 by decide) (bits index)

private theorem chart_data {dim : ℕ} (pivot : Fin dim → Fin 5) (base : Bits 5)
    (dirs : Fin dim → Bits 5) (phase : Fin dim → ZMod 4) (quad : Fin dim → Fin dim → ZMod 2)
    (hbase : ∀ j, base (pivot j) = 0) (hdirs : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0) :
    let ket := quadraticKet (256 : F) pivot base dirs phase quad
    (∀ coeffs, ket (base + expand dirs coeffs) = phasePower (quadraticPhase phase quad coeffs)) ∧
    (∀ x, (¬ ∃ coeffs, x = base + expand dirs coeffs) → ket x = 0) := by
  change (∀ coeffs, _ = _) ∧ (∀ x, _ → _ = _)
  constructor
  · intro coeffs
    have hcoord : projection pivot (base + expand dirs coeffs) = coeffs := by
      rw [map_add, projection_expand pivot dirs hdirs]
      have hz : projection pivot base = 0 := funext hbase
      rw [hz, zero_add]
    unfold quadraticKet
    change (if base + expand dirs coeffs = base + expand dirs (projection pivot
      (base + expand dirs coeffs)) then phasePower (quadraticPhase phase quad
      (projection pivot (base + expand dirs coeffs))) else 0) = _
    rw [hcoord, ite_eq_left rfl]
  · intro x hx
    exact ite_eq_right fun heq => hx ⟨projection pivot x, heq⟩

private theorem small_dim {dim : ℕ} (base : Bits 5) (dirs : Fin dim → Bits 5) (u : Ket F 5)
    (hinj : Function.Injective (expand dirs)) (q : Bits dim → ZMod 4)
    (hon : ∀ coeffs, u (base + expand dirs coeffs) = phasePower (q coeffs))
    (hsize : (Finset.univ.filter fun x : Bits 5 => u x ≠ 0).card ≤ 8) : dim ≤ 3 := by
  classical
  let inject : Bits dim → {x // x ∈ Finset.univ.filter fun x : Bits 5 => u x ≠ 0} :=
    fun coeffs => ⟨base + expand dirs coeffs,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hon coeffs ▸ phasePower_ne_zero _⟩⟩
  have hcard := Fintype.card_le_of_injective inject (fun left right equal =>
    hinj (add_left_cancel (congrArg Subtype.val equal)))
  rw [Fintype.card_coe, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hcard.trans hsize)

private theorem fixed_of_mask {dim : ℕ} (u : Ket F 5) (base : Bits 5)
    (dirs : Fin dim → Bits 5) (q : Bits dim → ZMod 4)
    (B : Bits dim →ₗ[ZMod 2] Bits dim)
    (hpolar : ∀ x y, q (x + y) = q x + q y + 2 * (dotProduct (B y) x).val)
    (hon : ∀ t, u (base + expand dirs t) = phasePower (q t))
    (hoff : ∀ x, (¬ ∃ t, x = base + expand dirs t) → u x = 0)
    (delta : Bits dim) (mask : Bits 5) (hm : ∀ j, dotProduct mask (dirs j) = B delta j) :
    O2M2.pauliLinear 256 (expand dirs delta, mask) (-(q delta + 2 * (dotProduct mask base).val)) u = u := by
  have hmask (coeffs : Bits dim) :
      dotProduct mask (expand dirs coeffs) = dotProduct (B delta) coeffs := by
    change dotProduct mask (∑ j, coeffs j • dirs j) = _
    simp only [dotProduct_sum, dotProduct_smul, hm, smul_eq_mul]
    exact Finset.sum_congr rfl fun index _ => mul_comm _ _
  funext x
  change phasePower (-(q delta + 2 * (dotProduct mask base).val)) *
    (-1 : F) ^ (dotProduct mask x).val * u (x + expand dirs delta) = u x
  by_cases hx : ∃ t, x = base + expand dirs t
  · obtain ⟨t, rfl⟩ := hx
    rw [add_assoc, ← map_add, hon, hon, dotProduct_add, ← phasePower_double, hpolar, hmask]
    simp only [← phasePower_add, phase_cancel]
  · have htranslated : ¬ ∃ t, x + expand dirs delta = base + expand dirs t := by
      rintro ⟨t, heq⟩
      refine hx ⟨t - delta, ?_⟩
      rw [map_sub, ← add_sub_assoc, ← heq, add_sub_cancel_right]
    rw [hoff x hx, hoff _ htranslated, mul_zero]

private def dotMap {dim : ℕ} (left : Bits dim) : Bits dim →ₗ[ZMod 2] ZMod 2 :=
  ∑ index, left index • LinearMap.proj index

private theorem dotMap_apply {dim : ℕ} (left right : Bits dim) :
    dotMap left right = dotProduct left right := by
  simp [dotMap, dotProduct, LinearMap.sum_apply, smul_eq_mul]

private theorem rechart {oldDim dim : ℕ} (u : Ket F 5) (base : Bits 5)
    (old : Fin oldDim → Bits 5) (new : Fin dim → Bits 5) (pivot : Fin oldDim → Fin 5)
    (hleft : ∀ t, projection pivot (expand old t) = t)
    (hrange : LinearMap.range (expand old) = LinearMap.range (expand new))
    (q : Bits oldDim → ZMod 4) (B : Bits oldDim →ₗ[ZMod 2] Bits oldDim)
    (hzero : q 0 = 0)
    (hpolar : ∀ x y, q (x + y) = q x + q y + 2 * (dotProduct (B y) x).val)
    (hsym : ∀ x y, dotProduct (B x) y = dotProduct (B y) x)
    (hon : ∀ t, u (base + expand old t) = phasePower (q t))
    (hoff : ∀ x, (¬ ∃ t, x = base + expand old t) → u x = 0) :
    ∃ (r : Bits dim → ZMod 4) (C : Bits dim →ₗ[ZMod 2] Bits dim), r 0 = 0 ∧
      (∀ x y, r (x + y) = r x + r y + 2 * (dotProduct (C y) x).val) ∧
      (∀ x y, dotProduct (C x) y = dotProduct (C y) x) ∧
      (∀ t, u (base + expand new t) = phasePower (r t)) ∧
      (∀ x, (¬ ∃ t, x = base + expand new t) → u x = 0) := by
  let T := (projection pivot).comp (expand new)
  let adj : Bits oldDim →ₗ[ZMod 2] Bits dim :=
    LinearMap.pi fun index => dotMap (T (unitBit index))
  have hadj (a : Bits oldDim) (t : Bits dim) : dotProduct (adj a) t = dotProduct a (T t) := by
    conv_rhs => arg 2; rw [← sum_unitBit t, map_sum]
    simp only [dotProduct_sum, map_smul, dotProduct_smul, smul_eq_mul]
    change (∑ index, adj a index * t index) = _
    simp only [adj, LinearMap.pi_apply, dotMap_apply]
    exact Finset.sum_congr rfl fun index _ => by rw [dotProduct_comm a, mul_comm]
  refine ⟨q ∘ T, adj.comp (B.comp T), by simpa using hzero, ?_, ?_, ?_, ?_⟩
  · intro x y
    simpa [map_add, hadj] using hpolar (T x) (T y)
  · intro x y
    simpa [hadj] using hsym (T x) (T y)
  · intro t
    obtain ⟨s, hs⟩ : expand new t ∈ LinearMap.range (expand old) := hrange ▸ expansion_in_range new t
    have hcoord : s = T t := by rw [← hleft s, hs]; rfl
    rw [← hs, hon, hcoord]
    rfl
  · intro x hx
    apply hoff x
    rintro ⟨t, rfl⟩
    obtain ⟨s, hs⟩ : expand old t ∈ LinearMap.range (expand new) :=
      hrange ▸ expansion_in_range old t
    exact hx ⟨s, congrArg (base + ·) hs.symm⟩

private def upperSlot (row col : ℕ) : ℕ :=
  let upper := max row col
  upper * (upper + 1) / 2 + min row col

private def slots (dim : ℕ) : ℕ := dim * (dim + 1) / 2

private def upperEntries : Fin 6 → ℕ × ℕ :=
  ![(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]

private theorem slots_bound (dim : Fin 4) : slots dim.val ≤ 6 := by decide +revert

private theorem upperSlot_bound (dim : Fin 4) (row col : Fin dim.val) :
    upperSlot row.val col.val < slots dim.val := by decide +revert

private theorem upperEntries_slot (dim : Fin 4) (row col : Fin dim.val) :
    upperEntries ⟨upperSlot row.val col.val, (upperSlot_bound dim row col).trans_le (slots_bound dim)⟩ =
      if row ≤ col then (row.val, col.val) else (col.val, row.val) := by decide +revert

private def polarColumn (dim code : ℕ) (col : Fin dim) : ℕ :=
  xorSum dim (fun row => selectWord code (upperSlot row.val col.val) (2 ^ row.val))

private theorem point_polarColumn {dim : ℕ} (code : ℕ) (row col : Fin dim) :
    point (polarColumn dim code col) row = bitValue (code.testBit (upperSlot row.val col.val)) := by
  simp [polarColumn, point_xorSum, point_selectWord, point_power, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, unitBit, Pi.single_apply, mul_ite]

private theorem packPolar (dim : Fin 4) (B : Bits dim.val →ₗ[ZMod 2] Bits dim.val)
    (hs : ∀ left right, dotProduct (B left) right = dotProduct (B right) left) :
    ∃ code : Fin (2 ^ slots dim.val), ∀ row col : Fin dim.val,
      B (unitBit col) row = bitValue (code.val.testBit (upperSlot row.val col.val)) := by
  have hsym (row col : Fin dim.val) : B (unitBit col) row = B (unitBit row) col := by
    simpa only [unitBit, dotProduct_single_one] using hs (unitBit col) (unitBit row)
  let matrixBit := fun row col : ℕ =>
    if hr : row < dim.val then if hc : col < dim.val then B (unitBit ⟨col, hc⟩) ⟨row, hr⟩ else 0 else 0
  obtain ⟨code, hcode⟩ := packBits (fun slot : Fin (slots dim.val) =>
    let entry := upperEntries (slot.castLE (slots_bound dim))
    matrixBit entry.1 entry.2)
  refine ⟨code, fun row col => ?_⟩
  let slot : Fin (slots dim.val) := ⟨upperSlot row.val col.val, upperSlot_bound dim row col⟩
  have hentry := congrFun hcode slot
  change bitValue (code.val.testBit (upperSlot row.val col.val)) =
    matrixBit (upperEntries (slot.castLE (slots_bound dim))).1
      (upperEntries (slot.castLE (slots_bound dim))).2 at hentry
  have hlookup := upperEntries_slot dim row col
  change upperEntries (slot.castLE (slots_bound dim)) = _ at hlookup
  rw [hlookup] at hentry
  by_cases horder : row ≤ col
  · simpa [horder, matrixBit, row.isLt, col.isLt] using hentry.symm
  · simpa [horder, matrixBit, row.isLt, col.isLt, hsym col row] using hentry.symm

private def popFive (word : ℕ) : ℕ :=
  (if word.testBit 0 then 1 else 0) + (if word.testBit 1 then 1 else 0) +
    (if word.testBit 2 then 1 else 0) + (if word.testBit 3 then 1 else 0) +
    (if word.testBit 4 then 1 else 0)

private def parity (word : ℕ) : ℕ := popFive word % 2

private def parityN (dim word : ℕ) : ℕ := weight (point (n := dim) word) % 2

private theorem weight_word (word : ℕ) : weight (point (n := 5) word) = popFive word := by
  simp only [weight, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, point, popFive,
    apply_ite ZMod.val, ZMod.val_one, ZMod.val_zero, add_assoc]
  rfl

private theorem dot_wordN (dim left right : ℕ) :
    (dotProduct (point (n := dim) left) (point right)).val = parityN dim (left &&& right) := by
  have bitCast (bit : ZMod 2) : ((bit.val : ℕ) : ZMod 2) = bit := ZMod.natCast_zmod_val bit
  have hdot : dotProduct (point (n := dim) left) (point right) =
      (weight (point (n := dim) (left &&& right)) : ZMod 2) := by
    simp [point_and, weight, Nat.cast_sum, Pi.mul_apply, bitCast, dotProduct]
  rw [hdot, ZMod.val_natCast]
  rfl

private theorem dot_word (left right : ℕ) :
    (dotProduct (point (n := 5) left) (point right)).val = parity (left &&& right) := by
  rw [dot_wordN, parityN, weight_word]
  rfl

private theorem pure_weight (shift mask : ℕ) :
    weight (fun j : Fin 5 => (1 - point shift j) * point mask j) = popFive (mask &&& (31 ^^^ shift)) := by
  have hall : (point (n := 5) 31) = 1 := by decide
  rw [← weight_word, point_and, point_xor, hall]
  congr 1
  funext index
  have hh : ∀ a b : ZMod 2, (1 - a) * b = b * (1 + a) := by decide
  exact hh _ _

private def kindCode (shift mask : ℕ) : ℕ :=
  match popFive shift, popFive (mask &&& (31 ^^^ shift)) with
  | 1, 1 => 0
  | 1, 3 => 1
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 4
  | 2, 3 => 5
  | 3, 1 => 6
  | 4, 0 => 7
  | 4, 1 => 8
  | _, _ => 9

private theorem kindCode_spec (shift pure : Fin 6) (kind : Fin 9)
    (hkind : (match shift.val, pure.val with
      | 1, 1 => 0 | 1, 3 => 1 | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 4
      | 2, 3 => 5 | 3, 1 => 6 | 4, 0 => 7 | 4, 1 => 8 | _, _ => 9) = kind.val) :
    shift.val = (badType kind).1 ∧ pure.val = (badType kind).2.1 ∧
      (pure.val = 0 → (badType kind).2.2 = 2) := by decide +revert

private theorem popFive_le (word : ℕ) : popFive word ≤ 5 := by
  unfold popFive
  split <;> split <;> split <;> split <;> split <;> decide

private theorem bad_of_code (shift mask : ℕ) (angle : ZMod 4)
    (hherm : angle.val % 2 = parity (mask &&& shift)) (hkind : kindCode shift mask < 9)
    (hsign : popFive (mask &&& (31 ^^^ shift)) = 0 →
      (angle + (popFive (shift &&& mask) : ZMod 4)) = 2) :
    BadPauli ((point shift, point mask), angle) := by
  let kind : Fin 9 := ⟨kindCode shift mask, hkind⟩
  have h := kindCode_spec ⟨popFive shift, by have := popFive_le shift; omega⟩
    ⟨popFive (mask &&& (31 ^^^ shift)), by have := popFive_le (mask &&& (31 ^^^ shift)); omega⟩ kind rfl
  refine ⟨?_, kind, (weight_word shift).trans h.1, (pure_weight shift mask).trans h.2.1, ?_⟩
  · change angle.val % 2 = (dotProduct (point (n := 5) shift) (point mask)).val
    rw [dot_word, Nat.and_comm]
    exact hherm
  · intro hpure
    have hz := h.2.1.trans hpure
    rw [show (fun j : Fin 5 => point shift j * point mask j) = point (shift &&& mask) from
      (point_and shift mask).symm, weight_word, h.2.2 hz]
    exact hsign hz

private theorem phase_parity (value : ZMod 4) (bit baseBit : ZMod 2)
    (h : value + value + 2 * (bit.val : ZMod 4) = 0) :
    value.val % 2 = bit.val ∧ (-(value + 2 * (baseBit.val : ZMod 4))).val % 2 = bit.val := by
  decide +revert

private def compatible (dirs : List ℕ) (code label : ℕ) : Bool :=
  let delta := label / 32
  let mask := label % 32
  (List.finRange dirs.length).all fun j =>
    parity (mask &&& dirs.get j) == parityN dirs.length (polarColumn dirs.length code j &&& delta)

private theorem compatible_spec (dirs : List ℕ) (code label : ℕ)
    (B : Bits dirs.length →ₗ[ZMod 2] Bits dirs.length)
    (hentries : ∀ row col, B (unitBit col) row = bitValue (code.testBit (upperSlot row.val col.val)))
    (hcompat : compatible dirs code label = true) :
    ∀ j, dotProduct (point (n := 5) (label % 32)) (point (dirs.get j)) = B (point (label / 32)) j := by
  intro j
  have h := List.all_eq_true.mp hcompat j (List.mem_finRange j)
  simp only [beq_iff_eq] at h
  have hcol : point (polarColumn dirs.length code j) = B (unitBit j) := by
    funext row
    rw [point_polarColumn, hentries]
  have hsym (row : Fin dirs.length) : B (unitBit row) j = B (unitBit j) row := by
    rw [hentries, hentries]
    simp [upperSlot, max_comm, min_comm]
  have hrow (t : Bits dirs.length) : B t j = dotProduct (B (unitBit j)) t := by
    conv_lhs => rw [← sum_unitBit t, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hsym, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hrow, ← hcol]
  apply ZMod.val_injective _
  rw [dot_word, dot_wordN, h]

private def clearAt (pivot word pos : ℕ) : ℕ :=
  if word.testBit pos then word ^^^ pivot else word

private def reduceAt (rows : List ℕ × List ℕ) (pos : ℕ) : List ℕ × List ℕ :=
  match rows.2.find? (fun word => word.testBit pos) with
  | none => rows
  | some word => (rows.1.map (fun other => clearAt word other pos) ++ [word],
      (rows.2.erase word).map (fun other => clearAt word other pos))

private def reduceRows (rows : List ℕ) : List ℕ :=
  ((List.range 5).foldl reduceAt ([], rows)).1

private def spanWords (dirs : List ℕ) : List ℕ :=
  (List.range (2 ^ dirs.length)).map fun coeffs => expandWord coeffs dirs

private def dependentRows (dirs : List ℕ) : Bool :=
  (List.range (2 ^ dirs.length)).any fun coeffs => coeffs != 0 && expandWord coeffs dirs == 0

private def Block := List ℕ × ℕ × List (ℕ × List ℕ)

private def blockTable : List (List Block) := [
  [
    ([], 0x0, [])
  ],
  [
    ([1], 0x2322, []),
    ([1, 2], 0x2322252423222524, []),
    ([1, 6], 0x2322292823222928, []),
    ([1, 10], 0x2322252423222524, []),
    ([1, 14], 0x2322313023223130, []),
    ([1, 18], 0x2322252423222524, []),
    ([1, 22], 0x2322292823222928, []),
    ([1, 26], 0x2322252423222524, []),
    ([1, 30], 0x2322000023220000, [(0, [64, 70, 74, 76, 82, 84, 88, 94]), (1, [64, 70, 74, 76, 82, 84, 88, 94]), (4, [66, 68, 72, 78, 80, 86, 90, 92]), (5, [66, 68, 72, 78, 80, 86, 90, 92])]),
    ([1, 4], 0x2524232225242322, []),
    ([1, 12], 0x2524232225242322, []),
    ([1, 20], 0x2524232225242322, []),
    ([1, 28], 0x2524232225242322, []),
    ([1, 8], 0x2928232229282322, []),
    ([1, 24], 0x2928232229282322, []),
    ([1, 16], 0x3130232231302322, []),
    ([1, 2, 4], 0x2f2e25242f2e252423222928232229282f2e25242f2e252423222928232229282f2e25242f2e252423222928232229282f2e25242f2e25242322292823222928, []),
    ([1, 2, 12], 0x37362524373625242322313023223130373625243736252423223130232231303736252437362524232231302322313037362524373625242322313023223130, []),
    ([1, 2, 20], 0x2f2e25242f2e252423222928232229282f2e25242f2e252423222928232229282f2e25242f2e252423222928232229282f2e25242f2e25242322292823222928, []),
    ([1, 2, 28], 0x6c6d25246e6f25242322464623224444434325244141252423226f6e23226d6c6c6d25246e6f25242322464623224444434325244141252423226f6e23226d6c, []),
    ([1, 10, 4], 0x37362524373625242322313023223130373625243736252423223130232231303736252437362524232231302322313037362524373625242322313023223130, []),
    ([1, 10, 12], 0x292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e, []),
    ([1, 10, 20], 0x47472524454525242322464623224444434325244141252423225656232254544747252445452524232246462322444443432524414125242322565623225454, []),
    ([1, 10, 28], 0x292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e, []),
    ([1, 18, 4], 0x2f2e25242f2e252423222928232229282f2e25242f2e252423222928232229282f2e25242f2e252423222928232229282f2e25242f2e25242322292823222928, []),
    ([1, 18, 12], 0x47472524454525242322464623224444434325244141252423224e4e23224c4c47472524454525242322464623224444434325244141252423224e4e23224c4c, []),
    ([1, 18, 20], 0x2f2e25242f2e252423222928232229282f2e25242f2e252423222928232229282f2e25242f2e252423222928232229282f2e25242f2e25242322292823222928, []),
    ([1, 18, 28], 0x31302524313025242322373623223736313025243130252423223736232237363130252431302524232237362322373631302524313025242322373623223736, []),
    ([1, 26, 4], 0xaaab2524aaab2524232246462322444443432524414125242322afae2322afaeaeaf2524aeaf2524232246462322444443432524414125242322abaa2322abaa, []),
    ([1, 26, 12], 0x292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e, []),
    ([1, 26, 20], 0x31302524313025242322373623223736313025243130252423223736232237363130252431302524232237362322373631302524313025242322373623223736, []),
    ([1, 26, 28], 0x292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e292825242928252423222f2e23222f2e, []),
    ([1, 2, 8], 0x2f2e29282f2e292823222524232225242f2e29282f2e292823222524232225242f2e29282f2e292823222524232225242f2e29282f2e29282322252423222524, []),
    ([1, 2, 24], 0x2f2e29282f2e292823222524232225242f2e29282f2e292823222524232225242f2e29282f2e292823222524232225242f2e29282f2e29282322252423222524, []),
    ([1, 6, 8], 0x3b3a29283b3a292823223130232231303b3a29283b3a292823223130232231303b3a29283b3a292823223130232231303b3a29283b3a29282322313023223130, []),
    ([1, 6, 24], 0x4b4b29284949292823224a4a23224848434329284141292823225a5a232258584b4b29284949292823224a4a23224848434329284141292823225a5a23225858, []),
    ([1, 18, 8], 0x2f2e29282f2e292823222524232225242f2e29282f2e292823222524232225242f2e29282f2e292823222524232225242f2e29282f2e29282322252423222524, []),
    ([1, 18, 24], 0x2f2e29282f2e292823222524232225242f2e29282f2e292823222524232225242f2e29282f2e292823222524232225242f2e29282f2e29282322252423222524, []),
    ([1, 22, 8], 0xa6a72928a6a7292823224a4a2322484843432928414129282322afae2322afaeaeaf2928aeaf292823224a4a2322484843432928414129282322a7a62322a7a6, []),
    ([1, 22, 24], 0x313029283130292823223b3a23223b3a313029283130292823223b3a23223b3a313029283130292823223b3a23223b3a313029283130292823223b3a23223b3a, []),
    ([1, 2, 16], 0x37363130373631302322252423222524373631303736313023222524232225243736313037363130232225242322252437363130373631302322252423222524, []),
    ([1, 6, 16], 0x3b3a31303b3a313023222928232229283b3a31303b3a313023222928232229283b3a31303b3a313023222928232229283b3a31303b3a31302322292823222928, []),
    ([1, 10, 16], 0x37363130373631302322252423222524373631303736313023222524232225243736313037363130232225242322252437363130373631302322252423222524, []),
    ([1, 14, 16], 0xa6a73130a6a73130232252522322505043433130414131302322b7b62322b7b6b6b73130b6b73130232252522322505043433130414131302322a7a62322a7a6, []),
    ([1, 4, 8], 0x2f2e29282f2e292825242322252423222f2e29282f2e292825242322252423222f2e29282f2e292825242322252423222f2e29282f2e29282524232225242322, []),
    ([1, 4, 24], 0x2f2e29282f2e292825242322252423222f2e29282f2e292825242322252423222f2e29282f2e292825242322252423222f2e29282f2e29282524232225242322, []),
    ([1, 20, 8], 0x2f2e29282f2e292825242322252423222f2e29282f2e292825242322252423222f2e29282f2e292825242322252423222f2e29282f2e29282524232225242322, []),
    ([1, 20, 24], 0x2f2e29282f2e292825242322252423222f2e29282f2e292825242322252423222f2e29282f2e292825242322252423222f2e29282f2e29282524232225242322, []),
    ([1, 4, 16], 0x37363130373631302524232225242322373631303736313025242322252423223736313037363130252423222524232237363130373631302524232225242322, []),
    ([1, 12, 16], 0x37363130373631302524232225242322373631303736313025242322252423223736313037363130252423222524232237363130373631302524232225242322, []),
    ([1, 8, 16], 0x3b3a31303b3a313029282322292823223b3a31303b3a313029282322292823223b3a31303b3a313029282322292823223b3a31303b3a31302928232229282322, [])
  ],
  [
    ([2], 0x2321, []),
    ([2, 4], 0x2624232126242321, []),
    ([2, 12], 0x2624232126242321, []),
    ([2, 20], 0x2624232126242321, []),
    ([2, 28], 0x2624232126242321, []),
    ([2, 8], 0x2a2823212a282321, []),
    ([2, 24], 0x2a2823212a282321, []),
    ([2, 16], 0x3230232132302321, []),
    ([2, 4, 8], 0x2f2d2a282f2d2a2826242321262423212f2d2a282f2d2a2826242321262423212f2d2a282f2d2a2826242321262423212f2d2a282f2d2a282624232126242321, []),
    ([2, 4, 24], 0x2f2d2a282f2d2a2826242321262423212f2d2a282f2d2a2826242321262423212f2d2a282f2d2a2826242321262423212f2d2a282f2d2a282624232126242321, []),
    ([2, 20, 8], 0x2f2d2a282f2d2a2826242321262423212f2d2a282f2d2a2826242321262423212f2d2a282f2d2a2826242321262423212f2d2a282f2d2a282624232126242321, []),
    ([2, 20, 24], 0x2f2d2a282f2d2a2826242321262423212f2d2a282f2d2a2826242321262423212f2d2a282f2d2a2826242321262423212f2d2a282f2d2a282624232126242321, []),
    ([2, 4, 16], 0x37353230373532302624232126242321373532303735323026242321262423213735323037353230262423212624232137353230373532302624232126242321, []),
    ([2, 12, 16], 0x37353230373532302624232126242321373532303735323026242321262423213735323037353230262423212624232137353230373532302624232126242321, []),
    ([2, 8, 16], 0x3b3932303b3932302a2823212a2823213b3932303b3932302a2823212a2823213b3932303b3932302a2823212a2823213b3932303b3932302a2823212a282321, [])
  ],
  [
    ([3], 0x2524, []),
    ([3, 4], 0x2524292825242928, []),
    ([3, 12], 0x25242d2c25242d2c, []),
    ([3, 20], 0x2524292825242928, []),
    ([3, 28], 0x25242d2c25242d2c, []),
    ([3, 8], 0x2928252429282524, []),
    ([3, 24], 0x2928252429282524, []),
    ([3, 16], 0x3130252431302524, []),
    ([3, 4, 8], 0x2d2c29282d2c292825243130252431302d2c29282d2c292825243130252431302d2c29282d2c292825243130252431302d2c29282d2c29282524313025243130, []),
    ([3, 4, 24], 0x2d2c29282d2c292825243938252439382d2c29282d2c292825243938252439382d2c29282d2c292825243938252439382d2c29282d2c29282524393825243938, []),
    ([3, 20, 8], 0x2d2c29282d2c292825243534252435342d2c29282d2c292825243534252435342d2c29282d2c292825243534252435342d2c29282d2c29282524353425243534, []),
    ([3, 20, 24], 0x2d2c29282d2c292825243d3c25243d3c2d2c29282d2c292825243d3c25243d3c2d2c29282d2c292825243d3c25243d3c2d2c29282d2c292825243d3c25243d3c, []),
    ([3, 4, 16], 0x35343130353431302524292825242928353431303534313025242928252429283534313035343130252429282524292835343130353431302524292825242928, []),
    ([3, 12, 16], 0x353431303534313025242d2c25242d2c353431303534313025242d2c25242d2c353431303534313025242d2c25242d2c353431303534313025242d2c25242d2c, []),
    ([3, 8, 16], 0x39383130393831302928252429282524393831303938313029282524292825243938313039383130292825242928252439383130393831302928252429282524, [])
  ],
  [
    ([4], 0x2521, []),
    ([4, 8], 0x2c2825212c282521, []),
    ([4, 24], 0x2c2825212c282521, []),
    ([4, 16], 0x3430252134302521, []),
    ([4, 8, 16], 0x3d3934303d3934302c2825212c2825213d3934303d3934302c2825212c2825213d3934303d3934302c2825212c2825213d3934303d3934302c2825212c282521, [])
  ],
  [
    ([5], 0x2322, []),
    ([5, 2], 0x2322292823222928, []),
    ([5, 6], 0x2322262723222627, []),
    ([5, 10], 0x23222b2a23222b2a, []),
    ([5, 14], 0x2322262723222627, []),
    ([5, 18], 0x2322292823222928, []),
    ([5, 22], 0x2322262723222627, []),
    ([5, 26], 0x23222b2a23222b2a, []),
    ([5, 30], 0x2322262723222627, []),
    ([5, 8], 0x2928232229282322, []),
    ([5, 24], 0x2928232229282322, []),
    ([5, 16], 0x3130232231302322, []),
    ([5, 2, 8], 0x2b2a29282b2a292823223130232231302b2a29282b2a292823223130232231302b2a29282b2a292823223130232231302b2a29282b2a29282322313023223130, []),
    ([5, 2, 24], 0x2b2a29282b2a292823223938232239382b2a29282b2a292823223938232239382b2a29282b2a292823223938232239382b2a29282b2a29282322393823223938, []),
    ([5, 6, 8], 0x2b2a29282b2a292823222627232226272b2a29282b2a292823222627232226272b2a29282b2a292823222627232226272b2a29282b2a29282322262723222627, []),
    ([5, 6, 24], 0x2b2a29282b2a292823222627232226272b2a29282b2a292823222627232226272b2a29282b2a292823222627232226272b2a29282b2a29282322262723222627, []),
    ([5, 18, 8], 0x2b2a29282b2a292823223332232233322b2a29282b2a292823223332232233322b2a29282b2a292823223332232233322b2a29282b2a29282322333223223332, []),
    ([5, 18, 24], 0x2b2a29282b2a292823223b3a23223b3a2b2a29282b2a292823223b3a23223b3a2b2a29282b2a292823223b3a23223b3a2b2a29282b2a292823223b3a23223b3a, []),
    ([5, 22, 8], 0x2b2a29282b2a292823222627232226272b2a29282b2a292823222627232226272b2a29282b2a292823222627232226272b2a29282b2a29282322262723222627, []),
    ([5, 22, 24], 0x2b2a29282b2a292823222627232226272b2a29282b2a292823222627232226272b2a29282b2a292823222627232226272b2a29282b2a29282322262723222627, []),
    ([5, 2, 16], 0x33323130333231302322292823222928333231303332313023222928232229283332313033323130232229282322292833323130333231302322292823222928, []),
    ([5, 6, 16], 0x33323130333231302322262723222627333231303332313023222627232226273332313033323130232226272322262733323130333231302322262723222627, []),
    ([5, 10, 16], 0x333231303332313023222b2a23222b2a333231303332313023222b2a23222b2a333231303332313023222b2a23222b2a333231303332313023222b2a23222b2a, []),
    ([5, 14, 16], 0x33323130333231302322262723222627333231303332313023222627232226273332313033323130232226272322262733323130333231302322262723222627, []),
    ([5, 8, 16], 0x39383130393831302928232229282322393831303938313029282322292823223938313039383130292823222928232239383130393831302928232229282322, [])
  ],
  [
    ([6], 0x2321, []),
    ([6, 8], 0x2a2823212a282321, []),
    ([6, 24], 0x2a2823212a282321, []),
    ([6, 16], 0x3230232132302321, []),
    ([6, 8, 16], 0x3a3832303a3832302a2823212a2823213a3832303a3832302a2823212a2823213a3832303a3832302a2823212a2823213a3832303a3832302a2823212a282321, [])
  ],
  [
    ([7], 0x2928, []),
    ([7, 8], 0x2928313029283130, []),
    ([7, 24], 0x29284b4b29284343, []),
    ([7, 16], 0x3130292831302928, []),
    ([7, 8, 16], 0xc3c33130cbcb3130292858582928505049493130414131302928dbdb2928d3d3d3d33130dbdb3130292858582928505049493130414131302928cbcb2928c3c3, [])
  ],
  [
    ([8], 0x2921, []),
    ([8, 16], 0x3830292138302921, [])
  ],
  [
    ([9], 0x2322, []),
    ([9, 2], 0x2322252423222524, []),
    ([9, 6], 0x2322272623222726, []),
    ([9, 10], 0x2322252423222524, []),
    ([9, 14], 0x2322272623222726, []),
    ([9, 18], 0x2322252423222524, []),
    ([9, 22], 0x2322272623222726, []),
    ([9, 26], 0x2322252423222524, []),
    ([9, 30], 0x2322272623222726, []),
    ([9, 4], 0x2524232225242322, []),
    ([9, 12], 0x2524232225242322, []),
    ([9, 20], 0x2524232225242322, []),
    ([9, 28], 0x2524232225242322, []),
    ([9, 16], 0x3130232231302322, []),
    ([9, 2, 4], 0x27262524272625242322313023223130272625242726252423223130232231302726252427262524232231302322313027262524272625242322313023223130, []),
    ([9, 2, 12], 0x272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d, []),
    ([9, 2, 20], 0x27262524272625242322353423223534272625242726252423223534232235342726252427262524232235342322353427262524272625242322353423223534, []),
    ([9, 2, 28], 0x272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d, []),
    ([9, 10, 4], 0x272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b, []),
    ([9, 10, 12], 0x272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f, []),
    ([9, 10, 20], 0x272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b, []),
    ([9, 10, 28], 0x272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f, []),
    ([9, 18, 4], 0x27262524272625242322333223223332272625242726252423223332232233322726252427262524232233322322333227262524272625242322333223223332, []),
    ([9, 18, 12], 0x272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d, []),
    ([9, 18, 20], 0x27262524272625242322373623223736272625242726252423223736232237362726252427262524232237362322373627262524272625242322373623223736, []),
    ([9, 18, 28], 0x272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d272625242726252423222c2d23222c2d, []),
    ([9, 26, 4], 0x272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b, []),
    ([9, 26, 12], 0x272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f, []),
    ([9, 26, 20], 0x272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b272625242726252423222a2b23222a2b, []),
    ([9, 26, 28], 0x272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f272625242726252423222e2f23222e2f, []),
    ([9, 2, 16], 0x33323130333231302322252423222524333231303332313023222524232225243332313033323130232225242322252433323130333231302322252423222524, []),
    ([9, 6, 16], 0x33323130333231302322272623222726333231303332313023222726232227263332313033323130232227262322272633323130333231302322272623222726, []),
    ([9, 10, 16], 0x33323130333231302322252423222524333231303332313023222524232225243332313033323130232225242322252433323130333231302322252423222524, []),
    ([9, 14, 16], 0x33323130333231302322272623222726333231303332313023222726232227263332313033323130232227262322272633323130333231302322272623222726, []),
    ([9, 4, 16], 0x35343130353431302524232225242322353431303534313025242322252423223534313035343130252423222524232235343130353431302524232225242322, []),
    ([9, 12, 16], 0x35343130353431302524232225242322353431303534313025242322252423223534313035343130252423222524232235343130353431302524232225242322, [])
  ],
  [
    ([10], 0x2321, []),
    ([10, 4], 0x2624232126242321, []),
    ([10, 12], 0x2624232126242321, []),
    ([10, 20], 0x2624232126242321, []),
    ([10, 28], 0x2624232126242321, []),
    ([10, 16], 0x3230232132302321, []),
    ([10, 4, 16], 0x36343230363432302624232126242321363432303634323026242321262423213634323036343230262423212624232136343230363432302624232126242321, []),
    ([10, 12, 16], 0x36343230363432302624232126242321363432303634323026242321262423213634323036343230262423212624232136343230363432302624232126242321, [])
  ],
  [
    ([11], 0x2524, []),
    ([11, 4], 0x2524313025243130, []),
    ([11, 12], 0x25242c2d25242c2d, []),
    ([11, 20], 0x2524474725244343, []),
    ([11, 28], 0x25242c2d25242c2d, []),
    ([11, 16], 0x3130252431302524, []),
    ([11, 4, 16], 0xc3c33130c7c73130252454542524505045453130414131302524d7d72524d3d3d3d33130d7d73130252454542524505045453130414131302524c7c72524c3c3, []),
    ([11, 12, 16], 0x383931303839313025242c2d25242c2d383931303839313025242c2d25242c2d383931303839313025242c2d25242c2d383931303839313025242c2d25242c2d, [])
  ],
  [
    ([12], 0x2521, []),
    ([12, 16], 0x3430252134302521, [])
  ],
  [
    ([13], 0x2322, []),
    ([13, 2], 0x2322313023223130, []),
    ([13, 6], 0x2322262723222627, []),
    ([13, 10], 0x23222a2b23222a2b, []),
    ([13, 14], 0x2322262723222627, []),
    ([13, 18], 0x2322474723224545, []),
    ([13, 22], 0x2322262723222627, []),
    ([13, 26], 0x23222a2b23222a2b, []),
    ([13, 30], 0x2322262723222627, []),
    ([13, 16], 0x3130232231302322, []),
    ([13, 2, 16], 0xc5c53130c7c73130232252522322505043433130414131302322d7d72322d5d5d5d53130d7d73130232252522322505043433130414131302322c7c72322c5c5, []),
    ([13, 6, 16], 0x34353130343531302322262723222627343531303435313023222627232226273435313034353130232226272322262734353130343531302322262723222627, []),
    ([13, 10, 16], 0x383931303839313023222a2b23222a2b383931303839313023222a2b23222a2b383931303839313023222a2b23222a2b383931303839313023222a2b23222a2b, []),
    ([13, 14, 16], 0x34353130343531302322262723222627343531303435313023222627232226273435313034353130232226272322262734353130343531302322262723222627, [])
  ],
  [
    ([14], 0x2321, []),
    ([14, 16], 0x3230232132302321, [])
  ],
  [
    ([15], 0x3130, []),
    ([15, 16], 0x3130000031300000, [(0, [32, 35, 37, 38, 41, 42, 44, 47]), (1, [33, 34, 36, 39, 40, 43, 45, 46]), (4, [32, 35, 37, 38, 41, 42, 44, 47]), (5, [33, 34, 36, 39, 40, 43, 45, 46])])
  ],
  [
    ([16], 0x3121, [])
  ],
  [
    ([17], 0x2322, []),
    ([17, 2], 0x2322252423222524, []),
    ([17, 6], 0x2322272623222726, []),
    ([17, 10], 0x2322252423222524, []),
    ([17, 14], 0x2322272623222726, []),
    ([17, 18], 0x2322252423222524, []),
    ([17, 22], 0x2322272623222726, []),
    ([17, 26], 0x2322252423222524, []),
    ([17, 30], 0x2322272623222726, []),
    ([17, 4], 0x2524232225242322, []),
    ([17, 12], 0x2524232225242322, []),
    ([17, 20], 0x2524232225242322, []),
    ([17, 28], 0x2524232225242322, []),
    ([17, 8], 0x2928232229282322, []),
    ([17, 24], 0x2928232229282322, []),
    ([17, 2, 4], 0x27262524272625242322292823222928272625242726252423222928232229282726252427262524232229282322292827262524272625242322292823222928, []),
    ([17, 2, 12], 0x272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c, []),
    ([17, 2, 20], 0x27262524272625242322292823222928272625242726252423222928232229282726252427262524232229282322292827262524272625242322292823222928, []),
    ([17, 2, 28], 0x272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c, []),
    ([17, 10, 4], 0x272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a, []),
    ([17, 10, 12], 0x272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e, []),
    ([17, 10, 20], 0x272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a, []),
    ([17, 10, 28], 0x272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e, []),
    ([17, 18, 4], 0x27262524272625242322292823222928272625242726252423222928232229282726252427262524232229282322292827262524272625242322292823222928, []),
    ([17, 18, 12], 0x272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c, []),
    ([17, 18, 20], 0x27262524272625242322292823222928272625242726252423222928232229282726252427262524232229282322292827262524272625242322292823222928, []),
    ([17, 18, 28], 0x272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c272625242726252423222d2c23222d2c, []),
    ([17, 26, 4], 0x272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a, []),
    ([17, 26, 12], 0x272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e, []),
    ([17, 26, 20], 0x272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a272625242726252423222b2a23222b2a, []),
    ([17, 26, 28], 0x272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e272625242726252423222f2e23222f2e, []),
    ([17, 2, 8], 0x2b2a29282b2a292823222524232225242b2a29282b2a292823222524232225242b2a29282b2a292823222524232225242b2a29282b2a29282322252423222524, []),
    ([17, 2, 24], 0x2b2a29282b2a292823222524232225242b2a29282b2a292823222524232225242b2a29282b2a292823222524232225242b2a29282b2a29282322252423222524, []),
    ([17, 6, 8], 0x2b2a29282b2a292823222726232227262b2a29282b2a292823222726232227262b2a29282b2a292823222726232227262b2a29282b2a29282322272623222726, []),
    ([17, 6, 24], 0x2b2a29282b2a292823222726232227262b2a29282b2a292823222726232227262b2a29282b2a292823222726232227262b2a29282b2a29282322272623222726, []),
    ([17, 18, 8], 0x2b2a29282b2a292823222524232225242b2a29282b2a292823222524232225242b2a29282b2a292823222524232225242b2a29282b2a29282322252423222524, []),
    ([17, 18, 24], 0x2b2a29282b2a292823222524232225242b2a29282b2a292823222524232225242b2a29282b2a292823222524232225242b2a29282b2a29282322252423222524, []),
    ([17, 22, 8], 0x2b2a29282b2a292823222726232227262b2a29282b2a292823222726232227262b2a29282b2a292823222726232227262b2a29282b2a29282322272623222726, []),
    ([17, 22, 24], 0x2b2a29282b2a292823222726232227262b2a29282b2a292823222726232227262b2a29282b2a292823222726232227262b2a29282b2a29282322272623222726, []),
    ([17, 4, 8], 0x2d2c29282d2c292825242322252423222d2c29282d2c292825242322252423222d2c29282d2c292825242322252423222d2c29282d2c29282524232225242322, []),
    ([17, 4, 24], 0x2d2c29282d2c292825242322252423222d2c29282d2c292825242322252423222d2c29282d2c292825242322252423222d2c29282d2c29282524232225242322, []),
    ([17, 20, 8], 0x2d2c29282d2c292825242322252423222d2c29282d2c292825242322252423222d2c29282d2c292825242322252423222d2c29282d2c29282524232225242322, []),
    ([17, 20, 24], 0x2d2c29282d2c292825242322252423222d2c29282d2c292825242322252423222d2c29282d2c292825242322252423222d2c29282d2c29282524232225242322, [])
  ],
  [
    ([18], 0x2321, []),
    ([18, 4], 0x2624232126242321, []),
    ([18, 12], 0x2624232126242321, []),
    ([18, 20], 0x2624232126242321, []),
    ([18, 28], 0x2624232126242321, []),
    ([18, 8], 0x2a2823212a282321, []),
    ([18, 24], 0x2a2823212a282321, []),
    ([18, 4, 8], 0x2e2c2a282e2c2a2826242321262423212e2c2a282e2c2a2826242321262423212e2c2a282e2c2a2826242321262423212e2c2a282e2c2a282624232126242321, []),
    ([18, 4, 24], 0x2e2c2a282e2c2a2826242321262423212e2c2a282e2c2a2826242321262423212e2c2a282e2c2a2826242321262423212e2c2a282e2c2a282624232126242321, []),
    ([18, 20, 8], 0x2e2c2a282e2c2a2826242321262423212e2c2a282e2c2a2826242321262423212e2c2a282e2c2a2826242321262423212e2c2a282e2c2a282624232126242321, []),
    ([18, 20, 24], 0x2e2c2a282e2c2a2826242321262423212e2c2a282e2c2a2826242321262423212e2c2a282e2c2a2826242321262423212e2c2a282e2c2a282624232126242321, [])
  ],
  [
    ([19], 0x2524, []),
    ([19, 4], 0x2524292825242928, []),
    ([19, 12], 0x2524474725244343, []),
    ([19, 20], 0x2524292825242928, []),
    ([19, 28], 0x2524343525243435, []),
    ([19, 8], 0x2928252429282524, []),
    ([19, 24], 0x2928252429282524, []),
    ([19, 4, 8], 0xc3c32928c7c7292825244c4c2524484845452928414129282524cfcf2524cbcbcbcb2928cfcf292825244c4c2524484845452928414129282524c7c72524c3c3, []),
    ([19, 4, 24], 0x34352928343529282524383925243839343529283435292825243839252438393435292834352928252438392524383934352928343529282524383925243839, []),
    ([19, 20, 8], 0x38392928383929282524343525243435383929283839292825243435252434353839292838392928252434352524343538392928383929282524343525243435, []),
    ([19, 20, 24], 0x4d4d29284949292825244c4c25244848454529284141292825244747252443434d4d29284949292825244c4c2524484845452928414129282524474725244343, [])
  ],
  [
    ([20], 0x2521, []),
    ([20, 8], 0x2c2825212c282521, []),
    ([20, 24], 0x2c2825212c282521, [])
  ],
  [
    ([21], 0x2322, []),
    ([21, 2], 0x2322292823222928, []),
    ([21, 6], 0x2322262723222627, []),
    ([21, 10], 0x2322474723224545, []),
    ([21, 14], 0x2322262723222627, []),
    ([21, 18], 0x2322292823222928, []),
    ([21, 22], 0x2322262723222627, []),
    ([21, 26], 0x2322323323223233, []),
    ([21, 30], 0x2322262723222627, []),
    ([21, 8], 0x2928232229282322, []),
    ([21, 24], 0x2928232229282322, []),
    ([21, 2, 8], 0xc5c52928c7c7292823224a4a2322484843432928414129282322cfcf2322cdcdcdcd2928cfcf292823224a4a2322484843432928414129282322c7c72322c5c5, []),
    ([21, 2, 24], 0x32332928323329282322383923223839323329283233292823223839232238393233292832332928232238392322383932332928323329282322383923223839, []),
    ([21, 6, 8], 0x2c2d29282c2d292823222627232226272c2d29282c2d292823222627232226272c2d29282c2d292823222627232226272c2d29282c2d29282322262723222627, []),
    ([21, 6, 24], 0x2c2d29282c2d292823222627232226272c2d29282c2d292823222627232226272c2d29282c2d292823222627232226272c2d29282c2d29282322262723222627, []),
    ([21, 18, 8], 0x38392928383929282322323323223233383929283839292823223233232232333839292838392928232232332322323338392928383929282322323323223233, []),
    ([21, 18, 24], 0x4b4b29284949292823224a4a23224848434329284141292823224747232245454b4b29284949292823224a4a2322484843432928414129282322474723224545, []),
    ([21, 22, 8], 0x2c2d29282c2d292823222627232226272c2d29282c2d292823222627232226272c2d29282c2d292823222627232226272c2d29282c2d29282322262723222627, []),
    ([21, 22, 24], 0x2c2d29282c2d292823222627232226272c2d29282c2d292823222627232226272c2d29282c2d292823222627232226272c2d29282c2d29282322262723222627, [])
  ],
  [
    ([22], 0x2321, []),
    ([22, 8], 0x2a2823212a282321, []),
    ([22, 24], 0x2a2823212a282321, [])
  ],
  [
    ([23], 0x2928, []),
    ([23, 8], 0x2928000029280000, [(0, [32, 35, 37, 38, 49, 50, 52, 55]), (1, [33, 34, 36, 39, 48, 51, 53, 54]), (4, [32, 35, 37, 38, 49, 50, 52, 55]), (5, [33, 34, 36, 39, 48, 51, 53, 54])]),
    ([23, 24], 0x2928383929283839, [])
  ],
  [
    ([24], 0x2921, [])
  ],
  [
    ([25], 0x2322, []),
    ([25, 2], 0x2322252423222524, []),
    ([25, 6], 0x23224b4b23224949, []),
    ([25, 10], 0x2322252423222524, []),
    ([25, 14], 0x23222a2b23222a2b, []),
    ([25, 18], 0x2322252423222524, []),
    ([25, 22], 0x2322323323223233, []),
    ([25, 26], 0x2322252423222524, []),
    ([25, 30], 0x23222a2b23222a2b, []),
    ([25, 4], 0x2524232225242322, []),
    ([25, 12], 0x2524232225242322, []),
    ([25, 20], 0x2524232225242322, []),
    ([25, 28], 0x2524232225242322, []),
    ([25, 2, 4], 0xc9c92524cbcb2524232246462322444443432524414125242322cfcf2322cdcdcdcd2524cfcf2524232246462322444443432524414125242322cbcb2322c9c9, []),
    ([25, 2, 12], 0x2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d, []),
    ([25, 2, 20], 0x32332524323325242322343523223435323325243233252423223435232234353233252432332524232234352322343532332524323325242322343523223435, []),
    ([25, 2, 28], 0x2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d, []),
    ([25, 10, 4], 0x2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b, []),
    ([25, 10, 12], 0x47472524454525242322464623224444434325244141252423224d4d23224f4f47472524454525242322464623224444434325244141252423224d4d23224f4f, []),
    ([25, 10, 20], 0x2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b, []),
    ([25, 10, 28], 0x32332524323325242322343523223435323325243233252423223435232234353233252432332524232234352322343532332524323325242322343523223435, []),
    ([25, 18, 4], 0x34352524343525242322323323223233343525243435252423223233232232333435252434352524232232332322323334352524343525242322323323223233, []),
    ([25, 18, 12], 0x2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d, []),
    ([25, 18, 20], 0x47472524454525242322464623224444434325244141252423224b4b2322494947472524454525242322464623224444434325244141252423224b4b23224949, []),
    ([25, 18, 28], 0x2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d2a2b25242a2b252423222c2d23222c2d, []),
    ([25, 26, 4], 0x2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b, []),
    ([25, 26, 12], 0x34352524343525242322323323223233343525243435252423223233232232333435252434352524232232332322323334352524343525242322323323223233, []),
    ([25, 26, 20], 0x2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b2c2d25242c2d252423222a2b23222a2b, []),
    ([25, 26, 28], 0x6f6e25246d6c25242322464623224444434325244141252423226c6d23226e6f6f6e25246d6c25242322464623224444434325244141252423226c6d23226e6f, [])
  ],
  [
    ([26], 0x2321, []),
    ([26, 4], 0x2624232126242321, []),
    ([26, 12], 0x2624232126242321, []),
    ([26, 20], 0x2624232126242321, []),
    ([26, 28], 0x2624232126242321, [])
  ],
  [
    ([27], 0x2524, []),
    ([27, 4], 0x2524000025240000, [(0, [32, 35, 41, 42, 49, 50, 56, 59]), (1, [33, 34, 40, 43, 48, 51, 57, 58]), (4, [32, 35, 41, 42, 49, 50, 56, 59]), (5, [33, 34, 40, 43, 48, 51, 57, 58])]),
    ([27, 12], 0x25242c2d25242c2d, []),
    ([27, 20], 0x2524343525243435, []),
    ([27, 28], 0x25242c2d25242c2d, [])
  ],
  [
    ([28], 0x2521, [])
  ],
  [
    ([29], 0x2322, []),
    ([29, 2], 0x2322000023220000, [(0, [32, 37, 41, 44, 49, 52, 56, 61]), (1, [33, 36, 40, 45, 48, 53, 57, 60]), (4, [32, 37, 41, 44, 49, 52, 56, 61]), (5, [33, 36, 40, 45, 48, 53, 57, 60])]),
    ([29, 6], 0x2322262723222627, []),
    ([29, 10], 0x23222a2b23222a2b, []),
    ([29, 14], 0x2322262723222627, []),
    ([29, 18], 0x2322323323223233, []),
    ([29, 22], 0x2322262723222627, []),
    ([29, 26], 0x23222a2b23222a2b, []),
    ([29, 30], 0x2322262723222627, [])
  ],
  [
    ([30], 0x2321, [])
  ],
  [
    ([31], 0x0, [])
  ]
]

private def inTable (dirs : List ℕ) : Bool :=
  (blockTable.getD (dirs.headD 0) []).any fun block => block.1 == dirs

private def normalizeCheck (raw : List ℕ) : Bool :=
  let canonical := reduceRows raw
  dependentRows raw || (canonical.length == raw.length && inTable canonical &&
    (spanWords raw).all (spanWords canonical).contains &&
    (spanWords canonical).all (spanWords raw).contains)

private theorem mem_spanWords (dirs : List ℕ) (word : ℕ) (hword : word ∈ spanWords dirs) :
    point word ∈ LinearMap.range (expand fun j => point (dirs.get j)) := by
  obtain ⟨coeffs, _, rfl⟩ := List.mem_map.mp hword
  exact ⟨point coeffs, (point_expandWord _ _).symm⟩

private theorem range_le_of_check (left right : List ℕ)
    (h : (spanWords left).all (spanWords right).contains = true) :
    LinearMap.range (expand fun j => point (left.get j)) ≤
      LinearMap.range (expand fun j => point (right.get j)) := by
  rintro x ⟨t, rfl⟩
  obtain ⟨coeffs, rfl⟩ := packBits t
  rw [← point_expandWord]
  apply mem_spanWords
  apply List.contains_iff_mem.mp
  exact List.all_eq_true.mp h _ (List.mem_map.mpr ⟨coeffs.val, List.mem_range.mpr coeffs.isLt, rfl⟩)

private theorem inj_not_dependent (dirs : List ℕ)
    (hinj : Function.Injective (expand fun j => point (dirs.get j))) : dependentRows dirs = false := by
  cases heq : dependentRows dirs
  · rfl
  · obtain ⟨coeffs, hlt, hcoeffs⟩ := List.any_eq_true.mp heq
    obtain ⟨hnonzero, hz⟩ := Bool.and_eq_true_iff.mp hcoeffs
    have htz : (point (n := dirs.length) coeffs) = 0 := by
      apply hinj
      rw [← point_expandWord, beq_iff_eq.mp hz, point_zero, map_zero]
    have hbound := List.mem_range.mp hlt
    have hbit (index : ℕ) : coeffs.testBit index = (0 : ℕ).testBit index := by
      by_cases hi : index < dirs.length
      · have hp := congrFun htz ⟨index, hi⟩
        change (if coeffs.testBit index then (1 : ZMod 2) else 0) = 0 at hp
        cases hh : coeffs.testBit index <;> simp_all
      · rw [Nat.testBit_eq_false_of_lt (hbound.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
        exact (Nat.zero_testBit index).symm
    have heqz := Nat.eq_of_testBit_eq hbit
    simp [heqz] at hnonzero

private def regularCheck (dirs : List ℕ) (code label : ℕ) : Bool :=
  let shift := expandWord (label / 32) dirs
  let mask := label % 32
  compatible dirs code label && kindCode shift mask < 9 && popFive (mask &&& (31 ^^^ shift)) != 0

private def phaseTwo (code high delta : ℕ) : ℕ :=
  ((if delta.testBit 0 then code % 2 + 2 * (high % 2) else 0) +
    (if delta.testBit 1 then code / 4 % 2 + 2 * (high / 2 % 2) else 0) +
    (if delta.testBit 0 && delta.testBit 1 then 2 * (code / 2 % 2) else 0)) % 4

private def signCheck (dirs : List ℕ) (code label base high : ℕ) : Bool :=
  let shift := expandWord (label / 32) dirs
  let mask := label % 32
  (label / 32 < 4) && compatible dirs code label && kindCode shift mask < 9 &&
    (popFive (mask &&& (31 ^^^ shift)) != 0 ||
      (2 + phaseTwo code high (label / 32) + 2 * parity (mask &&& base)) % 4 ==
        popFive (shift &&& mask) % 4)

private def verifyBlock (block : Block) : Bool :=
  let (dirs, data, exceptions) := block
  if dirs == [] || dirs == [31] then true else
  (List.range (2 ^ slots dirs.length)).all fun code =>
    if regularCheck dirs code (data >>> (8 * code) &&& 255) then true else
      dirs.length == 2 &&
        (List.range 32).all fun base => (List.range 4).all fun high =>
          ((exceptions.lookup code).getD []).any fun label => signCheck dirs code label base high

private def cartesian {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | choices :: rest => choices.flatMap fun choice => (cartesian rest).map (choice :: ·)

private theorem mem_cartesian_ofFn {α : Type} {dim : ℕ} (choices : Fin dim → List α)
    (values : Fin dim → α) (hm : ∀ j, values j ∈ choices j) :
    List.ofFn values ∈ cartesian (List.ofFn choices) := by
  induction dim with
  | zero => simp [cartesian]
  | succ dim ih =>
    rw [List.ofFn_succ, List.ofFn_succ, cartesian]
    exact List.mem_flatMap.mpr ⟨values 0, hm 0,
      List.mem_map.mpr ⟨_, ih (fun j => choices j.succ) (fun j => values j.succ)
        (fun j => hm j.succ), rfl⟩⟩

private def columnChoices (pivots : List (Fin 5)) (col : Fin 5) : List ℕ :=
  if pivots.contains col then [2 ^ pivots.idxOf col] else List.range (2 ^ pivots.length)

private def transposeWord (words : List ℕ) (row : ℕ) : ℕ :=
  xorSum 5 fun col => selectWord (words.getD col.val 0) row (2 ^ col.val)

private theorem point_transposeWord (words : List ℕ) (row : ℕ) (col : Fin 5) :
    point (transposeWord words row) col = bitValue ((words.getD col.val 0).testBit row) := by
  simp [transposeWord, point_xorSum, point_selectWord, point_power, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, unitBit, Pi.single_apply, mul_ite]

private def normalizeVariants (pivots : List (Fin 5)) : Bool :=
  (cartesian (List.ofFn (columnChoices pivots))).all fun words =>
    normalizeCheck (List.ofFn fun row : Fin pivots.length => transposeWord words row.val)

private theorem normalize_variants_zero : normalizeVariants [] = true := by decide +kernel

private theorem normalize_variants_one (first : Fin 5) : normalizeVariants [first] = true := by
  decide +revert +kernel

private theorem normalize_variants_two (first second : Fin 5) (h : first < second) :
    normalizeVariants [first, second] = true := by
  fin_cases first <;> decide +revert +kernel

private theorem normalize_variants_three (first second third : Fin 5) (h : first < second ∧ second < third) :
    normalizeVariants [first, second, third] = true := by
  fin_cases first <;> fin_cases second <;> decide +revert +kernel

private theorem normalize_all (dim : Fin 4) (pivot : Fin dim.val → Fin 5) (hm : StrictMono pivot) :
    normalizeVariants (List.ofFn pivot) = true := by
  fin_cases dim
  · simpa only [List.ofFn_zero] using normalize_variants_zero
  · simpa only [List.ofFn_succ, List.ofFn_zero] using normalize_variants_one (pivot 0)
  · simpa only [List.ofFn_succ, List.ofFn_zero] using normalize_variants_two (pivot 0)
      (pivot (0 : Fin 1).succ) (hm (by decide))
  · simpa only [List.ofFn_succ, List.ofFn_zero] using normalize_variants_three (pivot 0)
      (pivot (0 : Fin 2).succ) (pivot (0 : Fin 1).succ.succ) ⟨hm (by decide), hm (by decide)⟩

private theorem blocks_checked (head : Fin 32) :
    ((blockTable.getD head.val []).all verifyBlock) = true := by
  fin_cases head <;> decide +kernel

private theorem block_of_table (dirs : List ℕ) (htable : inTable dirs = true) :
    ∃ data exceptions, verifyBlock (dirs, data, exceptions) = true := by
  obtain ⟨⟨rows, data, exceptions⟩, hmem, heq⟩ := List.any_eq_true.mp htable
  change (rows == dirs) = true at heq
  have he := beq_iff_eq.mp heq
  subst rows
  have hhead : dirs.headD 0 < 32 := by
    by_contra hh
    have hlength : blockTable.length = 32 := by decide
    have hs : (blockTable.getD (dirs.headD 0) []) = [] :=
      List.getD_eq_default blockTable [] (hlength ▸ Nat.le_of_not_gt hh)
    exact List.not_mem_nil (hs ▸ hmem)
  exact ⟨data, exceptions, List.all_eq_true.mp (blocks_checked ⟨_, hhead⟩) _ hmem⟩

private theorem expand_cast {left right : ℕ} (hlen : left = right) (dirs : Fin right → Bits 5) :
    LinearMap.range (expand fun j : Fin left => dirs (Fin.cast hlen j)) = LinearMap.range (expand dirs) ∧
    (Function.Injective (expand dirs) → Function.Injective (expand fun j : Fin left => dirs (Fin.cast hlen j))) := by
  subst right
  exact ⟨rfl, id⟩

private theorem normalize_chart (dim : Fin 4) (pivot : Fin dim.val → Fin 5)
    (dirs : Fin dim.val → Bits 5) (hpivot : StrictMono pivot)
    (hdirs : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0)
    (hinj : Function.Injective (expand dirs)) :
    ∃ words : List ℕ, words.length = dim.val ∧ inTable words = true ∧
      LinearMap.range (expand dirs) = LinearMap.range (expand fun j => point (words.get j)) := by
  classical
  choose free hfree using fun col : Fin 5 => packBits (fun j => dirs j col)
  let pivots := List.ofFn pivot
  let col (pos : Fin 5) : ℕ :=
    if pivots.contains pos then 2 ^ pivots.idxOf pos else (free pos).val
  have hpivlen : pivots.length = dim.val := List.length_ofFn
  have hcol_mem (pos : Fin 5) : col pos ∈ columnChoices pivots pos := by
    unfold col columnChoices
    split
    · simp
    · exact List.mem_range.mpr (by rw [hpivlen]; exact (free pos).isLt)
  have hcol (pos : Fin 5) (j : Fin dim.val) : point (col pos) j = dirs j pos := by
    unfold col
    split
    · rename_i hh
      have hmem := List.contains_iff_mem.mp hh
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hmem
      have hnd := List.nodup_ofFn_ofInjective hpivot.injective
      have hidx : pivots.idxOf (pivot k) = k.val := by
        have hk : k.val < pivots.length := by rw [hpivlen]; exact k.isLt
        have heq : pivots[k.val] = pivot k := List.getElem_ofFn hk
        rw [← heq]
        exact hnd.idxOf_getElem k.val hk
      rw [hidx, point_power, hdirs, unitBit, Pi.single_apply]
    · exact congrFun (hfree pos) j
  let columns := List.ofFn col
  let raw := List.ofFn fun j : Fin pivots.length => transposeWord columns j.val
  have hlen : raw.length = dim.val := List.length_ofFn.trans hpivlen
  have hget (j : Fin raw.length) : point (raw.get j) = dirs (Fin.cast hlen j) := by
    rw [List.get_eq_getElem]
    dsimp only [raw]
    rw [List.getElem_ofFn]
    funext pos
    rw [point_transposeWord]
    have hread : columns.getD pos.val 0 = col pos := by
      rw [List.getD_eq_getElem columns 0 (by simp [columns])]
      exact List.getElem_ofFn _
    rw [hread]
    exact hcol pos (Fin.cast hlen j)
  have hrange : LinearMap.range (expand fun j => point (raw.get j)) = LinearMap.range (expand dirs) := by
    simp_rw [hget]
    exact (expand_cast hlen dirs).1
  have hrawInj : Function.Injective (expand fun j => (point (raw.get j) : Bits 5)) := by
    simp_rw [hget]
    exact (expand_cast hlen dirs).2 hinj
  have hcheck : normalizeCheck raw = true :=
    List.all_eq_true.mp (normalize_all dim pivot hpivot) columns
      (mem_cartesian_ofFn (columnChoices pivots) col hcol_mem)
  simp only [normalizeCheck, inj_not_dependent raw hrawInj, Bool.false_or, Bool.and_eq_true_iff,
    beq_iff_eq] at hcheck
  obtain ⟨⟨⟨hsize, htable⟩, hforward⟩, hreverse⟩ := hcheck
  refine ⟨reduceRows raw, hsize.trans hlen, htable, ?_⟩
  rw [← hrange]
  exact le_antisymm (range_le_of_check _ _ hforward) (range_le_of_check _ _ hreverse)

private def lowTable : List ℕ := [
  0x198b098d3,
  0x690cb5bcd,
  0x688c75dce,
  0xa7b40612f,
  0x2bedc5048,
  0xe495b6da9,
  0xe51576baa,
  0x95d2ca9b4,
  0x2deec4844,
  0xe296b75a5,
  0xe316773a6,
  0x93d1cb1b8,
  0x2077e7e20,
  0xd0f07bd3e,
  0xd170bbb3d,
  0x9e48e87dc,
  0x6188f79dc,
  0xaeb08453d,
  0xaf304433e,
  0x5fb7d8020,
  0xec11f4fb8,
  0x9cd648da6,
  0x9d5688ba5,
  0xd22edb644,
  0xea12f57b4,
  0x9ad5495aa,
  0x9b55893a9,
  0xd42ddae48,
  0xd87439f2f,
  0x974c6a3ce,
  0x96ccaa5cd,
  0xe64b166d3
]

private def lowWitness (base : Fin 32) (other : Option (ZMod 4)) : ℕ :=
  match other with
  | none => base.val ^^^ 31
  | some angle => lowTable.getD base.val 0 >>> (9 * angle.val) &&& 511

private def lowKet (base : Bits 5) (other : Option (ZMod 4)) : Ket F 5 :=
  fun x => if x = base then 1 else if x = base + point 31 then (other.map phasePower).getD 0 else 0

private def lowKind (witness : ℕ) : Fin 7 := ⟨witness / 32 % 4, by omega⟩

private def lowOrbit (witness : ℕ) : Ket F 5 :=
  phasePower (witness / 128 : ℕ) •
    clifford 256 (Equiv.refl (Fin 5)) (point (witness % 32)) (anchor (lowKind witness))

private theorem lowWitness_checked (base : Fin 32) (other : Option (ZMod 4)) (x : Fin 32) :
    lowKet (point base.val) other (point x.val) = lowOrbit (lowWitness base other) (point x.val) := by
  fin_cases base <;> decide +revert +kernel

private theorem low_survivor (base : Bits 5) (other : Option (ZMod 4)) : lowKet base other ∈ survivors := by
  obtain ⟨baseWord, rfl⟩ := packBits base
  let witness := lowWitness baseWord other
  refine ⟨lowKind witness, Equiv.refl _, point (witness % 32),
    phasePower (witness / 128 : ℕ), phasePower_ne_zero _, ?_⟩
  funext x
  obtain ⟨word, rfl⟩ := packBits x
  exact lowWitness_checked baseWord other word

private theorem zero_rows_survive (u : Ket F 5) (base : Bits 5) (q : Bits 0 → ZMod 4)
    (hzero : q 0 = 0)
    (hon : ∀ t, u (base + expand (fun j => point (([] : List ℕ).get j)) t) = phasePower (q t))
    (hoff : ∀ x, (¬ ∃ t, x = base + expand (fun j => point (([] : List ℕ).get j)) t) → u x = 0) :
    u ∈ survivors := by
  convert low_survivor base none using 1
  funext x
  by_cases hx : x = base
  · subst x
    simpa [lowKet, hzero, phasePower] using hon 0
  · have h := hoff x (by
      rintro ⟨t, rfl⟩
      apply hx
      have ht : t = 0 := funext fun j => Fin.elim0 j
      rw [ht, map_zero, add_zero])
    rw [h]
    simp [lowKet, hx]

private theorem one_rows_survive (u : Ket F 5) (base : Bits 5) (q : Bits 1 → ZMod 4)
    (hzero : q 0 = 0)
    (hon : ∀ t, u (base + expand (fun j => point (([31] : List ℕ).get j)) t) = phasePower (q t))
    (hoff : ∀ x, (¬ ∃ t, x = base + expand (fun j => point (([31] : List ℕ).get j)) t) → u x = 0) :
    u ∈ survivors := by
  have hone : expand (fun j => point (([31] : List ℕ).get j)) (point 1) = point 31 :=
    (point_expandWord [31] 1).symm
  convert low_survivor base (some (q (point 1))) using 1
  funext x
  by_cases hx : x = base
  · subst x
    simpa [lowKet, hzero, phasePower] using hon 0
  · by_cases hother : x = base + point 31
    · have hv := hon (point 1)
      rw [hone, ← hother] at hv
      rw [lowKet, ite_eq_right (fun heq => (hx heq).elim), ite_eq_left hother]
      exact hv
    · have h := hoff x (by
        rintro ⟨t, ht⟩
        obtain ⟨word, rfl⟩ := packBits t
        fin_cases word
        · exact hx (by simpa [point_zero] using ht)
        · exact hother (ht.trans (congrArg (base + ·) hone)))
      simp [lowKet, hx, hother, h]

private theorem phaseTwo_arithmetic (code : Fin 8) (first second : ZMod 4) (delta : Fin 4)
    (ha : first.val % 2 = code.val % 2) (hb : second.val % 2 = code.val / 4 % 2) :
    phaseTwo code.val (first.val / 2 + 2 * (second.val / 2)) delta.val =
      (if delta.val = 0 then 0 else if delta.val = 1 then first else if delta.val = 2 then second
        else first + second + 2 * (code.val / 2 % 2 : ℕ)).val := by
  decide +revert +kernel

private theorem phaseTwo_spec (dim : ℕ) (hdim : dim = 2)
    (code : ℕ) (hcode : code < 2 ^ slots dim) (q : Bits dim → ZMod 4)
    (B : Bits dim →ₗ[ZMod 2] Bits dim) (hzero : q 0 = 0)
    (hpolar : ∀ x y, q (x + y) = q x + q y + 2 * (dotProduct (B y) x).val)
    (hentries : ∀ row col, B (unitBit col) row = bitValue (code.testBit (upperSlot row.val col.val))) :
    ∃ high : Fin 4, ∀ delta < 4, (q (point delta)).val = phaseTwo code high.val delta := by
  subst dim
  let first := q (unitBit 0)
  let second := q (unitBit 1)
  have hbit (index : ℕ) : (bitValue (code.testBit index)).val = code / 2 ^ index % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hb : code / 2 ^ index % 2 < 2 := Nat.mod_lt _ (by decide)
    have hh : code / 2 ^ index % 2 = 0 ∨ code / 2 ^ index % 2 = 1 := by omega
    rcases hh with hh | hh <;> simp [hh, bitValue, ZMod.val_one]
  have hp (index : Fin 2) : (q (unitBit index)).val % 2 = (B (unitBit index) index).val := by
    have hh := hpolar (unitBit index) (unitBit index)
    rw [bits_add_self, hzero] at hh
    simp only [unitBit, dotProduct_single_one] at hh
    exact (phase_parity _ _ 0 hh.symm).1
  have ha : first.val % 2 = code % 2 := by
    have he := hp 0
    rw [hentries, hbit] at he
    simpa [upperSlot] using he
  have hb : second.val % 2 = code / 4 % 2 := by
    have he := hp 1
    rw [hentries, hbit] at he
    exact he
  let high : Fin 4 := ⟨first.val / 2 + 2 * (second.val / 2), by
    have hfirst := ZMod.val_lt first
    have hsecond := ZMod.val_lt second
    omega⟩
  have hformula (word : Fin 4) : (q (point word.val)).val = phaseTwo code high.val word.val := by
    have hf := phaseTwo_arithmetic ⟨code, hcode⟩ first second word ha hb
    change phaseTwo code high.val word.val = _ at hf
    rw [hf]
    fin_cases word
    · change (q (point 0)).val = 0
      simp [point_zero, hzero]
    · exact congrArg (ZMod.val ∘ q) (point_power (0 : Fin 2))
    · exact congrArg (ZMod.val ∘ q) (point_power (1 : Fin 2))
    · have hadd : (point (n := 2) 3) = unitBit 0 + unitBit 1 := by decide
      change (q (point 3)).val = (first + second + 2 * (code / 2 % 2 : ℕ)).val
      rw [hadd, hpolar]
      change (first + second + 2 * ((dotProduct (B (unitBit 1)) (Pi.single 0 1)).val : ZMod 4)).val = _
      rw [dotProduct_single_one, hentries, hbit]
      rfl
  exact ⟨high, fun delta hd => hformula ⟨delta, hd⟩⟩

private theorem fixed_of_certificate (u : Ket F 5) (base : Bits 5) (dirs : List ℕ)
    (q : Bits dirs.length → ZMod 4) (B : Bits dirs.length →ₗ[ZMod 2] Bits dirs.length)
    (hzero : q 0 = 0)
    (hpolar : ∀ x y, q (x + y) = q x + q y + 2 * (dotProduct (B y) x).val)
    (hon : ∀ t, u (base + expand (fun j => point (dirs.get j)) t) = phasePower (q t))
    (hoff : ∀ x, (¬ ∃ t, x = base + expand (fun j => point (dirs.get j)) t) → u x = 0)
    (code label : ℕ)
    (hentries : ∀ row col, B (unitBit col) row = bitValue (code.testBit (upperSlot row.val col.val)))
    (hcompat : compatible dirs code label = true)
    (hkind : kindCode (expandWord (label / 32) dirs) (label % 32) < 9)
    (hsign : popFive ((label % 32) &&& (31 ^^^ expandWord (label / 32) dirs)) = 0 →
      ((popFive (expandWord (label / 32) dirs &&& (label % 32)) : ℕ) : ZMod 4) =
        2 + q (point (label / 32)) + 2 * (dotProduct (point (label % 32)) base).val) :
    ∃ label : SignedPauli 5, BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 u = u := by
  let delta : Bits dirs.length := point (label / 32)
  let mask : Bits 5 := point (label % 32)
  let shiftWord := expandWord (label / 32) dirs
  let angle : ZMod 4 := -(q delta + 2 * (dotProduct mask base).val)
  have hm := compatible_spec dirs code label B hentries hcompat
  have hpara := hpolar delta delta
  rw [bits_add_self, hzero] at hpara
  have hshift : point shiftWord = expand (fun j => point (dirs.get j)) delta := point_expandWord _ _
  have hdot : dotProduct mask (point shiftWord) = dotProduct (B delta) delta := by
    rw [hshift]
    change dotProduct mask (∑ j, delta j • point (dirs.get j)) = _
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, mask, hm]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hherm := (phase_parity _ _ (dotProduct mask base) hpara.symm).2
  change angle.val % 2 = (dotProduct (B delta) delta).val at hherm
  rw [← hdot] at hherm
  change angle.val % 2 = (dotProduct (point (label % 32)) (point shiftWord)).val at hherm
  rw [dot_word] at hherm
  refine ⟨((point shiftWord, mask), angle), bad_of_code _ _ angle hherm hkind ?_, ?_⟩
  · intro hpure
    rw [hsign hpure]
    change -(q delta + 2 * (dotProduct mask base).val) +
      (2 + q delta + 2 * (dotProduct mask base).val) = 2
    abel
  · change O2M2.pauliLinear 256 (point shiftWord, mask) angle u = u
    rw [hshift]
    exact fixed_of_mask u base _ q B hpolar hon hoff delta mask hm

private theorem verified_block_correct (u : Ket F 5) (base : Bits 5) (dirs : List ℕ)
    (dim : Fin 4) (hlen : dirs.length = dim.val) (data : ℕ) (exceptions : List (ℕ × List ℕ))
    (hverify : verifyBlock (dirs, data, exceptions) = true)
    (q : Bits dirs.length → ZMod 4) (B : Bits dirs.length →ₗ[ZMod 2] Bits dirs.length)
    (hzero : q 0 = 0)
    (hpolar : ∀ x y, q (x + y) = q x + q y + 2 * (dotProduct (B y) x).val)
    (hsym : ∀ x y, dotProduct (B x) y = dotProduct (B y) x)
    (hon : ∀ t, u (base + expand (fun j => point (dirs.get j)) t) = phasePower (q t))
    (hoff : ∀ x, (¬ ∃ t, x = base + expand (fun j => point (dirs.get j)) t) → u x = 0) :
    u ∈ survivors ∨ ∃ label : SignedPauli 5, BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 u = u := by
  by_cases hempty : dirs = []
  · subst dirs
    exact Or.inl (zero_rows_survive u base q hzero hon hoff)
  by_cases hsingle : dirs = [31]
  · subst dirs
    exact Or.inl (one_rows_survive u base q hzero hon hoff)
  right
  let chartDim : Fin 4 := ⟨dirs.length, hlen ▸ dim.isLt⟩
  obtain ⟨code, hentries⟩ := packPolar chartDim B hsym
  unfold verifyBlock at hverify
  simp only [beq_eq_false_iff_ne.mpr hempty, beq_eq_false_iff_ne.mpr hsingle, Bool.or_self,
    Bool.false_eq_true, ite_false] at hverify
  have codeLt : code.val < 2 ^ slots dirs.length := code.isLt
  have hcert := List.all_eq_true.mp hverify code.val (List.mem_range.mpr codeLt)
  let regularLabel := data >>> (8 * code.val) &&& 255
  change (if regularCheck dirs code.val regularLabel then true else _) = true at hcert
  split at hcert
  · rename_i hregular
    change regularCheck dirs code.val regularLabel = true at hregular
    simp only [regularCheck, Bool.and_eq_true_iff, decide_eq_true_eq, bne_iff_ne] at hregular
    obtain ⟨⟨hcompat, hkind⟩, hpure⟩ := hregular
    exact fixed_of_certificate u base dirs q B hzero hpolar hon hoff code.val regularLabel hentries
      hcompat hkind (fun h => (hpure h).elim)
  · have ⟨hdim, hall⟩ := Bool.and_eq_true_iff.mp hcert
    have htwo : dirs.length = 2 := beq_iff_eq.mp hdim
    obtain ⟨baseCode, rfl⟩ := packBits base
    obtain ⟨high, hphase⟩ := phaseTwo_spec dirs.length htwo code.val codeLt q B hzero hpolar hentries
    have hbase := List.all_eq_true.mp hall baseCode.val (List.mem_range.mpr baseCode.isLt)
    have hhigh := List.all_eq_true.mp hbase high.val (List.mem_range.mpr high.isLt)
    obtain ⟨label, _, hlabel⟩ := List.any_eq_true.mp hhigh
    simp only [signCheck, Bool.and_eq_true_iff, decide_eq_true_eq, Bool.or_eq_true_iff,
      bne_iff_ne, beq_iff_eq] at hlabel
    obtain ⟨⟨⟨hdelta, hcompat⟩, hkind⟩, hsign⟩ := hlabel
    apply fixed_of_certificate u (point baseCode.val) dirs q B hzero hpolar hon hoff code.val label
      hentries hcompat hkind
    intro hpure
    have hs := hsign.resolve_left (fun h => h hpure)
    rw [← hphase _ hdelta, ← dot_word] at hs
    apply ZMod.val_injective 4
    rw [ZMod.val_natCast, ← ZMod.natCast_zmod_val (q (point (label / 32))), ← Nat.cast_two,
      ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast]
    exact hs.symm

theorem O2M3.quadratic_support_dimension_le_three (u : O2.Ket F 5) (hu : u ∈ quadraticRays 5) (hsize : (Finset.univ.filter fun x : O2.Bits 5 => u x ≠ 0).card ≤ 8) :
    u ∈ survivors ∨ ∃ label : SignedPauli 5, BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 u = u := by
  obtain ⟨d, pivot, base, dirs, phase, quad, _, hpivot, hbase, hdirs, rfl⟩ := hu
  let u := quadraticKet (256 : F) pivot base dirs phase quad
  let q := quadraticPhase phase quad
  obtain ⟨hon, hoff⟩ := chart_data pivot base dirs phase quad hbase hdirs
  have hleft := projection_expand pivot dirs hdirs
  have hinj : Function.Injective (expand dirs) := fun t s eq =>
    (hleft t).symm.trans ((congrArg (projection pivot) eq).trans (hleft s))
  have hd := small_dim base dirs u hinj q hon hsize
  let dim : Fin 4 := ⟨d, by omega⟩
  obtain ⟨words, hlen, htable, hrange⟩ := normalize_chart dim pivot dirs hpivot hdirs hinj
  obtain ⟨data, exceptions, hverify⟩ := block_of_table words htable
  obtain ⟨B, hpolar, hsym⟩ := O2M2.symmetric_polarization phase quad
  have hzero : q 0 = 0 := by simp [q, quadraticPhase]
  obtain ⟨r, C, hrzero, hrpolar, hrsym, hron, hroff⟩ := rechart u base dirs
    (fun j => point (words.get j)) pivot hleft hrange q B hzero hpolar hsym hon hoff
  exact verified_block_correct u base words dim hlen data exceptions hverify r C
    hrzero hrpolar hrsym hron hroff
