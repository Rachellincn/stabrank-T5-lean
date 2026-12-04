import LeanWorkspace.Proofs.O2M3.Defs
import LeanWorkspace.Proofs.O2M3.AnchorSpan

open O2 Matrix
open scoped BigOperators

namespace O2M3

open O2M2 (point)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem packDigits {radix dim : ℕ} (hradix : 1 < radix)
    (digits : Fin dim → ℕ) (hdigits : ∀ pos, digits pos < radix) :
    ∃ code : Fin (radix ^ dim), ∀ pos : Fin dim,
      code.val / radix ^ pos.val % radix = digits pos := by
  have hbounds : ∀ digit ∈ List.ofFn digits, digit < radix := by
    intro digit hdigit
    obtain ⟨pos, rfl⟩ := List.mem_ofFn.mp hdigit
    exact hdigits pos
  refine ⟨⟨Nat.ofDigits radix (List.ofFn digits), ?_⟩, ?_⟩
  · simpa only [List.length_ofFn] using Nat.ofDigits_lt_base_pow_length hradix hbounds
  · intro pos
    have hpos : pos.val < (List.ofFn digits).length := by simp
    change Nat.ofDigits radix (List.ofFn digits) / radix ^ pos.val % radix = digits pos
    rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by omega) _ hbounds,
      List.drop_eq_getElem_cons hpos, Nat.ofDigits_mod_eq_head!]
    simpa using Nat.mod_eq_of_lt (hdigits pos)

private theorem packBits {dim : ℕ} (bits : Bits dim) :
    ∃ code : Fin (2 ^ dim), ∀ pos : Fin dim,
      (if code.val.testBit pos.val then 1 else 0) = bits pos := by
  obtain ⟨code, hcode⟩ := packDigits (by decide : 1 < 2)
    (fun pos => (bits pos).val) (fun pos => ZMod.val_lt (bits pos))
  refine ⟨code, fun pos => ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, hcode]
  have hbinary : ∀ digit : ZMod 2, digit = 0 ∨ digit = 1 := by decide
  rcases hbinary (bits pos) with hzero | hone
  · simp [hzero]
  · simp [hone, ZMod.val_one]

private theorem packPoint {n : ℕ} (bits : Bits n) :
    ∃ code : Fin (2 ^ n), point code.val = bits := by
  obtain ⟨code, hcode⟩ := packBits bits
  exact ⟨code, funext hcode⟩

private theorem pivotSublist {n dim : ℕ} (pivot : Fin dim → Fin n) (hpivot : StrictMono pivot) :
    ∃ (pivots : List (Fin n)) (hlen : pivots.length = dim),
      pivots ∈ (List.finRange n).sublists ∧
      pivot = fun pos => pivots.get (Fin.cast hlen.symm pos) := by
  have hlen : (List.ofFn pivot).length = dim := List.length_ofFn
  refine ⟨List.ofFn pivot, hlen, ?_, ?_⟩
  · apply List.mem_sublists.mpr
    apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    let indexMap : Fin (List.ofFn pivot).length → Fin (List.finRange n).length :=
      fun pos => Fin.cast List.length_finRange.symm (pivot (Fin.cast hlen pos))
    have hmono : StrictMono indexMap := by
      intro first second hlt
      exact hpivot (show Fin.cast hlen first < Fin.cast hlen second from hlt)
    refine ⟨OrderEmbedding.ofStrictMono indexMap hmono, ?_⟩
    intro pos
    simp [List.get_eq_getElem, indexMap, Fin.cast]
  · funext pos
    simp [List.get_eq_getElem]

private def crossIndex (row col : ℕ) : ℕ := col * (col - 1) / 2 + row

private theorem crossIndexBounds : ∀ dim : Fin 5,
    (∀ row col : Fin dim.val, row < col → crossIndex row.val col.val <
      dim.val * (dim.val - 1) / 2) ∧
    (∀ row col otherRow otherCol : Fin dim.val, row < col → otherRow < otherCol →
      crossIndex row.val col.val = crossIndex otherRow.val otherCol.val →
      row = otherRow ∧ col = otherCol) := by
  decide

private theorem packQuad {dim : ℕ} (hdim : dim ≤ 4) (quad : Fin dim → Fin dim → ZMod 2) :
    ∃ code : Fin (2 ^ (dim * (dim - 1) / 2)), ∀ row col : Fin dim, row < col →
      (if code.val.testBit (crossIndex row.val col.val) then 1 else 0) = quad row col := by
  have ⟨hbound, hunique⟩ := crossIndexBounds ⟨dim, by omega⟩
  let slot (pair : {pair : Fin dim × Fin dim // pair.1 < pair.2}) :
      Fin (dim * (dim - 1) / 2) :=
    ⟨crossIndex pair.val.1.val pair.val.2.val, hbound _ _ pair.property⟩
  have hslot : Function.Injective slot := by
    intro first second heq
    obtain ⟨hrow, hcol⟩ := hunique _ _ _ _ first.property second.property (congrArg Fin.val heq)
    exact Subtype.ext (Prod.ext hrow hcol)
  let digit := Function.extend slot (fun pair => quad pair.val.1 pair.val.2) (fun _ => 0)
  obtain ⟨code, hcode⟩ := packBits digit
  refine ⟨code, fun row col hlt => ?_⟩
  calc
    _ = digit (slot ⟨(row, col), hlt⟩) := hcode _
    _ = quad row col := hslot.extend_apply _ _ _

private def atlas (n : ℕ) : List (Ket F n) :=
  (List.finRange n).sublists.flatMap fun pivots =>
    let dim := pivots.length
    let pivot : Fin dim → Fin n := pivots.get
    let choices := (List.finRange (2 ^ n)).map (fun index => point (n := n) index.val)
    let dirs := (List.finRange ((2 ^ n) ^ dim)).map fun code (j : Fin dim) =>
      point (n := n) (code.val / (2 ^ n) ^ j.val % (2 ^ n))
    let dirs := dirs.filter fun dir => (List.finRange dim).all fun j =>
      (List.finRange dim).all fun k => dir j (pivot k) == (if j = k then 1 else 0)
    choices.flatMap fun base =>
      if pivots.all (fun j => base j == 0) then
        dirs.flatMap fun dir =>
          (List.finRange (4 ^ dim)).flatMap fun linear =>
            let phase : Fin dim → ZMod 4 := fun j => (linear.val / 4 ^ j.val % 4 : ℕ)
            (List.finRange (2 ^ (dim * (dim - 1) / 2))).map fun cross =>
              let quad : Fin dim → Fin dim → ZMod 2 := fun j k =>
                if cross.val.testBit (k.val * (k.val - 1) / 2 + j.val) then 1 else 0
              quadraticKet (256 : F) pivot base dir phase quad
      else []

private theorem atlas_complete {n : ℕ} (hn₀ : 0 < n) (hn : n ≤ 4) (u : Ket F n) (hu : IsQuadraticKet 256 u) :
    u ∈ atlas n := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, hdim, hmono, hbase, hdirs, rfl⟩ := hu
  obtain ⟨pivots, hlen, hpivots, hpivot⟩ := pivotSublist pivot hmono
  subst dim
  have hpivotGet : pivot = pivots.get := hpivot
  rw [hpivotGet] at hbase hdirs ⊢
  obtain ⟨baseCode, hbaseCode⟩ := packPoint base
  choose dirIndex hdirIndex using fun pos => packPoint (dirs pos)
  obtain ⟨dirCode, hdirCode⟩ := packDigits (show 1 < 2 ^ n from by
    interval_cases n <;> decide)
    (fun pos => (dirIndex pos).val) (fun pos => (dirIndex pos).isLt)
  have hdecodedDirs :
      (fun pos : Fin pivots.length => point (dirCode.val / (2 ^ n) ^ pos.val % (2 ^ n))) = dirs := by
    funext pos
    rw [hdirCode, hdirIndex]
  obtain ⟨linear, hlinear⟩ := packDigits (by decide : 1 < 4)
    (fun pos => (phase pos).val) (fun pos => ZMod.val_lt (phase pos))
  have hdecodedPhase :
      (fun pos => (linear.val / 4 ^ pos.val % 4 : ℕ) : Fin pivots.length → ZMod 4) = phase := by
    funext pos
    rw [hlinear, ZMod.natCast_zmod_val]
  obtain ⟨cross, hcross⟩ := packQuad (hdim.trans hn) quad
  unfold crossIndex at hcross
  have hdecodedQuad (coords : Bits pivots.length) :
      quadraticPhase phase (fun row col =>
        if cross.val.testBit (col.val * (col.val - 1) / 2 + row.val) then 1 else 0) coords =
      quadraticPhase phase quad coords := by
    unfold quadraticPhase
    congr 2
    apply congrArg (fun total : ℕ => (total : ZMod 4))
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro col _
    by_cases hlt : row < col
    · simp only [ite_eq_left hlt, hcross row col hlt]
    · simp only [ite_eq_right hlt]
  rw [atlas]
  refine List.mem_flatMap.mpr ⟨pivots, hpivots, ?_⟩
  refine List.mem_flatMap.mpr ⟨base, List.mem_map.mpr ⟨baseCode, List.mem_finRange _, hbaseCode⟩, ?_⟩
  have hbaseZero : pivots.all (fun pos => base pos == 0) = true := by
    apply List.all_eq_true.mpr
    intro pos hpos
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hpos
    exact beq_iff_eq.mpr (hbase index)
  dsimp only
  rw [ite_eq_left hbaseZero]
  refine List.mem_flatMap.mpr ⟨dirs, ?_, ?_⟩
  · refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨dirCode, List.mem_finRange _, hdecodedDirs⟩, ?_⟩
    simpa only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] using hdirs
  · refine List.mem_flatMap.mpr ⟨linear, List.mem_finRange _, ?_⟩
    refine List.mem_map.mpr ⟨cross, List.mem_finRange _, ?_⟩
    rw [hdecodedPhase]
    funext x
    simp only [quadraticKet, hdecodedQuad]

private def sample {n : ℕ} (ket : Ket F n) : List F :=
  List.ofFn fun index : Fin (2 ^ n) => ket (point index.val)

private def tuples {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | choices :: rest => choices.flatMap fun value => (tuples rest).map (value :: ·)

private theorem mem_tuples {α : Type} {size : ℕ} (choices : Fin size → List α)
    (values : Fin size → α) (valid : ∀ index, values index ∈ choices index) :
    List.ofFn values ∈ tuples (List.ofFn choices) := by
  induction size with
  | zero => simp [tuples]
  | succ size ih =>
    simp only [List.ofFn_succ, tuples, List.mem_flatMap, List.mem_map]
    exact ⟨values 0, valid 0, _, ih _ _ (fun index => valid index.succ), rfl⟩

private def bases {n : ℕ} (pivots : List (Fin n)) : List (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).filter fun base => pivots.all fun pos => point base.val pos == 0

private def directions {n : ℕ} (pivots : List (Fin n)) : List (List (Fin (2 ^ n))) :=
  tuples (List.ofFn fun pos : Fin pivots.length => (List.finRange (2 ^ n)).filter fun dir =>
    (List.finRange pivots.length).all fun other =>
      point dir.val (pivots.get other) == (if pos = other then 1 else 0))

private def shape {n : ℕ} (pivots : List (Fin n)) (base : Fin (2 ^ n)) (dirs : List (Fin (2 ^ n))) : List ℕ :=
  (List.finRange (2 ^ n)).map fun index =>
    let active : Bits pivots.length := fun pos => point index.val (pivots.get pos)
    if point (n := n) index.val = point base.val + ∑ pos : Fin pivots.length,
        active pos • point (dirs[pos.val]!).val then bitIndex active else 16

private def shapes {n : ℕ} (pivots : List (Fin n)) : List (List ℕ) :=
  (bases pivots).flatMap fun base => (directions pivots).map (shape pivots base)

private theorem active_decode {dim : ℕ} (bound : dim ≤ 4) (active : Bits dim) :
    bitIndex active < 16 ∧ point (bitIndex active) = active := by
  interval_cases dim <;> revert active <;> decide +kernel

private def digit (mask pos : ℕ) : ℕ := if mask.testBit pos then 1 else 0

private def phaseExponent (dim linear cross mask : ℕ) : ℕ :=
  ((∑ pos : Fin dim, linear / 4 ^ pos.val % 4 * digit mask pos.val) +
    2 * ∑ right : Fin dim, ∑ left : Fin dim,
      if left < right then digit cross (right.val * (right.val - 1) / 2 + left.val) *
        digit mask left.val * digit mask right.val else 0) % 4

private theorem point_val {dim : ℕ} (mask : ℕ) (pos : Fin dim) :
    (point mask pos).val = digit mask pos.val := by
  simp only [point, digit]
  split <;> rfl

private theorem phaseExponent_eq (dim linear cross mask : ℕ) :
    phaseExponent dim linear cross mask =
      (quadraticPhase (fun pos : Fin dim => (linear / 4 ^ pos.val % 4 : ℕ))
        (fun left right => if cross.testBit (right.val * (right.val - 1) / 2 + left.val)
          then 1 else 0) (point mask)).val := by
  have quad (left right : Fin dim) :
      (if cross.testBit (right.val * (right.val - 1) / 2 + left.val) then
        (1 : ZMod 2) else 0).val =
        digit cross (right.val * (right.val - 1) / 2 + left.val) := by
    unfold digit
    split <;> rfl
  unfold phaseExponent quadraticPhase
  simp only [point_val, quad, Nat.cast_sum]
  rw [← ZMod.val_natCast 4]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  congr 1
  rw [Finset.sum_comm]

private def linearTerm (linear mask pos : ℕ) : ℕ :=
  if mask.testBit pos then linear / 4 ^ pos % 4 else 0

private def crossTerm (cross mask left right pos : ℕ) : ℕ :=
  if mask.testBit left && mask.testBit right && cross.testBit pos then 1 else 0

private def fastPhase (dim linear cross mask : ℕ) : ℕ :=
  ((if 0 < dim then linearTerm linear mask 0 else 0) +
    (if 1 < dim then linearTerm linear mask 1 else 0) +
    (if 2 < dim then linearTerm linear mask 2 else 0) +
    (if 3 < dim then linearTerm linear mask 3 else 0) +
    2 * ((if 1 < dim then crossTerm cross mask 0 1 0 else 0) +
      (if 2 < dim then crossTerm cross mask 0 2 1 + crossTerm cross mask 1 2 2 else 0) +
      (if 3 < dim then crossTerm cross mask 0 3 3 + crossTerm cross mask 1 3 4 +
        crossTerm cross mask 2 3 5 else 0))) % 4

private theorem linearTerm_eq (linear mask pos : ℕ) : linearTerm linear mask pos =
    linear / 4 ^ pos % 4 * digit mask pos := by
  cases h : mask.testBit pos <;> simp [linearTerm, digit, h]

private theorem crossTerm_eq (cross mask left right pos : ℕ) : crossTerm cross mask left right pos =
    digit cross pos * digit mask left * digit mask right := by
  cases hleft : mask.testBit left <;> cases hright : mask.testBit right <;>
    cases hcross : cross.testBit pos <;> simp [crossTerm, digit, hleft, hright, hcross]

set_option maxRecDepth 3000 in
private theorem fastPhase_eq (dim linear cross mask : ℕ) (dimBound : dim ≤ 4) :
    fastPhase dim linear cross mask = phaseExponent dim linear cross mask := by
  interval_cases dim <;>
    simp only [fastPhase, phaseExponent, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.lt_def, Fin.val_succ, Fin.val_zero, linearTerm_eq, crossTerm_eq] <;>
    norm_num <;> ac_rfl

private theorem fastPhase_bound (dim linear cross mask : ℕ) : fastPhase dim linear cross mask < 4 :=
  Nat.mod_lt _ (by decide)

private def phaseValue (exponent : ℕ) : F :=
  if exponent = 0 then 1 else if exponent = 1 then 256 else
    if exponent = 2 then 65536 else 65281

private theorem phaseValue_eq (exponent : ℕ) (bound : exponent < 4) :
    phaseValue exponent = (256 : F) ^ exponent := by
  interval_cases exponent <;> decide +kernel

private def amplitude (dim linear cross mask : ℕ) : ℕ :=
  if mask < 16 then fastPhase dim linear cross mask + 1 else 0

private def decode (digit : ℕ) : F :=
  if digit = 0 then 0 else phaseValue (digit - 1)

private theorem atlas_sample {n : ℕ} (hn : n ≤ 4) (ket : Ket F n) (mem : ket ∈ atlas n) :
    ∃ pivots ∈ (List.finRange n).sublists, ∃ coords ∈ shapes pivots,
      ∃ linear ∈ List.range (4 ^ pivots.length),
        ∃ cross ∈ List.range (2 ^ (pivots.length * (pivots.length - 1) / 2)),
          sample ket = (coords.map (amplitude pivots.length linear cross)).map decode := by
  unfold atlas at mem
  obtain ⟨pivots, pivotMem, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨base, baseMem, mem⟩ := List.mem_flatMap.mp mem
  split at mem
  next validBase =>
    obtain ⟨dir, dirMem, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨dir', validDir, rfl⟩ := List.mem_filter.mp dirMem |>.1 |> List.mem_map.mp
    have dirCheck := (List.mem_filter.mp dirMem).2
    obtain ⟨linear, _, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨cross, _, rfl⟩ := List.mem_map.mp mem
    obtain ⟨baseIndex, _, rfl⟩ := List.mem_map.mp baseMem
    let dirs : Fin pivots.length → Fin (2 ^ n) := fun index =>
      ⟨dir'.val / (2 ^ n) ^ index.val % (2 ^ n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have dirsMem : List.ofFn dirs ∈ directions pivots := by
      apply mem_tuples
      intro index
      exact List.mem_filter.mpr ⟨List.mem_finRange _,
        List.all_eq_true.mp dirCheck index (List.mem_finRange _)⟩
    have baseIndexMem : baseIndex ∈ bases pivots :=
      List.mem_filter.mpr ⟨List.mem_finRange _, validBase⟩
    refine ⟨pivots, pivotMem, shape pivots baseIndex (List.ofFn dirs),
      List.mem_flatMap.mpr ⟨baseIndex, baseIndexMem, List.mem_map.mpr ⟨_, dirsMem, rfl⟩⟩,
      linear.val, List.mem_range.mpr linear.isLt, cross.val, List.mem_range.mpr cross.isLt, ?_⟩
    have sizeBound : pivots.length ≤ 4 := by
      have h := (List.mem_sublists.mp pivotMem).length_le
      rw [List.length_finRange] at h
      exact h.trans hn
    simp only [sample, shape, List.finRange, List.map_ofFn]
    congr 1
    funext index
    have decoded := active_decode sizeBound (fun pos => point index.val (pivots.get pos))
    simp only [quadraticKet, List.getElem!_eq_getElem?_getD, List.getElem?_ofFn]
    have indexBound (pos : Fin pivots.length) : pos.val < pivots.length := pos.isLt
    simp only [indexBound, dite_eq_left, Option.getD_some]
    let active : Bits pivots.length := fun pos => point index.val (pivots.get pos)
    change (if point index.val = point baseIndex.val + ∑ pos : Fin pivots.length,
        point index.val (pivots.get pos) • point (dirs pos).val then _ else 0) =
      decode (amplitude _ _ _ (if point index.val = point baseIndex.val + ∑ pos : Fin pivots.length,
        point index.val (pivots.get pos) • point (dirs pos).val then _ else 16))
    by_cases supported : point index.val = point baseIndex.val + ∑ pos : Fin pivots.length,
        point index.val (pivots.get pos) • point (n := n) (dirs pos).val
    · rw [ite_eq_left supported, ite_eq_left supported]
      rw [amplitude, ite_eq_left decoded.1]
      simp only [decode, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [phaseValue_eq _ (fastPhase_bound _ _ _ _),
        fastPhase_eq _ _ _ _ sizeBound, phaseExponent_eq, decoded.2]
    · rw [ite_eq_right supported, ite_eq_right supported]
      rfl
  next => simp at mem

private theorem read_sample {n : ℕ} (u : Ket F n) (i : Fin (2 ^ n)) :
    (sample u)[i.val]! = u (point i.val) := by
  simp [sample, i.isLt]

private theorem points3 : ∀ x : Bits 3, ∃ i : Fin 8, point i.val = x := by decide +kernel
private theorem points4 : ∀ x : Bits 4, ∃ i : Fin 16, point i.val = x := by decide +kernel

private abbrev Vec (n : ℕ) := Fin n → F

private def readVec {n m : ℕ} (points : Fin m → Bits n) : Ket F n →ₗ[F] Vec m where
  toFun v := v ∘ points
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Three bits per coordinate, with zero for an absent coordinate and 1–4 for a phase. -/
private def phaseDigit (word i : ℕ) : ℕ := word / 8 ^ i % 8
private def ray {m : ℕ} (word : ℕ) : Vec m := fun i => decode (phaseDigit word i.val)

private def sumIndices {A : Type*} [AddCommMonoid A] (m : ℕ) (f : Fin m → A) : A :=
  ((List.finRange m).map f).sum

private theorem sumIndices_eq {A : Type*} [AddCommMonoid A] (m : ℕ) (f : Fin m → A) :
    sumIndices m f = ∑ i, f i := by
  induction m with
  | zero => simp [sumIndices]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [sumIndices, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    rw [← ih]
    rfl

private def weights {m : ℕ} (word : ℕ) : Vec m :=
  fun i => (word >>> (17 * i.val) : ℕ) % 131072 |> Nat.cast

private def moment {m : ℕ} (word : ℕ) : Vec m →ₗ[F] F where
  toFun v := sumIndices m (fun i => weights word i * v i)
  map_add' v w := by simp [sumIndices_eq, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp [sumIndices_eq, Finset.mul_sum, mul_left_comm]

private def moments {m : ℕ} (words : ℕ × ℕ) : Vec m →ₗ[F] F × F :=
  (moment words.1).prod (moment words.2)

private def direction (p : F × F) : ℕ :=
  if p.1 = 0 then (if p.2 = 0 then 0 else 1) else (p.2 / p.1).val + 2

private theorem direction_zero_iff (p : F × F) : direction p = 0 ↔ p = 0 := by
  rcases p with ⟨a, b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [direction, ha, hb]

private theorem direction_scale (p : F × F) {c : F} (hc : c ≠ 0) :
    direction (c • p) = direction p := by
  rcases p with ⟨a, b⟩
  by_cases ha : a = 0
  · simp [direction, ha, mul_eq_zero, hc]
  · have hca : c * a ≠ 0 := mul_ne_zero hc ha
    have hdiv : (c * b) / (c * a) = b / a :=
      mul_div_mul_left _ _ hc
    simp [direction, ha, hca, hdiv]

private def listSpan {m : ℕ} (vs : List (Vec m)) : Submodule F (Vec m) :=
  Submodule.span F {v | v ∈ vs}

private theorem listSpan_le_length {m : ℕ} (vs : List (Vec m)) :
    Module.finrank F (listSpan vs) ≤ vs.length := by
  classical
  have heq : listSpan vs = Submodule.span F (↑vs.toFinset : Set (Vec m)) := by
    unfold listSpan
    apply congrArg (Submodule.span F)
    ext x
    simp
  rw [heq]
  exact (finrank_span_finset_le_card vs.toFinset).trans (List.toFinset_card_le vs)

private def clearCoord {m : ℕ} (p : Vec m) (i : Fin m) (v : Vec m) : Vec m :=
  fun j => p i * v j - v i * p j

/-- Eliminate one pivot at a time when a direction contains more rays than its rank bound. -/
private def keepNonzero {m : ℕ} (v : Vec m) : Bool :=
  (List.finRange m).any (fun i => v i != 0)

private theorem zero_of_not_keep {m : ℕ} {v : Vec m} (h : keepNonzero v ≠ true) : v = 0 := by
  funext i
  by_contra! hn
  exact h (List.any_eq_true.mpr ⟨i, List.mem_finRange i, bne_iff_ne.mpr hn⟩)

private def rankAtMost {m : ℕ} : ℕ → List (Vec m) → Bool
  | 0, vs => vs.all fun v => (List.finRange m).all fun j => v j == 0
  | k + 1, vs =>
    if vs.length ≤ k + 1 then true
    else
      match vs with
      | [] => true
      | p :: tail =>
        match (List.finRange m).find? (fun j => p j != 0) with
        | none => rankAtMost k tail && (List.finRange m).all (fun j => p j == 0)
        | some i => rankAtMost k ((tail.map (clearCoord p i)).filter keepNonzero)

private theorem all_zero_vec {m : ℕ} {v : Vec m}
    (h : (List.finRange m).all (fun j => v j == 0) = true) : v = 0 := by
  funext j
  exact beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_finRange j))

private theorem rankAtMost_sound {m : ℕ} (k : ℕ) (vs : List (Vec m))
    (h : rankAtMost k vs = true) : Module.finrank F (listSpan vs) ≤ k := by
  induction k generalizing vs with
  | zero =>
    have hz : listSpan vs ≤ ⊥ := by
      apply Submodule.span_le.mpr
      intro v hv
      rw [all_zero_vec (List.all_eq_true.mp h v hv)]
      exact Submodule.zero_mem _
    simpa using Submodule.finrank_mono hz
  | succ k ih =>
    by_cases hlen : vs.length ≤ k + 1
    · exact (listSpan_le_length vs).trans hlen
    cases vs with
    | nil => simp at hlen
    | cons p tail =>
      simp only [rankAtMost, ite_eq_right hlen] at h
      cases hi : (List.finRange m).find? (fun j => p j != 0) with
      | none =>
        rw [hi, Bool.and_eq_true] at h
        obtain ⟨h, hp⟩ := h
        have hle : listSpan (p :: tail) ≤ listSpan tail := by
          apply Submodule.span_le.mpr
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · rw [all_zero_vec hp]
            exact Submodule.zero_mem _
          · exact Submodule.subset_span hv
        exact ((Submodule.finrank_mono hle).trans (ih _ h)).trans (Nat.le_succ _)
      | some i =>
        rw [hi] at h
        have hbit : (p i != 0) = true := List.find?_some (p := fun j : Fin m => p j != 0) hi
        have hpi : p i ≠ 0 := bne_iff_ne.mp hbit
        let P := F ∙ p
        let T := listSpan ((tail.map (clearCoord p i)).filter keepNonzero)
        have hsub : listSpan (p :: tail) ≤ T ⊔ P := by
          apply Submodule.span_le.mpr
          intro v hv
          rcases List.mem_cons.mp hv with he | hv
          · subst v
            exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
          · have hclear : clearCoord p i v ∈ T :=
              by
                by_cases hz : keepNonzero (clearCoord p i v) = true
                · exact Submodule.subset_span (List.mem_filter.mpr ⟨List.mem_map_of_mem hv, hz⟩)
                · rw [zero_of_not_keep hz]
                  exact Submodule.zero_mem _
            have hid : v = (p i)⁻¹ • (clearCoord p i v + v i • p) := by
              funext j
              simp only [clearCoord, Pi.smul_apply, Pi.add_apply, smul_eq_mul, sub_add_cancel]
              rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
            rw [hid]
            apply Submodule.smul_mem
            exact Submodule.add_mem _ (Submodule.mem_sup_left hclear)
              (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p)))
        have hP : Module.finrank F P = 1 :=
          finrank_span_singleton (fun hp => hpi (congrFun hp i))
        exact (Submodule.finrank_mono hsub).trans
          ((show Module.finrank F (T ⊔ P : Submodule F (Vec m)) ≤ Module.finrank F T + Module.finrank F P from by
            have hh := Submodule.finrank_sup_add_finrank_inf_eq T P
            omega).trans (by
              rw [hP]
              exact Nat.add_le_add_right (ih _ h) 1))

private abbrev Row := ℕ × ℕ

private def colSpan {m : ℕ} (cols : Fin 2 → Vec m) : Submodule F (Vec m) :=
  Submodule.span F (Set.range cols)

private theorem colSpan_le {m : ℕ} {cols : Fin 2 → Vec m} {V : Submodule F (Vec m)}
    (h : ∀ b, cols b ∈ V) : colSpan cols ≤ V :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr h)

private theorem col_rank {m : ℕ} {cols : Fin 2 → Vec m} (rows : Fin 2 → Fin m)
    (h : cols 0 (rows 0) * cols 1 (rows 1) ≠ cols 0 (rows 1) * cols 1 (rows 0)) :
    Module.finrank F (colSpan cols) = 2 := by
  let A : Matrix (Fin 2) (Fin 2) F := fun i j => cols j (rows i)
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    exact sub_ne_zero.mpr (by simpa [A, mul_comm] using h)
  let proj : Vec m →ₗ[F] Vec 2 :=
    LinearMap.pi fun i => LinearMap.proj (rows i)
  have hind : LinearIndependent F cols :=
    LinearIndependent.of_comp proj (Matrix.linearIndependent_cols_of_det_ne_zero hdet)
  unfold colSpan
  rw [finrank_span_eq_card hind, Fintype.card_fin]

private def orderedGroups (entries : List Row) : List (List Row) :=
  entries.splitBy (fun a b => a.1 == b.1)

private def groupKey (g : List Row) : ℕ := (g.head?.getD (0, 0)).1

private theorem groupKey_eq {entries : List Row}
    {g : List Row} (hg : g ∈ orderedGroups entries) {entry : Row} (he : entry ∈ g) :
    groupKey g = entry.1 := by
  have hc := List.isChain_of_mem_splitBy hg
  cases g with
  | nil => simp at he
  | cons a rest =>
    change a.1 = entry.1
    rcases List.mem_cons.mp he with rfl | hm
    · rfl
    · have hchain : (a :: rest).IsChain (fun x y : Row => x.1 = y.1) :=
        hc.imp (fun _ _ h => beq_iff_eq.mp h)
      exact (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hchain)).1 entry hm


private theorem group_of_code {entries : List Row} {entry : Row} (hw : entry ∈ entries) :
    ∃ g ∈ orderedGroups entries, entry ∈ g := by
  apply List.mem_flatten.mp
  unfold orderedGroups
  rwa [List.flatten_splitBy]

private theorem group_unique {blocks : List (List Row)}
    (h : (blocks.map groupKey).IsChain (· < ·))
    {g g' : List Row} (hg : g ∈ blocks) (hg' : g' ∈ blocks)
    (he : groupKey g = groupKey g') : g = g' := by
  have p : blocks.Pairwise (fun a b => groupKey a < groupKey b) :=
    List.pairwise_map.mp (List.isChain_iff_pairwise.mp h)
  have aux (bs : List (List Row))
      (hp : bs.Pairwise (fun a b => groupKey a < groupKey b)) :
      ∀ x ∈ bs, ∀ y ∈ bs, groupKey x = groupKey y → x = y := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      intro x hx y hy eq
      rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with hy | hy
      · exact hy.symm
      · exact False.elim ((ne_of_lt (List.pairwise_cons.mp hp |>.1 _ hy)) eq)
      · subst y
        exact False.elim ((ne_of_lt (List.pairwise_cons.mp hp |>.1 _ hx)) eq.symm)
      · exact ih (List.pairwise_cons.mp hp |>.2) x hx y hy eq
  exact aux _ p g hg g' hg' he

private def zeroCodes (groups : List (List Row)) : List ℕ :=
  ((groups.find? (fun g => groupKey g == 0)).getD []).map Prod.snd

private def ordered : List ℕ → Bool
  | a :: b :: rest => (a < b) && ordered (b :: rest)
  | _ => true

private theorem ordered_sound (keys : List ℕ) (h : ordered keys = true) :
    keys.IsChain (· < ·) := by
  match keys with
  | [] => exact List.isChain_nil
  | [_] => exact List.isChain_singleton _
  | a :: b :: rest =>
    obtain ⟨hab, hrest⟩ := Bool.and_eq_true_iff.mp h
    exact List.isChain_cons_cons.mpr ⟨of_decide_eq_true hab, ordered_sound _ hrest⟩

private def fiberCheck (entries : List Row) : Bool :=
  let blocks := orderedGroups entries
  let base := zeroCodes blocks
  ordered (blocks.map groupKey) &&
    rankAtMost (m := 8) 1 (base.map ray) &&
    blocks.all (fun g => groupKey g == 0 ||
      rankAtMost (m := 8) 2 ((base ++ g.map Prod.snd).map ray))

private theorem fiberCheck_sound {L : Vec 8 →ₗ[F] F × F}
    {codes : Set ℕ} {entries : List Row}
    (hentry : ∀ w ∈ codes, (direction (L (ray w)), w) ∈ entries)
    (h : fiberCheck entries = true) :
    (∃ S : Submodule F (Vec 8), Module.finrank F S ≤ 1 ∧
      ∀ w ∈ codes, L (ray w) = 0 → ray w ∈ S) ∧
    ∀ w ∈ codes, L (ray w) ≠ 0 →
      ∃ S : Submodule F (Vec 8), Module.finrank F S ≤ 2 ∧
        ∀ w' ∈ codes, (L (ray w') = 0 ∨ direction (L (ray w')) = direction (L (ray w))) →
          ray w' ∈ S := by
  let blocks := orderedGroups entries
  let base := zeroCodes blocks
  change (_ && rankAtMost 1 (base.map (ray (m := 8))) && _) = true at h
  obtain ⟨h, hblocks⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hsort, hbase⟩ := Bool.and_eq_true_iff.mp h
  have hchain : (blocks.map groupKey).IsChain (· < ·) := ordered_sound _ hsort
  have hzero (w : ℕ) (hw : w ∈ codes) (hz : L (ray w) = 0) : w ∈ base := by
    obtain ⟨g, hg, hwg⟩ := group_of_code (hentry w hw)
    have hk := (groupKey_eq hg hwg).trans ((direction_zero_iff _).mpr hz)
    have he : blocks.find? (fun g => groupKey g == 0) = some g := by
      cases hh : blocks.find? (fun g => groupKey g == 0) with
      | none =>
        exact False.elim (by simpa [hk] using List.find?_eq_none.mp hh g hg)
      | some g' =>
        have hg' := List.mem_of_find?_eq_some hh
        have hk' : groupKey g' = 0 := beq_iff_eq.mp (List.find?_some (p := fun g => groupKey g == 0) hh)
        exact congrArg some (group_unique hchain hg' hg (hk'.trans hk.symm))
    change w ∈ ((blocks.find? _).getD []).map Prod.snd
    rw [he]
    exact List.mem_map_of_mem hwg
  refine ⟨⟨listSpan (base.map ray), rankAtMost_sound _ _ hbase, ?_⟩, ?_⟩
  · intro w hw hz
    exact Submodule.subset_span (List.mem_map_of_mem (hzero w hw hz))
  intro w hw hnz
  obtain ⟨g, hg, hwg⟩ := group_of_code (hentry w hw)
  have hk := groupKey_eq hg hwg
  have hkne : groupKey g ≠ 0 := fun he => hnz ((direction_zero_iff _).mp (hk.symm.trans he))
  have hcheck : (groupKey g == 0 ||
      rankAtMost (m := 8) 2 ((base ++ g.map Prod.snd).map ray)) = true :=
    List.all_eq_true.mp hblocks g hg
  have hrank : rankAtMost (m := 8) 2 ((base ++ g.map Prod.snd).map ray) = true := by
    simpa [hkne] using hcheck
  refine ⟨listSpan ((base ++ g.map Prod.snd).map ray), rankAtMost_sound _ _ hrank, ?_⟩
  intro w' hw' he
  apply Submodule.subset_span
  apply List.mem_map_of_mem
  rcases he with hz | he
  · exact List.mem_append_left _ (hzero w' hw' hz)
  · obtain ⟨g', hg', hwg'⟩ := group_of_code (hentry w' hw')
    have hsame := group_unique hchain hg' hg ((groupKey_eq hg' hwg').trans (he.trans hk.symm))
    subst g'
    exact List.mem_append_right _ (List.mem_map_of_mem hwg')

private def packWord (values : List ℕ) : ℕ := Nat.ofDigits 8 values

private theorem unpackWord {ds : List ℕ} (h : ∀ d ∈ ds, d < 8) (i : ℕ) (hi : i < ds.length) :
    phaseDigit (packWord ds) i = ds[i] := by
  unfold phaseDigit packWord
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) _ h,
    List.drop_eq_getElem_cons hi, Nat.ofDigits_mod_eq_head!]
  exact Nat.mod_eq_of_lt (h _ (List.getElem_mem hi))

private def chartWords (dim : ℕ) (coords : List ℕ) : List ℕ :=
  (List.range (4 ^ dim)).flatMap fun linear =>
    (List.range (2 ^ (dim * (dim - 1) / 2))).map fun cross =>
      packWord (coords.map (amplitude dim linear cross))

private def codes3 : List ℕ :=
  (List.finRange 3).sublists.flatMap fun pivots =>
    (shapes pivots).flatMap (chartWords pivots.length)

private def point3 (i : Fin 8) : Bits 3 := point i.val

private theorem rep3 (u : Ket F 3) (hu : u ∈ quadraticRays 3) :
    ∃ w ∈ codes3, readVec point3 u = ray w := by
  obtain ⟨p, hp, co, hco, l, hl, c, hc, hs⟩ :=
    atlas_sample (by decide) u (atlas_complete (by decide) (by decide) u hu)
  let ds := co.map (amplitude p.length l c)
  refine ⟨packWord ds, List.mem_flatMap.mpr ⟨p, hp,
    List.mem_flatMap.mpr ⟨co, hco, List.mem_flatMap.mpr ⟨l, hl, List.mem_map_of_mem hc⟩⟩⟩, ?_⟩
  have hlen : ds.length = 8 := by
    have hh : (sample u).length = 8 := List.length_ofFn
    rw [hs, List.length_map] at hh
    exact hh
  have hbound : ∀ d ∈ ds, d < 8 := by
    intro d hd
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
    unfold amplitude
    split
    · have := fastPhase_bound p.length l c a
      omega
    · decide
  funext i
  have hi : i.val < ds.length := by rw [hlen]; exact i.isLt
  change u (point i.val) = decode (phaseDigit (packWord ds) i.val)
  rw [unpackWord hbound _ hi, ← read_sample u i, hs]
  change (ds.map decode)[i.val]! = _
  simp [hi]

private theorem no_cover_checked {n : ℕ} (R : Ket F n →ₗ[F] Vec 8)
    (cols : Fin 2 → Ket F n) (target : Fin 2 → Vec 8)
    (htrans : ∀ b, target b ∈ colSpan (R ∘ cols))
    (pool : Set (Ket F n)) (codes : Set ℕ) (L : Vec 8 →ₗ[F] F × F)
    (hrep : ∀ u ∈ pool, ∃ w ∈ codes, ∃ c : F, c ≠ 0 ∧ R u = c • ray w)
    (hcols : Module.finrank F (colSpan target) = 2)
    (hker : ∀ b, L (target b) = 0)
    (entries : List Row)
    (hentry : ∀ w ∈ codes, (direction (L (ray w)), w) ∈ entries)
    (hcheck : fiberCheck entries = true) : ¬ Covered pool cols 3 := by
  classical
  rintro ⟨atoms, hcard, hpool, hspan⟩
  let V := Submodule.span F (↑atoms : Set (Ket F n))
  let W := V.map (R)
  let B := colSpan target
  have hWcols : colSpan (R ∘ cols) ≤ W := colSpan_le fun b => ⟨cols b, hspan b, rfl⟩
  have hBW : B ≤ W := colSpan_le fun b => hWcols (htrans b)
  have rayMem {u : Ket F n} {w : ℕ} {c : F}
      (hu : u ∈ atoms) (hc : c ≠ 0) (he : R u = c • ray w) : ray w ∈ W := by
    have hmem : R u ∈ W := ⟨u, Submodule.subset_span hu, rfl⟩
    simpa only [he, inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hmem
  have hBk : B ≤ LinearMap.ker L := colSpan_le hker
  have hdimW : Module.finrank F W ≤ 3 :=
    (Submodule.finrank_map_le _ _).trans ((finrank_span_finset_le_card atoms).trans hcard)
  let Q := L.domRestrict W
  have hBmap : B ≤ (LinearMap.ker Q).map W.subtype := by
    intro x hx
    exact ⟨⟨x, hBW hx⟩, hBk hx, rfl⟩
  have hnull : 2 ≤ Module.finrank F (LinearMap.ker Q) := by
    calc
      2 = Module.finrank F B := hcols.symm
      _ ≤ Module.finrank F ((LinearMap.ker Q).map W.subtype) := Submodule.finrank_mono hBmap
      _ = _ := (Submodule.equivMapOfInjective W.subtype W.injective_subtype (LinearMap.ker Q)).finrank_eq.symm
  have hdim := Q.finrank_range_add_finrank_ker
  have hline : Module.finrank F (LinearMap.range Q) ≤ 1 := by omega
  obtain ⟨g, hg⟩ := finrank_le_one_iff.mp hline
  have same {x : Vec 8} (hx : x ∈ W) (hn : L x ≠ 0) :
      direction (L x) = direction (g : F × F) := by
    obtain ⟨a, ha⟩ := hg ⟨L x, ⟨⟨x, hx⟩, rfl⟩⟩
    have he : a • (g : F × F) = L x := congrArg Subtype.val ha
    have hane : a ≠ 0 := by
      rintro rfl
      exact hn (by simpa using he.symm)
    rw [← he, direction_scale _ hane]
  have Wle (S : Submodule F (Vec 8)) (hS : ∀ u ∈ atoms, R u ∈ S) : W ≤ S :=
    Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr hS)
  obtain ⟨⟨S₀, hS₀, hm₀⟩, hm⟩ := fiberCheck_sound hentry hcheck
  by_cases nz : ∃ u ∈ atoms, L (R u) ≠ 0
  · obtain ⟨u, hu, hnu⟩ := nz
    obtain ⟨w, hw, c, hc, he⟩ := hrep u (hpool hu)
    have hwn : L (ray w) ≠ 0 := by
      intro hz
      apply hnu
      rw [he, map_smul, hz, smul_zero]
    obtain ⟨S, hS, hmem⟩ := hm w hw hwn
    have hWS : W ≤ S := Wle S fun a ha => by
      obtain ⟨w', hw', c', hc', he'⟩ := hrep a (hpool ha)
      rw [he']
      apply S.smul_mem
      apply hmem w' hw'
      by_cases hzero : L (ray w') = 0
      · exact Or.inl hzero
      · apply Or.inr
        exact (same (rayMem ha hc' he') hzero).trans (same (rayMem hu hc he) hwn).symm
    have hW : Module.finrank F W ≤ 2 := (Submodule.finrank_mono hWS).trans hS
    have hnon : 0 < Module.finrank F (LinearMap.range Q) := by
      by_contra! h
      have hbot : LinearMap.range Q = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hin : L (ray w) ∈ LinearMap.range Q :=
        ⟨⟨ray w, rayMem hu hc he⟩, rfl⟩
      exact hwn (by simpa [hbot] using hin)
    omega
  · push Not at nz
    have hWS : W ≤ S₀ := Wle S₀ fun u hu => by
      obtain ⟨w, hw, c, hc, he⟩ := hrep u (hpool hu)
      rw [he]
      apply S₀.smul_mem
      apply hm₀ w hw
      have hz := nz u hu
      rw [he, map_smul, smul_eq_zero] at hz
      exact hz.resolve_left hc
    have hlow := Submodule.finrank_mono hBW
    have hhigh := (Submodule.finrank_mono hWS).trans hS₀
    change Module.finrank F B = 2 at hcols
    omega

private def cols4 : Fin 2 → Ket F 4 := branchColumns 256 (5 : Fin 9)

private structure Measurement_B5 where
  shift : Fin 16
  mask : Fin 16
  phase : ZMod 4
  pivot : Fin 4
  tail : ℕ
  offset : ZMod 2
  row₀ : Fin 8
  row₁ : Fin 8
  firstWeights : ℕ
  secondWeights : ℕ
  deriving Inhabited

private def Measurement_B5.cut (m : Measurement_B5) : Cut 3 :=
  ⟨((point m.shift.val, point m.mask.val), m.phase), m.pivot, point m.tail, m.offset⟩

private def secondary (m : Measurement_B5) : Fin 2 → Ket F 3 :=
  negativeBranch 256 m.cut ∘ cols4

private def sampledSecondary (m : Measurement_B5) : Fin 2 → Vec 8 :=
  readVec point3 ∘ secondary m

private def Measurement_B5.proj (m : Measurement_B5) : Vec 8 →ₗ[F] F × F :=
  moments (m.firstWeights, m.secondWeights)

private def goodMeasurement (m : Measurement_B5) : Bool :=
  (m.phase.val % 2 == (point (n := 4) m.shift.val ⬝ᵥ point m.mask.val).val) &&
  (sampledSecondary m 0 m.row₀ * sampledSecondary m 1 m.row₁ !=
    sampledSecondary m 0 m.row₁ * sampledSecondary m 1 m.row₀) &&
  (m.proj (sampledSecondary m 0) == 0) && (m.proj (sampledSecondary m 1) == 0)

private structure Chart_B5 where
  dim : ℕ
  coords : List ℕ
  witnesses : Array ℕ
  deriving Inhabited

private def measurements : List Measurement_B5 := [
  ⟨0, 14, 0, 1, 6, 1, 0, 1, 33226829240251575904559725787135341386267, 26456396277544572259557061378917371632660⟩,
  ⟨1, 2, 0, 0, 0, 0, 0, 1, 37070386740605269367993444425089201777242, 28239092875680228656816137388175515607542⟩,
  ⟨1, 2, 2, 0, 0, 0, 0, 1, 9717331338587119310862356429520760381205, 24332505963979501352289696454987489096593⟩,
  ⟨1, 3, 1, 0, 0, 0, 0, 1, 26475083162710593005319560617694798315717, 9098026885718659765613294987782648394096⟩,
  ⟨1, 3, 3, 0, 0, 0, 0, 1, 43219471797672958595207848022877226439208, 21051848896808355184417039119671224061337⟩,
  ⟨1, 5, 1, 0, 0, 0, 0, 1, 9309276244658020800519900794841022384991, 28124738733422227078920402965168958230403⟩,
  ⟨1, 5, 3, 0, 0, 0, 0, 1, 18374205816057670355221086155006591676567, 31889765292986411347284061707494211251960⟩,
  ⟨1, 6, 0, 0, 0, 0, 0, 1, 21550120473520363281655718627893139099108, 18168616041218503137424125507942969930660⟩,
  ⟨1, 6, 2, 0, 0, 0, 0, 1, 4018959058933501391777393405112890583542, 37054973578689791876903205007875304080633⟩,
  ⟨1, 9, 1, 0, 0, 0, 0, 1, 25525494164960065645207281298358748481422, 25536790626298887112565897563567842056542⟩,
  ⟨1, 9, 3, 0, 0, 0, 0, 1, 38982362843161742301837594449620654145064, 43012736558133053357563948562229448074177⟩,
  ⟨1, 10, 0, 0, 0, 0, 0, 1, 7506301207188173710109635921184241883186, 41167846593003379093795363992926770224899⟩,
  ⟨1, 10, 2, 0, 0, 0, 0, 1, 27430169280179137135567652842412608236677, 37536737750212088040775781863309102209038⟩,
  ⟨2, 1, 0, 1, 0, 0, 0, 1, 35064447344521218206660761839240688174544, 30383751846124773181568249490109668569351⟩,
  ⟨2, 1, 2, 1, 0, 0, 0, 1, 11313850194392986327922739045687890034222, 1548182572944519353550643235898743239327⟩,
  ⟨2, 2, 1, 1, 0, 0, 0, 1, 18424568326540496442414488446372492922528, 22466109500090657481346484362305444285167⟩,
  ⟨2, 2, 3, 1, 0, 0, 0, 1, 9936294300239358909957608537038340396285, 28088200755191966536341046842424714479204⟩,
  ⟨2, 5, 0, 1, 0, 0, 0, 1, 34432637989903309159323797307329609002333, 30551012875704193748016871660142040752025⟩,
  ⟨2, 5, 2, 1, 0, 0, 0, 1, 24305893519805504989816443512503774618612, 25967278657958440029113276609188511517335⟩,
  ⟨2, 6, 1, 1, 0, 0, 0, 1, 2312374042607459385476976847801327734412, 27005957060019257851948844712116310385373⟩,
  ⟨2, 6, 3, 1, 0, 0, 0, 1, 2163043260833063470803561524849584261, 19792223035889156796062445106572263556408⟩,
  ⟨3, 0, 0, 0, 0, 0, 0, 1, 11235377962476056370115264834655201934763, 13935799029685185648288076919463670976851⟩,
  ⟨3, 0, 2, 0, 0, 0, 0, 1, 19018647939504074717140609973957762248490, 4155206079193415916165238375982510379414⟩,
  ⟨3, 1, 1, 0, 0, 0, 0, 1, 17442993925047812112760349553227265361982, 39936925979899324505608591867915524123609⟩,
  ⟨3, 4, 0, 0, 0, 0, 0, 1, 32316520700814428559765738649155678395335, 15837299409501701304902342219584579320068⟩,
  ⟨3, 4, 2, 0, 0, 0, 0, 1, 830199919924066741990170322612221688394, 23645678276234262432087446789879340881347⟩,
  ⟨3, 5, 1, 0, 0, 0, 0, 1, 31017792910701623878504709556296671608892, 19327691307654781727896621910140585179165⟩,
  ⟨3, 5, 3, 0, 0, 0, 0, 1, 34645154598040261663787252990387283185598, 2481308515543893317375814467262071571368⟩,
  ⟨3, 6, 1, 0, 0, 0, 0, 1, 936761936505042801230148361265481442351, 7410459773036167640229902762652530964889⟩,
  ⟨3, 6, 3, 0, 0, 0, 0, 1, 41090039502262973081031403484628151611341, 41796919694118563057583922161145384934357⟩,
  ⟨3, 10, 1, 0, 0, 0, 0, 1, 17386355255342645528691684068357480682276, 24214134450539723527247214566816802456315⟩,
  ⟨3, 10, 3, 0, 0, 0, 0, 1, 8232620181462776045051202414599745224181, 31928062036902186177311788873048385693808⟩,
  ⟨5, 1, 1, 0, 0, 0, 0, 1, 32759800865080222483933928899034992801869, 3155045377567716945100312885145702688874⟩,
  ⟨5, 5, 0, 0, 0, 0, 0, 1, 19070085918917750337076701454324137104084, 16234573665600305543422081846959284605824⟩,
  ⟨5, 8, 0, 0, 0, 0, 0, 1, 25884212764212336038059580415162309559189, 7424571716137844090541455647614151689677⟩,
  ⟨5, 12, 3, 0, 0, 0, 0, 1, 4442397615408026632121685232687743147666, 6624444257954144512534905575349733735464⟩,
  ⟨6, 2, 1, 1, 0, 0, 0, 2, 2403250328514613247500682577602159883509, 29429311583770532773284629903680702569605⟩,
  ⟨6, 6, 0, 1, 0, 0, 0, 2, 39516879138172879494841858107819058941195, 23591191564857525760547636156133398571380⟩,
  ⟨8, 2, 0, 3, 0, 0, 0, 1, 12359875395642127056884977669606711542045, 42389107321266454676020853852332220241591⟩,
  ⟨8, 2, 2, 3, 0, 0, 0, 1, 12625241316825933761962969516739142002552, 23323484678898634270021712281242771147397⟩,
  ⟨8, 6, 0, 3, 0, 0, 0, 1, 40949087586647704597179389256049624390416, 28392984306524342314992216152959821079194⟩,
  ⟨8, 6, 2, 3, 0, 0, 0, 1, 32517759604697149819237884563860623894808, 17845139806363815817175052897185413903319⟩,
  ⟨8, 11, 1, 3, 0, 0, 0, 1, 20081603978943467636296399440451542233924, 22588412431202338806735284598915283468428⟩,
  ⟨8, 11, 3, 3, 0, 0, 0, 1, 40496510856818037723098777042149450246700, 24368192752582207852474275857055056696235⟩,
  ⟨8, 15, 1, 3, 0, 0, 0, 1, 40750189666722360966701657834834466841825, 3067390595385238279666830420990392058587⟩,
  ⟨8, 15, 3, 3, 0, 0, 0, 1, 13370330905817454476826443646207606543777, 99050426246330390425571429179741840320⟩,
  ⟨9, 5, 1, 0, 0, 0, 0, 1, 14970723337822589253036633026212945637456, 13361709075645144686546311664631592913527⟩,
  ⟨9, 5, 3, 0, 0, 0, 0, 1, 698631011421020247842478281023191553970, 22297892915073522437373125684085776766086⟩,
  ⟨9, 10, 1, 0, 0, 0, 0, 1, 32119658963317412474792436655078733182002, 34154130791044791071466404866115640893396⟩,
  ⟨9, 10, 3, 0, 0, 0, 0, 1, 26428690759070963012612987434997622682947, 24994886061685275089537892414703459159851⟩,
  ⟨9, 11, 0, 0, 0, 0, 0, 1, 12540661233423393279740455104862524598460, 7998632423036604698691367982470702196143⟩,
  ⟨9, 11, 2, 0, 0, 0, 0, 1, 28724201089831907197235183549800406510720, 15758054519610427966814361870980129507754⟩,
  ⟨9, 14, 1, 0, 0, 0, 0, 1, 9375274890901289147535196486665822195503, 2627998026139340939252078033760557222266⟩,
  ⟨9, 15, 0, 0, 0, 0, 0, 1, 29311593676555580540150657001440284690265, 32661401803475729117103389539112794733554⟩,
  ⟨9, 15, 2, 0, 0, 0, 0, 1, 13570407753878795565285974676168086041589, 22186917036226911211117458753045899254310⟩,
  ⟨10, 1, 0, 1, 0, 0, 0, 2, 28171148503387762548831882227392176367972, 28676272406233754209490896104054019075950⟩,
  ⟨10, 1, 2, 1, 0, 0, 0, 2, 28146469363711076269749288088122477415207, 28884932876913431363777820901528856606132⟩,
  ⟨10, 2, 1, 1, 0, 0, 0, 2, 5174283545532954133368889889677443645335, 19984278812108544991867180401486756880477⟩,
  ⟨10, 3, 1, 1, 0, 0, 0, 2, 17437579812907468533972016414914710533551, 5538516685003387302581577317526600476219⟩,
  ⟨10, 3, 3, 1, 0, 0, 3, 4, 4011710718300642362396022787228096694681, 35611452800232151789274155602800479835821⟩,
  ⟨10, 5, 0, 1, 0, 0, 0, 2, 24732444677676727327859107352132859231142, 28109884636882675592061636367547410871019⟩,
  ⟨10, 5, 2, 1, 0, 0, 0, 2, 32627517812285532558786042923803910401983, 6488723265505990525806108370730105485451⟩,
  ⟨10, 6, 3, 1, 0, 0, 2, 3, 13440575612037788550650264476444861942470, 4400713319111214212216294362211051954591⟩,
  ⟨10, 7, 1, 1, 0, 0, 0, 4, 16448556518673768230802922638561109607155, 12726166484384087255632129320123716245990⟩,
  ⟨10, 7, 3, 1, 0, 0, 2, 5, 13705964757190964927519548273008931375739, 41241555385073460020471209039730799866795⟩,
  ⟨10, 8, 1, 1, 0, 0, 0, 2, 26996013562907681439894362297152974027957, 35115165791712067301497474454411245285093⟩,
  ⟨10, 13, 3, 1, 0, 0, 2, 5, 13356280626901049690523091774527294551309, 150368939224357754297414875871165734386⟩,
  ⟨11, 0, 0, 0, 0, 0, 0, 1, 14816972589642147871800068619368272160531, 43442612509084980120544589898378279428980⟩,
  ⟨11, 0, 2, 0, 0, 0, 0, 1, 21948355373955136001042862161464343318241, 39480175817672256265413143671084166602273⟩,
  ⟨11, 1, 1, 0, 0, 0, 0, 1, 34564015369869364612662398756678699585098, 14741883650723803445156919200613159595408⟩,
  ⟨11, 1, 3, 0, 0, 0, 0, 1, 13158935037060919767747335883042513768147, 29043846647039513429837266554598996487334⟩,
  ⟨11, 2, 1, 0, 0, 0, 0, 1, 17447079800888521276105908550704896684281, 39233596175152703603531936632880049323507⟩,
  ⟨11, 2, 3, 0, 0, 0, 0, 1, 401474921432152305530453030483620669353, 43004779305867259964141879655157118708109⟩,
  ⟨11, 4, 0, 0, 0, 0, 0, 1, 36682886985953417913318959865360091457406, 34168014748946983515186235296794414183811⟩,
  ⟨11, 4, 2, 0, 0, 0, 0, 1, 12492144405785898348301309043499596286751, 25603160054100670993506474395479251286852⟩,
  ⟨11, 5, 1, 0, 0, 0, 0, 1, 2542975208883282147843043493592561237991, 20783384056700849889413328106379143596480⟩,
  ⟨11, 5, 3, 0, 0, 0, 0, 1, 36641006791298026193747084837280603498930, 37173290094393780751946017283881315116583⟩,
  ⟨11, 6, 1, 0, 0, 0, 0, 1, 25835646348259378946976435339915677958209, 22840365028582045997031134285026288766858⟩,
  ⟨11, 6, 3, 0, 0, 0, 0, 1, 39068089993986037869110161992495988755831, 2285163772209109764963114041531469421755⟩,
  ⟨11, 9, 0, 0, 0, 0, 0, 1, 11411002569537832292885686614204205920070, 9473552180707070980731254482522671834855⟩,
  ⟨11, 9, 2, 0, 0, 0, 0, 1, 9157740043595940312171314010136597501310, 34972308697510603093565104922489064536967⟩,
  ⟨11, 13, 0, 0, 0, 0, 0, 1, 32116362524693810232801848745775325032278, 38725285005648680602099715135301756003394⟩,
  ⟨11, 13, 2, 0, 0, 0, 0, 1, 13425434626805104644030122458195067032522, 39489509425875287840098112126607335367017⟩,
  ⟨12, 0, 2, 2, 0, 0, 0, 2, 29676620866746151604895917209981871781886, 1934740620249361248889651670201016020986⟩,
  ⟨12, 2, 2, 2, 0, 0, 0, 2, 4322669225065812641193422935269345861829, 14606276179897499596263715052325533693425⟩,
  ⟨12, 4, 1, 2, 0, 0, 0, 2, 5557669311639764826309156471404491310377, 108505461496881808055250762802408109682⟩,
  ⟨12, 6, 3, 2, 0, 0, 2, 3, 6724680518245744391575988210477486339302, 19050024572066580780412510472208204888298⟩,
  ⟨15, 1, 1, 0, 0, 0, 0, 1, 39263026494126233294535826508178009664312, 24925167886156460163626549975691584876790⟩,
  ⟨15, 1, 3, 0, 0, 0, 0, 1, 11963920851292814142198410237023557548567, 27329725594757851684979984044375497771661⟩,
  ⟨15, 5, 0, 0, 0, 0, 0, 1, 34926953948302447495437445801704335657116, 5279084150416248851191399576669253848251⟩,
  ⟨15, 5, 2, 0, 0, 0, 0, 1, 25174367655340937617673366465914261642580, 19829704996740772832077891772441603113962⟩
]

private def chartsPart0 : List Chart_B5 := [
  ⟨2, [0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[796215477126, 10551682]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[3151083472008, 10551682]⟩,
  ⟨2, [0, 16, 2, 16, 16, 1, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [0, 16, 16, 3, 16, 1, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[17012578650033046, 17012578650033046]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[2250154873121, 2077542453795]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[2527734075937, 5446301399901102626]⟩,
  ⟨2, [0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16], #[2389176993936, 1800502265742]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3], #[403260767556389, 109893679]⟩,
  ⟨2, [0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16], #[27229344586140566, 32335476585532310]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16], #[109893937, 116234287]⟩,
  ⟨2, [0, 16, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 3], #[40142992, 44369806]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 1, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16, 1, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 2, 16], #[17012578650033046, 17012578650033046]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[796215477126, 10551682]⟩,
  ⟨2, [16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[23233672, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[27460486, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[3151083472008, 10551682]⟩,
  ⟨2, [16, 1, 16, 3, 0, 16, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 1, 2, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[16449628696611734, 16449628696611734]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[2215795134753, 2077542453795]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[5446301399901102625, 2527734075810]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3], #[2389176993936, 1800502265742]⟩,
  ⟨2, [16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16], #[403260767556389, 109893679]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16], #[27229344584043414, 32335476583435158]⟩,
  ⟨2, [16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16], #[109893937, 116234287]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 2, 16, 16, 1, 16, 3, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 2, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3], #[5446301399901102629, 5446301399901102630]⟩,
  ⟨2, [16, 16, 16, 3, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16], #[135241402, 126803128]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 3, 16, 1, 2, 16, 16, 16, 16, 16], #[16449628696611734, 16449628696611734]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16], #[796215477126, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3], #[23233672, 10551682]⟩,
  ⟨2, [16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16], #[27460486, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16], #[3151083472008, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 2, 16, 16, 1, 16, 3], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 1, 2, 16], #[17012578650033046, 17012578650033046]⟩,
  ⟨2, [16, 16, 2, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 1, 16, 16], #[2250154873121, 2077542453795]⟩,
  ⟨2, [16, 16, 16, 3, 16, 16, 2, 16, 0, 16, 16, 16, 16, 1, 16, 16], #[5446301399901102625, 2527734075810]⟩
]

private def chartsPart1 : List Chart_B5 := [
  ⟨2, [16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16], #[2389176993936, 1800502265742]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16], #[398897080783653, 109893679]⟩,
  ⟨2, [16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16], #[27229344586140566, 32335476585532310]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[109893937, 116234287]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 16, 3, 0, 16, 2, 16, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 16, 3, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16], #[5446301399901102629, 5446301399901102630]⟩,
  ⟨2, [16, 16, 2, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[137338554, 126803128]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 2, 16, 0, 16, 16, 3, 16, 16, 16, 16], #[17012578650033046, 17012578650033046]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3], #[796215477126, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16], #[3151083472008, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 3, 0, 16, 2, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 2, 16, 0, 16, 16, 3], #[16449628696611734, 16449628696611734]⟩,
  ⟨2, [16, 16, 16, 3, 16, 16, 2, 16, 16, 1, 16, 16, 0, 16, 16, 16], #[2215795134753, 2077542453795]⟩,
  ⟨2, [16, 16, 2, 16, 16, 16, 16, 3, 16, 1, 16, 16, 0, 16, 16, 16], #[2527734075937, 5446301399901102626]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16], #[2389176993936, 1800502265742]⟩,
  ⟨2, [16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16], #[398897080783653, 109893679]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3], #[27229344584043414, 32335476583435158]⟩,
  ⟨2, [16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16], #[109893937, 116234287]⟩,
  ⟨2, [16, 1, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 2, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 0, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 0, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 1, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 3], #[16449628696611734, 16449628696611734]⟩,
  ⟨2, [0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[10551682, 19006342]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[3151083472008, 10551682]⟩,
  ⟨2, [0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[67505046, 59165977]⟩,
  ⟨2, [0, 16, 16, 1, 16, 3, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[63310742, 59165977]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[403303511231382, 59165977]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[63310742, 59165977]⟩,
  ⟨2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16], #[109893937, 116234287]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3], #[403260767556389, 109893679]⟩,
  ⟨2, [0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16], #[384534439334177, 230463749296417]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16], #[109893937, 116234287]⟩,
  ⟨2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3], #[150053572, 162735562]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16], #[314685149221153, 332415856349473]⟩
]

private def chartsPart2 : List Chart_B5 := [
  ⟨2, [16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[10551682, 19006342]⟩,
  ⟨2, [16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[23233672, 10551682]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[10551682, 19006342]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[3151083472008, 10551682]⟩,
  ⟨2, [16, 1, 0, 16, 16, 3, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[65407894, 59165977]⟩,
  ⟨2, [16, 1, 0, 16, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[61213590, 59165977]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[61213590, 59165977]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3], #[109893937, 116234287]⟩,
  ⟨2, [16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16], #[403260767556389, 109893679]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16], #[380136392823073, 230463749296417]⟩,
  ⟨2, [16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16], #[109893937, 116234287]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 3, 16, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 0, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3], #[150053572, 2596998877989]⟩,
  ⟨2, [16, 16, 0, 16, 16, 3, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 3, 16, 1, 16, 16, 2, 16, 16, 16], #[314685149221153, 332415856349473]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16], #[10551682, 19006342]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3], #[23233672, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16], #[10551682, 19006342]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16], #[3151083472008, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3], #[65407894, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 3, 2, 16], #[63310742, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 16, 3, 0, 16, 16, 1, 16, 16, 16, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 16, 3, 2, 16, 0, 16, 16, 1, 16, 16, 16, 16], #[63310742, 59165977]⟩,
  ⟨2, [16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16], #[109893937, 116234287]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16], #[398897080783653, 109893679]⟩,
  ⟨2, [16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16], #[371340299784481, 230463749280033]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[109893937, 116234287]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 16, 3, 0, 16, 16, 16, 2, 16, 16, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 16, 1, 16, 3, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16], #[150053572, 2596998877989]⟩,
  ⟨2, [16, 16, 16, 1, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 2, 16, 0, 16, 16, 16, 16, 3, 16, 16], #[314685149204769, 332415856333089]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3], #[10551682, 19006342]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16], #[3151083472008, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 3, 2, 16], #[67505046, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 2, 16, 16, 3], #[61213590, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 16, 3, 2, 16, 16, 1, 0, 16, 16, 16, 16, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 16, 3, 16, 1, 0, 16, 16, 16, 16, 16], #[61213590, 59165977]⟩
]

private def chartsPart3 : List Chart_B5 := [
  ⟨2, [16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16], #[109893937, 116234287]⟩,
  ⟨2, [16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16], #[398897080783653, 109893679]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3], #[375738346295585, 230463749280033]⟩,
  ⟨2, [16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16], #[109893937, 116234287]⟩,
  ⟨2, [16, 1, 16, 16, 16, 3, 16, 16, 16, 16, 0, 16, 16, 16, 2, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 0, 16, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 0, 16, 16, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3], #[314685149204769, 332415856333089]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16], #[10551682, 27461002]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[3151083472008, 10551682]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[59116438, 2458416435231]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16, 16, 16], #[59116438, 1973638909725]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[403303511231382, 59165977]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[63310742, 59165977]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[1592712089889, 1523459969571]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[2250154873121, 2077542453795]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16, 16, 16], #[1904382562849, 6300212258382026658]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[2527734075937, 5446301399901102626]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3], #[92984617, 97211431]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 2, 16], #[31201542452041775, 31201542452041775]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[10551682, 27461002]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16], #[27460486, 10551682]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[10551682, 19006342]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[3151083472008, 10551682]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16, 16, 16], #[59116438, 2458416435231]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[59116438, 1973638909725]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[61213590, 59165977]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3], #[1592712089889, 1523459969571]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 3, 16, 16], #[2250154873121, 2077542453795]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16], #[1904382562849, 6228154664344098722]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 3, 16, 16, 2, 16, 16, 16], #[2527734075937, 5446301399901102626]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[92984617, 97211431]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[131030587, 137272504]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 3, 16, 16, 16, 16, 2, 16], #[43683994942939844, 43683994942939844]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[31201542452041775, 31201542452041775]⟩
]

private def chartsPart4 : List Chart_B5 := [
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[10551682, 27461002]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[27460486, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16], #[10551682, 19006342]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[3151083472008, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3], #[57019286, 2458416435231]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16], #[57019286, 1973638909725]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 3, 2, 16, 16, 16, 16, 16], #[61213590, 59165977]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16, 16], #[1592712089889, 1523459969571]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[2215795134753, 2077542453795]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[6084039476268242849, 1904382562722]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[5446301399901102625, 2527734075810]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[92984617, 97211431]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 2, 16], #[131030587, 135175352]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[43683994942939844, 43683994942939844]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[31201542452041775, 31201542452041775]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3], #[10551682, 27461002]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16], #[3151083472008, 10551682]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[57019286, 2458416435231]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[57019286, 1973638909725]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 0, 16, 16, 3, 2, 16, 16, 16, 16, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 0, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[63310742, 59165977]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[1592712089889, 1523459969571]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 0, 16, 16, 3, 16, 16, 2, 16, 16, 16], #[2215795134753, 2077542453795]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[6156097070306170785, 1904382562722]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 0, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[5446301399901102625, 2527734075810]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 2, 16], #[92984617, 97211431]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[31201542452041775, 31201542452041775]⟩,
  ⟨2, [0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[35915662, 44370322]⟩,
  ⟨2, [0, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[35915662, 44370322]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[40142992, 44369806]⟩,
  ⟨2, [0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[67505046, 59165977]⟩,
  ⟨2, [0, 16, 16, 1, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[59165590, 63343768]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[403303511231382, 59165977]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[59165590, 63343768]⟩
]

private def chartsPart5 : List Chart_B5 := [
  ⟨2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16], #[126786744, 135257917]⟩,
  ⟨2, [0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3], #[2250154873121, 2077542453795]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 1, 16, 16, 2, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3], #[150053572, 162735562]⟩,
  ⟨2, [0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16], #[154280644, 332415315284257]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 16, 1, 16, 2, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[35915662, 44370322]⟩,
  ⟨2, [16, 0, 16, 1, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[35915662, 44370322]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[65407894, 59165977]⟩,
  ⟨2, [16, 0, 1, 16, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[59165590, 61246616]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[59165590, 61246616]⟩,
  ⟨2, [16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3], #[124689592, 137355069]⟩,
  ⟨2, [16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16], #[2215795134753, 2077542453795]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 2, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 1, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3], #[154280644, 332415315267873]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 3, 16, 16, 1, 16, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16], #[35915662, 44370322]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 3], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 3, 16, 0, 16, 1, 16, 16, 16, 16, 16], #[35915662, 44370322]⟩,
  ⟨2, [16, 16, 16, 16, 16, 2, 16, 3, 0, 16, 1, 16, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3], #[65407894, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 2, 3, 16], #[59165590, 63343768]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 16, 3, 0, 16, 16, 1, 16, 16, 16, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 16, 2, 3, 16, 0, 16, 16, 1, 16, 16, 16, 16], #[59165590, 63343768]⟩,
  ⟨2, [16, 16, 1, 16, 16, 16, 3, 16, 0, 16, 16, 16, 2, 16, 16, 16], #[126786744, 135257917]⟩,
  ⟨2, [16, 16, 1, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 2, 16, 16], #[2250154873121, 2077542453795]⟩,
  ⟨2, [16, 16, 1, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3, 16], #[2077274018597, 2216065717029]⟩,
  ⟨2, [16, 16, 1, 16, 16, 2, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[137338554, 126803128]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 16, 3, 0, 16, 16, 16, 2, 16, 16, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 3, 16, 0, 16, 16, 16, 16, 2, 16, 16], #[154280644, 332415315267873]⟩,
  ⟨2, [16, 16, 16, 1, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 16, 1, 16, 2, 16, 16, 0, 16, 16, 16, 16, 16, 3, 16], #[2527734076197, 2596994650917]⟩
]

private def chartsPart6 : List Chart_B5 := [
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3], #[35915662, 44370322]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 2, 16, 3, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 16, 16, 16, 2, 16, 3, 16, 0, 16, 1, 16, 16, 16, 16], #[35915662, 44370322]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 3, 16, 16, 0, 16, 1, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16], #[67505046, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 2, 16, 16, 3], #[59165590, 61246616]⟩,
  ⟨2, [16, 16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 16, 3, 16, 0, 1, 16, 16, 16, 16, 16], #[59165590, 61246616]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 16, 3, 16, 0, 16, 16, 16, 2, 16, 16], #[124689592, 137355069]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 3, 16, 16, 0, 16, 16, 2, 16, 16, 16], #[2215795134753, 2077542453795]⟩,
  ⟨2, [16, 16, 16, 1, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3], #[2042914280229, 2250425455397]⟩,
  ⟨2, [16, 16, 16, 1, 2, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16], #[135241402, 126803128]⟩,
  ⟨2, [16, 16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 1, 16, 16, 16, 16, 3, 16, 0, 16, 16, 2, 16, 16, 16], #[154280644, 332415315284257]⟩,
  ⟨2, [16, 16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 1, 16, 2, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3], #[2527734076197, 2596994650917]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16], #[35915662, 92984359]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16], #[2389176993936, 1800502265742]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[35915662, 44370322]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[40142992, 44369806]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[59116438, 2458416435231]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16], #[63392662, 1973638909464]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[403303511231382, 59165977]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[59165590, 63343768]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[1592716317477, 92984359]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[403260767556389, 109893679]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3, 16, 2, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3], #[92984617, 97211431]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16], #[109893679, 116234545]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16, 16, 2, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16], #[35915662, 92984359]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16], #[2389176993936, 1800502265742]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[35915662, 44370322]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16], #[59116438, 2458416435231]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[63392662, 1973638909464]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[59165590, 61246616]⟩
]

private def chartsPart7 : List Chart_B5 := [
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3], #[1592716317477, 92984359]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 3, 16], #[398897080783653, 109893679]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 2, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[92984617, 97211431]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[109893679, 116234545]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[35915662, 92984359]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[2389176993936, 1800502265742]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16], #[35915662, 44370322]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3], #[57019286, 2458416435231]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16], #[63392662, 1973638909336]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 2, 3, 16, 16, 16, 16, 16], #[59165590, 61246616]⟩,
  ⟨2, [16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16, 16], #[1592716317477, 92984359]⟩,
  ⟨2, [16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16], #[403260767556389, 109893679]⟩,
  ⟨2, [16, 16, 1, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[4647426656549362725, 4647426656549362726]⟩,
  ⟨2, [16, 16, 1, 16, 0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[5446301399901102629, 5446301399901102630]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[92984617, 97211431]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16], #[109893679, 116234545]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[43683994942939844, 43683994942939844]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[36303588077509816, 36303588077509816]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3], #[35915662, 92984359]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16], #[2389176993936, 1800502265742]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16], #[35915662, 44370322]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 16, 1, 2, 16, 3, 16, 16, 16, 16, 16], #[40142992, 44369806]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[57019286, 2458416435231]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[63392662, 1973638909336]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16], #[403303511231382, 59165977]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 1, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[59165590, 63343768]⟩,
  ⟨2, [16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16], #[1592716317477, 92984359]⟩,
  ⟨2, [16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 3, 16, 2, 16, 16, 16], #[398897080783653, 109893679]⟩,
  ⟨2, [16, 16, 16, 1, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[4719484250318855205, 4719484250318855206]⟩,
  ⟨2, [16, 16, 16, 1, 16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[5446301399901102629, 5446301399901102630]⟩,
  ⟨2, [16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16], #[92984617, 97211431]⟩,
  ⟨2, [16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[109893679, 116234545]⟩,
  ⟨2, [16, 16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[43683994942939844, 43683994942939844]⟩,
  ⟨2, [16, 16, 1, 16, 16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[36866538030931128, 36866538030931128]⟩
]

private def chartsPart8 : List Chart_B5 := [
  ⟨2, [0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16, 16], #[92984359, 97211689]⟩,
  ⟨2, [0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16], #[109893937, 116234287]⟩,
  ⟨2, [0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16], #[126786744, 135257917]⟩,
  ⟨2, [0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3], #[150053572, 162735562]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[1592712089889, 1523459969571]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16], #[116234287, 384465178792225]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[2250154873121, 2077542453795]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16], #[154280644, 332415315284257]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[1592716317477, 92984359]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[403260767556389, 109893679]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 3, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3], #[92984617, 97211431]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16], #[109893679, 116234545]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 3, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16], #[92984359, 97211689]⟩,
  ⟨2, [16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16, 16, 16], #[109893937, 116234287]⟩,
  ⟨2, [16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3], #[124689592, 137355069]⟩,
  ⟨2, [16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16], #[1592712089889, 1523459969571]⟩,
  ⟨2, [16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[116234287, 371271039242529]⟩,
  ⟨2, [16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16], #[2215795134753, 2077542453795]⟩,
  ⟨2, [16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[154280644, 332415315267873]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3], #[1592716317477, 92984359]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 3, 16], #[398897080783653, 109893679]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[92984617, 97211431]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[109893679, 116234545]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[1, 1]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16], #[92984359, 97211689]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3], #[109893937, 116234287]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 1, 16, 2, 16, 16, 16, 3, 16, 16, 16], #[126786744, 135257917]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3], #[1592712089889, 1523459969571]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16], #[116234287, 380067132281121]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 3, 16, 16], #[2250154873121, 2077542453795]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 3, 16, 16, 16], #[154280644, 332415315284257]⟩
]

private def chartsPart9 : List Chart_B5 := [
  ⟨2, [16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16], #[1592716317477, 92984359]⟩,
  ⟨2, [16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16], #[403260767556389, 109893679]⟩,
  ⟨2, [16, 16, 0, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[135257272, 2146805125925]⟩,
  ⟨2, [16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[150053572, 2596998877989]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[92984617, 97211431]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16], #[109893679, 116234545]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[131030587, 137272504]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[162734788, 158507974]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3], #[92984359, 97211689]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16], #[109893937, 116234287]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 16, 1, 16, 2, 16, 16, 16, 3, 16, 16], #[124689592, 137355069]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 16, 1, 2, 16, 16, 16, 3, 16, 16, 16], #[150053572, 162735562]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16], #[1592712089889, 1523459969571]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[116234287, 375669085753633]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16, 16], #[2215795134753, 2077542453795]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[154280644, 332415315267873]⟩,
  ⟨2, [16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16], #[1592716317477, 92984359]⟩,
  ⟨2, [16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16], #[398897080783653, 109893679]⟩,
  ⟨2, [16, 16, 16, 0, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[137354424, 2146803028773]⟩,
  ⟨2, [16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[150053572, 2596998877989]⟩,
  ⟨2, [16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16], #[92984617, 97211431]⟩,
  ⟨2, [16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[109893679, 116234545]⟩,
  ⟨2, [16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[131030587, 135175352]⟩,
  ⟨2, [16, 16, 16, 0, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[162734788, 158507974]⟩,
  ⟨3, [0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16, 16, 16, 16, 16], #[796215477642, 10551682, 900099998598, 900095771784, 900108453258, 10551682, 796223931270, 796219704456]⟩,
  ⟨3, [0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 4, 5, 6, 7], #[6607724728014964880, 10551682, 900099998598, 900095771784, 969375369876, 10551682, 796223931270, 796219704456]⟩,
  ⟨3, [0, 1, 16, 16, 4, 5, 16, 16, 16, 16, 2, 3, 16, 16, 6, 7], #[5882015795470943884, 10551682, 5736792437113242502, 34038455562978440, 367876188915340, 10551682, 323549962158982, 2250693887112]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 6, 7, 16, 16, 2, 3, 4, 5, 16, 16], #[1, 1, 1, 1, 1, 1, 1, 1]⟩,
  ⟨3, [0, 16, 2, 16, 4, 16, 6, 16, 16, 1, 16, 3, 16, 5, 16, 7], #[2458477725840, 1800502265742, 2596946036880, 5446221611689133966, 43683994873186964, 1800502266258, 2389176994452, 305816549542290]⟩,
  ⟨3, [0, 16, 2, 16, 16, 5, 16, 7, 16, 1, 16, 3, 4, 16, 6, 16], #[5155801484839372944, 305816549541774, 5446190580273531024, 1800502265742, 2666259450516, 697116366295666280850, 2389176994452, 3775926933284997522]⟩,
  ⟨3, [0, 16, 16, 3, 4, 16, 16, 7, 16, 1, 2, 16, 16, 5, 6, 16], #[29499429157735318, 1973604977558, 27229344586190105, 32335476585581849, 28364040586054937, 35172216585243929, 31201403901184918, 2146745846678]⟩,
  ⟨3, [0, 16, 16, 3, 16, 5, 6, 16, 16, 1, 2, 16, 4, 16, 16, 7], #[1773724903947277753364384662, 4356922312061488022, 27229344586190105, 529787852535433186585, 13248003487982046683778329, 35172216585243929, 3775918068474448790, 77333253236174224755606]⟩,
  ⟨3, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 4, 5, 6, 7], #[796215477642, 10551682, 900099998598, 900095771784, 900108453258, 10551682, 796223931270, 796219704456]⟩,
  ⟨3, [16, 16, 16, 16, 4, 5, 6, 7, 0, 1, 2, 3, 16, 16, 16, 16], #[6607724728014964880, 10551682, 900099998598, 900095771784, 969375369876, 10551682, 796223931270, 796219704456]⟩,
  ⟨3, [16, 16, 2, 3, 16, 16, 6, 7, 0, 1, 16, 16, 4, 5, 16, 16], #[40279593332524684, 10551682, 42548985332253574, 34038455562978440, 367876188915340, 10551682, 323549962158982, 2250693887112]⟩,
  ⟨3, [16, 16, 2, 3, 4, 5, 16, 16, 0, 1, 16, 16, 16, 16, 6, 7], #[98750722078013794456357, 10551682, 27460486, 23233672, 96371527842365271167781, 10551682, 27460486, 23233672]⟩,
  ⟨3, [16, 1, 16, 3, 16, 5, 16, 7, 0, 16, 2, 16, 4, 16, 6, 16], #[2458477725840, 1800502265742, 2596946036880, 5446221611689133966, 43683994873186964, 1800502266258, 2389176994452, 305816549542290]⟩,
  ⟨3, [16, 1, 16, 3, 4, 16, 6, 16, 0, 16, 2, 16, 16, 5, 16, 7], #[5155801484570937488, 305816549541774, 5446190580005095568, 1800502265742, 2666259450516, 697116366295397845394, 2389176994452, 3775926933016562066]⟩,
  ⟨3, [16, 1, 2, 16, 16, 5, 6, 16, 0, 16, 16, 3, 4, 16, 16, 7], #[29499429155638166, 1973602880406, 27229344586190105, 32335476585581849, 28364040586054937, 35172216585243929, 31201403899087766, 2146743749526]⟩,
  ⟨3, [16, 1, 2, 16, 4, 16, 16, 7, 0, 16, 16, 3, 16, 5, 6, 16], #[1676244634416261819451968406, 4356922312061488022, 27229344586190105, 529787852535433186585, 13248003487982046683778329, 35172216585243929, 3775918068474448790, 77333253236174224755606]⟩
]

private def chartsPart10 : List Chart_B5 := [
  ⟨3, [0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7, 16, 16, 16, 16], #[796215477126, 10551682, 32336099869459850, 40279041120634508, 28364386876244870, 10551682, 1038625375626, 1038625375884]⟩,
  ⟨3, [0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 4, 5, 6, 7], #[6607724728014964880, 10551682, 900099998598, 900095771784, 969375369876, 10551682, 796223931270, 796219704456]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 2, 3, 4, 5, 16, 16, 16, 16, 6, 7], #[31201196144936072, 10551682, 31201334657631626, 1731237463692, 1800481129608, 10551682, 1800489584010, 6608301017375884940]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 6, 7, 4, 5, 16, 16], #[1, 1, 1, 1, 1, 1, 1, 1]⟩,
  ⟨3, [0, 16, 2, 16, 16, 1, 16, 3, 4, 16, 6, 16, 16, 5, 16, 7], #[40142992, 44369806, 40142992, 44369806, 1592712089889, 97211431, 1523459969571, 92984617]⟩,
  ⟨3, [0, 16, 2, 16, 16, 1, 16, 3, 16, 5, 16, 7, 4, 16, 6, 16], #[39144275908774032, 82092004929874042832782, 89232056886021189044368, 82092004929874042832782, 31201473166068114, 715718573075825674900, 11421554545459153831758226, 715718573075825674900]⟩,
  ⟨3, [0, 16, 16, 3, 16, 1, 2, 16, 4, 16, 16, 7, 16, 5, 6, 16], #[17012578650033046, 17012578650033046, 11117110643265412318941215, 11117110643265412321054751, 89232202135971819966495, 89232202135971819982879, 17012578650033046, 17012578650033046]⟩,
  ⟨3, [0, 16, 16, 3, 16, 1, 2, 16, 16, 5, 6, 16, 4, 16, 16, 7], #[221659194127848447278024362902, 9137128349662772833160086, 13221975357836973828394265, 576271808865895894297, 576271808865895894297, 12919743902937714581228825, 9137128349662772831062934, 226610954284989968377891392406]⟩,
  ⟨3, [16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7], #[796215477126, 10551682, 32336099869459850, 40279041120634508, 28364386876244870, 10551682, 1038625375626, 1038625375884]⟩,
  ⟨3, [16, 16, 16, 16, 0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16], #[6607724728014964880, 10551682, 900099998598, 900095771784, 969375369876, 10551682, 796223931270, 796219704456]⟩,
  ⟨3, [16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 6, 7, 4, 5, 16, 16], #[31201196144936072, 10551682, 31201334657631626, 1731237463692, 1800481129608, 10551682, 1800489584010, 6608301017375884940]⟩,
  ⟨3, [16, 16, 2, 3, 0, 1, 16, 16, 4, 5, 16, 16, 16, 16, 6, 7], #[7115781307898451544232561695987772415269, 10551682, 23233672, 27460486, 7115781307898451544232561695987772415270, 10551682, 23233672, 27460486]⟩,
  ⟨3, [16, 1, 16, 3, 0, 16, 2, 16, 16, 5, 16, 7, 4, 16, 6, 16], #[40142992, 44369806, 40142992, 44369806, 1592712089889, 97211431, 1523459969571, 92984617]⟩,
  ⟨3, [16, 1, 16, 3, 0, 16, 2, 16, 4, 16, 6, 16, 16, 5, 16, 7], #[89232056886021189027984, 82092004929874042832782, 39144275906693264, 82092004929874042832782, 11421554545459153831741842, 715718573075825674900, 31201473163987346, 715718573075825674900]⟩,
  ⟨3, [16, 1, 2, 16, 0, 16, 16, 3, 16, 5, 6, 16, 4, 16, 16, 7], #[16449628696611734, 16449628696611734, 11117110643265412318941215, 11117110643265412321054751, 89232202135971819966495, 89232202135971819982879, 16449628696611734, 16449628696611734]⟩,
  ⟨3, [16, 1, 2, 16, 0, 16, 16, 3, 4, 16, 16, 7, 16, 5, 6, 16], #[209240954622416738313004518294, 9137128349662772833160086, 13221975357836973828394265, 576271808865895894297, 576271808865895894297, 12919743902937714581228825, 9137128349662772831062934, 214192714779558259412871547798]⟩,
  ⟨3, [0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7, 16, 16], #[10551682, 19006342, 27461002, 6316542239691166243, 10551682, 19006342, 27461002, 29499429187440929]⟩,
  ⟨3, [0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 4, 5, 16, 16, 6, 7], #[5882015795470943884, 5736792437113242502, 10551682, 34038455562978440, 367876188915340, 323549962158982, 10551682, 2250693887112]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 2, 3, 4, 5, 16, 16, 16, 16, 6, 7], #[31201196144936072, 10551682, 31201334657631626, 1731237463692, 1800481129608, 10551682, 1800489584010, 6608301017375884940]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 4, 5, 6, 7, 16, 16], #[1, 1, 1, 1, 1, 1, 1, 1]⟩,
  ⟨3, [0, 16, 16, 1, 2, 16, 16, 3, 4, 16, 16, 5, 6, 16, 16, 7], #[314678385707926, 59165977, 2458416435231, 2666259452967, 341273364269974, 59165977, 2666189705247, 2458477729065]⟩,
  ⟨3, [0, 16, 16, 1, 2, 16, 16, 3, 16, 5, 4, 16, 16, 7, 6, 16], #[67505046, 59165977, 1973647366449, 1973638909725, 67505046, 59165977, 2146794575919, 2146784005917]⟩,
  ⟨3, [0, 16, 16, 1, 16, 3, 2, 16, 4, 16, 16, 5, 16, 7, 6, 16], #[63310742, 59165977, 40279699113005603, 41413460143722527, 63310742, 59165977, 42549229621203233, 40278694879055903]⟩,
  ⟨3, [0, 16, 16, 1, 16, 3, 2, 16, 16, 5, 4, 16, 6, 16, 16, 7], #[845776856275371821974, 59165977, 808593981173754547997, 32336238447677987, 265922999094166, 59165977, 2146779778845, 622468081009071575329]⟩,
  ⟨3, [16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7], #[10551682, 19006342, 27461002, 6245047595606659619, 10551682, 19006342, 27461002, 29499429187440929]⟩,
  ⟨3, [16, 16, 0, 1, 16, 16, 2, 3, 4, 5, 16, 16, 6, 7, 16, 16], #[40279593332524684, 42548985332253574, 10551682, 34038455562978440, 367876188915340, 323549962158982, 10551682, 2250693887112]⟩,
  ⟨3, [16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7, 16, 16], #[31201196144936072, 10551682, 31201334657631626, 1731237463692, 1800481129608, 10551682, 1800489584010, 6608301017375884940]⟩,
  ⟨3, [16, 16, 0, 1, 2, 3, 16, 16, 4, 5, 16, 16, 16, 16, 6, 7], #[5882051258286694975, 27460486, 23233672, 10551682, 98751012577920466981669, 27460486, 23233672, 10551682]⟩,
  ⟨3, [16, 1, 0, 16, 16, 3, 2, 16, 16, 5, 4, 16, 16, 7, 6, 16], #[314678385707926, 59165977, 2458416435231, 2666259452967, 341273364269974, 59165977, 2666189705247, 2458477729065]⟩,
  ⟨3, [16, 1, 0, 16, 16, 3, 2, 16, 4, 16, 16, 5, 6, 16, 16, 7], #[65407894, 59165977, 1973647366449, 1973638909725, 65407894, 59165977, 2146794575919, 2146784005917]⟩,
  ⟨3, [16, 1, 0, 16, 2, 16, 16, 3, 16, 5, 4, 16, 6, 16, 16, 7], #[61213590, 59165977, 40279699113005603, 41413460143722527, 61213590, 59165977, 42549229621203233, 40278694879055903]⟩,
  ⟨3, [16, 1, 0, 16, 2, 16, 16, 3, 4, 16, 16, 5, 16, 7, 6, 16], #[799299708120908303254, 59165977, 808593981173754547997, 32336238447677987, 265922999094166, 59165977, 2146779778845, 576277474380899504417]⟩,
  ⟨3, [0, 16, 1, 16, 2, 16, 3, 16, 4, 16, 5, 16, 6, 16, 7, 16], #[35915662, 44370322, 92984359, 92984359, 35915662, 44370322, 1592716317477, 1592716317477]⟩,
  ⟨3, [0, 16, 1, 16, 2, 16, 3, 16, 16, 4, 16, 5, 16, 6, 16, 7], #[2458477725840, 43683994873186964, 1800502265742, 1800502266258, 2596946036880, 2389176994452, 5446221611689133966, 305816549542290]⟩,
  ⟨3, [0, 16, 1, 16, 16, 2, 16, 3, 4, 16, 5, 16, 16, 6, 16, 7], #[40142992, 44369806, 1592712089889, 97211431, 40142992, 44369806, 1523459969571, 92984617]⟩,
  ⟨3, [0, 16, 1, 16, 16, 2, 16, 3, 16, 4, 16, 5, 6, 16, 7, 16], #[2389176993936, 2596946037396, 1904386787730, 1904386787214, 5446292525617268880, 2666246769300, 697115231530946939282, 305816008443790]⟩,
  ⟨3, [0, 16, 16, 1, 2, 16, 16, 3, 4, 16, 16, 5, 6, 16, 16, 7], #[314678385707926, 59165977, 2458416435231, 2666259452967, 341273364269974, 59165977, 2666189705247, 2458477729065]⟩,
  ⟨3, [0, 16, 16, 1, 2, 16, 16, 3, 16, 4, 5, 16, 16, 6, 7, 16], #[1973647362966, 63393049, 1973643137048, 2146784005659, 2146794572694, 63393049, 2146779779096, 1973638909467]⟩,
  ⟨3, [0, 16, 16, 1, 16, 2, 3, 16, 4, 16, 16, 5, 16, 6, 7, 16], #[59165590, 63343768, 2527672782879, 42549160364855585, 59165590, 63343768, 40278764139630623, 41414395112870693]⟩,
  ⟨3, [0, 16, 16, 1, 16, 2, 3, 16, 16, 4, 5, 16, 6, 16, 16, 7], #[35173082310724502, 63393049, 2146779778587, 265925434283928, 32336238422313878, 63393049, 808593981173754547739, 1773724996906742317780078744]⟩
]

private def chartsPart11 : List Chart_B5 := [
  ⟨3, [16, 0, 16, 1, 16, 2, 16, 3, 16, 4, 16, 5, 16, 6, 16, 7], #[35915662, 44370322, 92984359, 92984359, 35915662, 44370322, 1592716317477, 1592716317477]⟩,
  ⟨3, [16, 0, 16, 1, 16, 2, 16, 3, 4, 16, 5, 16, 6, 16, 7, 16], #[2458477725840, 43683994873186964, 1800502265742, 1800502266258, 2596946036880, 2389176994452, 5446221611689133966, 305816549542290]⟩,
  ⟨3, [16, 0, 16, 1, 2, 16, 3, 16, 16, 4, 16, 5, 6, 16, 7, 16], #[40142992, 44369806, 1592712089889, 97211431, 40142992, 44369806, 1523459969571, 92984617]⟩,
  ⟨3, [16, 0, 16, 1, 2, 16, 3, 16, 4, 16, 5, 16, 16, 6, 16, 7], #[2389176993936, 2596946037396, 1904386787730, 1904386787214, 5446292525348833424, 2666246769300, 697115231530678503826, 305816008443790]⟩,
  ⟨3, [16, 0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7, 16], #[314678385707926, 59165977, 2458416435231, 2666259452967, 341273364269974, 59165977, 2666189705247, 2458477729065]⟩,
  ⟨3, [16, 0, 1, 16, 16, 2, 3, 16, 4, 16, 16, 5, 6, 16, 16, 7], #[1973647362966, 63393049, 1973643136920, 2146784005659, 2146794572694, 63393049, 2146779778968, 1973638909467]⟩,
  ⟨3, [16, 0, 1, 16, 2, 16, 16, 3, 16, 4, 5, 16, 6, 16, 16, 7], #[59165590, 61246616, 2527672782879, 42549160364855585, 59165590, 61246616, 40278764139630623, 41414395112870693]⟩,
  ⟨3, [16, 0, 1, 16, 2, 16, 16, 3, 4, 16, 16, 5, 16, 6, 7, 16], #[35173082310724502, 63393049, 2146779778587, 265925434283928, 32336238422313878, 63393049, 808593981173754547739, 1676252982149008036723200152]⟩,
  ⟨4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], #[12335481194007083511810192, 10551682, 900099998598, 900095771784, 969375369876, 10551682, 796223931270, 796219704456, 659935781883675411850, 40279041120634508, 697117500822824470672, 207095883529802544022039381902, 91611394101335770334602, 43683129128683148, 5010551401345698452, 202104523912749156476910094738, 483318647599263141919, 10551682, 12030925733160722790630278, 34038455571432584, 1800502268967, 10551682, 678530005789586211718, 35172562875434120, 483315243372727600522, 40278833368499852, 1461956527672155686140562713, 697110124675501313305, 1038631716234, 1038631716492, 1422987782556606921592671126, 1422990162337981641368406934, 6027154928959850640, 10551682, 900099998598, 900095771784, 969375369876, 10551682, 796223931270, 796219704456, 35172839869121930, 771492285346927052428, 84472651664917352958096, 659942590613795129230, 32336099877913994, 12335481189587083535353484, 43683994913344148, 11726333091629481142536594, 197112851355242713314264403999, 10551682, 1731229008774, 604166041046132278408, 11117092046156941989925669, 10551682, 28364456132592518, 529791256831210275976, 511202667030661924234, 43682990624441996, 464725518599183584537, 641338681586144955673, 1038631716234, 1038631716492, 3775926935992273814, 3229532028322916421789411610856342]⟩
]

private def charts : List Chart_B5 := chartsPart0 ++ chartsPart1 ++ chartsPart2 ++ chartsPart3 ++ chartsPart4 ++ chartsPart5 ++ chartsPart6 ++ chartsPart7 ++ chartsPart8 ++ chartsPart9 ++ chartsPart10 ++ chartsPart11

private def point4 (i : Fin 16) : Bits 4 := point i.val

private def shifted (s i : Fin 16) : Fin 16 := Fin.ofNat 16 (s.val ^^^ i.val)

private theorem point_shifted (s i : Fin 16) : point4 (shifted s i) = point4 i + point4 s := by
  revert s i
  decide +kernel

private def parity (x : ℕ) : ℕ := ((x &&& 1) + (x >>> 1 &&& 1) +
    (x >>> 2 &&& 1) + (x >>> 3 &&& 1)) % 2

private theorem parity_dot (m i : Fin 16) :
    parity (m.val &&& i.val) = (point4 m ⬝ᵥ point4 i).val := by
  revert m i
  decide +kernel

private def rotateDigit (phase d : ℕ) : ℕ :=
  if d = 0 then 0 else (d - 1 + phase) % 4 + 1

private theorem decode_rotate (t : ZMod 4) (b : ZMod 2) (d : Fin 5) :
    decode (rotateDigit (t.val + 2 * b.val) d.val) =
      (256 : F) ^ t.val * (-1 : F) ^ b.val * decode d.val := by
  revert t b d
  decide +kernel

private def shiftPhase (m : Measurement_B5) (i : Fin 16) : ℕ :=
  m.phase.val + 2 * parity (m.mask.val &&& i.val)

private def fixedCheck (m : Measurement_B5) (ds : Array ℕ) : Bool :=
  (List.finRange 16).all fun i =>
    ds[i.val]! == rotateDigit (shiftPhase m i) ds[(shifted m.shift i).val]!

private theorem fixedCheck_sound {m : Measurement_B5} {ds : Array ℕ} {u : Ket F 4}
    (h : fixedCheck m ds = true)
    (hb : ∀ i : Fin 16, ds[i.val]! < 5)
    (he : ∀ i : Fin 16, u (point4 i) = decode ds[i.val]!) :
    O2M2.pauliLinear 256 m.cut.label.1 m.cut.label.2 u = u := by
  funext x
  obtain ⟨i, rfl⟩ := points4 x
  change (256 : F) ^ m.phase.val *
      (-1 : F) ^ (point4 m.mask ⬝ᵥ point4 i).val * u (point4 i + point4 m.shift) =
    u (point4 i)
  rw [← point_shifted, he, he, ← decode_rotate _ _ ⟨_, hb _⟩, ← parity_dot]
  exact congrArg decode (beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange _))).symm

private def crossCount (dim : ℕ) : ℕ := 2 ^ (dim * (dim - 1) / 2)

private def linearPhaseTable (dim : ℕ) : ℕ :=
  match dim with
  | 0 => 0
  | 1 => 272225893515623260761976730833001644032
  | 2 => 9884972120066389620584330175327311738994382220768199411923907992383274547809692420306577880055207984616666829358711256365363828164392788299578588522348544
  | 3 => 13600412410395381911987312105929712135534319659759499709490926379631495797186506745973425021541591374645397412929264456843060861481654998828927294429963540782096393515397479553276544452654233760249880113344843935773105718785146427564634086045943723742886659543890031182678868166477275749083917692710313160329438150749592398929279068362925268832695953047309320320868102455907100905213186709914423925656464659190027274211233683124257049153302406013460228390410226155805528746305048385498577665505807402549679165151279781900848850944499312715927849756251975809673158420621981976614102399885134433667965132990256280240128
  | 4 => 95524026361002266652793479452467942894668272453163067106047413779251998821112911342837873003541721269518748017667278325436760196211069507301369715322558535258913493544479673270736801348170413788928701026690967310853629320212837780717137148008685050570705618217177750099361443618022545089425819366534174741412823177503097508436053989885194019903404327530066156625351497745328258755188660046205266776180343629309364777113167412589597293643171651950742054845727113928486832005291970598288299195395582646625600974938757522082155402702637048857320142913038553603761527917678265005697597393397417776945666439837985810956438561816417329552941534262816558381003833421763429652192347079228763853067556629929016766926373903077277728742557533578596018124320861113942022280199147001168857303263487640498576046428062476577170384681907463039171237036855819095729899658235552267997782958218163696706734798846272661131618542143880883452750484343892340242191544132811905745800002640703759298000661092667548451538708043330848753029636518742020211092962340297352239924592893740481320525269207220104080941278960253767624879129141435034228264135788487482111586294520189831898425703720783451956654457270672201981435912249143695290114940689803422307253225146219696450844538920895107744498192184817407348051879511783580053537201081246848846865954079294426891273650933574539546627354571915589927588358844794515792737757184375154009760606635484667964626160956495574422807849441840634713977738095194056223552276685679925872131166668046878635958717107144906521448317017550695897943712216156025206992490143337836496227682284096447415266005713433518479516914708613526543726712092811274228016759976498147003476488035598564664165060853709151375438599071511250999204681580922756067196905665519318304205735022453586199423603959173776454574262757167821661326812082196202440833621655921544861880929451365754332531136940183517125937119549573431107774289349721089353791631399419892093880864292122953929217979692629256943058439800989408721377989883180364831719162704639058519685408420922402107733962334087884705745507519470615561447104388199355829934961134642329292550498997888988143097133263934216712786569381229206443498073652843807245468454438507546639217291705159506295600246356748477820968016558651310406020297139797453006473488846157931267116550489527259316365192205895652892766429666627198908312224772583980944449440742727526681529562772289151509407332788744435081106464714623542175716109111525376
  | _ => 0


private def cachedLinear (dim phase active : ℕ) : ℕ :=
  (linearPhaseTable dim >>> (2 * (16 * phase + active))) % 4

private theorem checkedLinear (d : Fin 5) (a : Fin (4 ^ d.val)) (t : Fin 16) :
    cachedLinear d.val a.val t.val =
      fastPhase d.val a.val 0 t.val := by
  revert a t
  fin_cases d <;> decide +kernel

private def crossPhaseTable (dim : ℕ) : ℕ :=
  match dim with
  | 0 => 0
  | 1 => 0
  | 2 => 9259542121117908992
  | 3 => 76215877934752376595964271417794406824121076251447894266583616024884593819648
  | 4 => 5385177273267617116360629441115648464383395328481264781392935176979391520756304058024517153675986615391127941196258929058861507602005281397678376899429286588440861350452876016459100718896725504545453020686947843649450729785134420452341925938338459972590732928772973836113934315330052561156618785101842807629205837925975458689996205203974525811911034140450559167927831391235335465752396884790074598990371842120794050976124607213085128970177514049368317019519209904521126835862027039599937175879033889696491250114507864562250289115242017148838570004855704813192604026078150306238148895171112319287388416430072615927808
  | _ => 0


private def cachedCross (dim phase active : ℕ) : ℕ :=
  (crossPhaseTable dim >>> (2 * (16 * phase + active))) % 4

private theorem checkedCross (d : Fin 5) (a : Fin (crossCount d.val)) (t : Fin 16) :
    cachedCross d.val a.val t.val =
      fastPhase d.val 0 a.val t.val := by
  revert a t
  fin_cases d <;> decide +kernel

private theorem fastPhase_split (dim l c t : ℕ) :
    fastPhase dim l c t = (fastPhase dim l 0 t + fastPhase dim 0 c t) % 4 := by
  simp only [fastPhase, crossTerm, linearTerm, Nat.zero_div, Nat.zero_mod, Nat.zero_testBit]
  simp only [Bool.and_false, Bool.false_eq_true, ite_false, ite_self, Nat.add_zero, Nat.zero_add,
    Nat.mul_zero, Nat.add_mod_mod, Nat.mod_add_mod]

private def fastAmplitude (dim l c t : ℕ) : ℕ :=
  if t < 16 then (cachedLinear dim l t + cachedCross dim c t) % 4 + 1 else 0

private theorem fastAmplitude_eq {dim l c : ℕ} (hd : dim < 5) (hl : l < 4 ^ dim)
    (hc : c < crossCount dim) (t : ℕ) : fastAmplitude dim l c t = amplitude dim l c t := by
  unfold fastAmplitude amplitude
  split
  next ht =>
    rw [checkedLinear ⟨dim, hd⟩ ⟨l, hl⟩ ⟨t, ht⟩,
      checkedCross ⟨dim, hd⟩ ⟨c, hc⟩ ⟨t, ht⟩, ← fastPhase_split]
  next => rfl

private def measurementArray : Array Measurement_B5 := measurements.toArray

private def packedActions : ℕ := 31429456867122756170140481081825836028531392228000020979628599609276432221115850140485459002798169074103526628287838978183910317064555074282277869001197063650222273499006553199710315907569438251395972217006155153599526732738353732363139998695782760337792893467507336026669902824530157219451916662557788435921066360573450606909958746190297728765275536583567820601576264185264191112636647757815100364191596503601346835948638972742069480547295705696309982132975165502043429803099175168519932962891203351549143097204166888280294687546762063520631898513293302525284779376141056180079081788728081795804710156359442543820359462387490212622353966290470074441226942208098399848511682667602813052603677217692827073364835554975529616952875093916048338913914279696887587702041349862772224824240839379863332155591915967082281764514504480898957320281872537545433074290100630008205741468391097464603624160959857309225250904952266182069349546079761160138472730357899453853664498792421359942620960181947959675665994769030515232665190785837248110311943416243228529464643751167240572845948097363980543615291643769200785845789734240846547461069519358147437245032300667798111233589408998129321779169306987513356175516504061409978260408256696228946125767641865014026926647754398593796622807838617417535430984407277688056260867727542511447963185244095005406378890040464058805514275432624010371800601270547387562120409818920097974063168999394456634998775074254668886582005596268922457635351855521433773163862566083163527166588008706515357570892709634906161444404828595116986650871480998271182535268938784378875655980940649715409076404318876376336364282594423127684256547061429657529693545444777158881008654895887962938549281686778161404345793221809938006297555817289130192577522718850196407988232274701749813453509416114872577973851219280087294038413474037211379282762191294381479091480313119213959288184281633703972575230915693858779039789010433313663843654366463084039642776106219354456018105013486726772039229697707323387030245032722232771071285221197801755264502037665218305319530250736915807496502106133363445854890414392830919809387246331873196669681402423526957072748929951712016105708386325450608572552811316617373973735248837615999338733418479724336910210154581392385975974593631932478749532211241428641274410114693050317285108692363131247473482253302625983303282936608133047635944500118434780752764456898858882896715360477146989800256845484901966773665753939924993532771953376613569178124351787616810080761991211369682541434107149346986339157150129699162371127772331949388773188520575475024746183521779264948807808443716691895004415739630067776

private def actionCode (index pos : ℕ) : ℕ :=
  (packedActions >>> (6 * (16 * index + pos))) % 64

private def fastFixedCheck (index : ℕ) (ds : Array ℕ) : Bool :=
  (List.finRange 16).all fun i =>
    let action := actionCode index i.val
    ds[i.val]! == rotateDigit (action / 16) ds[action % 16]!

private theorem actionCode_correct (index : Fin 91) (pos : Fin 16) :
    actionCode index.val pos.val % 16 =
        (shifted measurementArray[index.val]!.shift pos).val ∧
      actionCode index.val pos.val / 16 = shiftPhase measurementArray[index.val]! pos % 4 := by
  revert index pos
  decide +kernel

private theorem rotate_mod (a d : ℕ) : rotateDigit (a % 4) d = rotateDigit a d := by
  unfold rotateDigit
  split
  · rfl
  · rw [Nat.add_mod_mod]

private theorem fastFixedCheck_eq (idx : ℕ) (hi : idx < measurementArray.size) (ds : Array ℕ) :
    fastFixedCheck idx ds = fixedCheck measurementArray[idx]! ds := by
  unfold fastFixedCheck fixedCheck
  congr 1
  funext i
  have hk := actionCode_correct ⟨idx, hi⟩ i
  simp only [hk.1, hk.2, rotate_mod]

private theorem checkAt_sound {row : Chart_B5} {l c idx : ℕ} {u : Ket F 4}
    (hdim : row.dim < 5) (hl : l < 4 ^ row.dim) (hcross : c < crossCount row.dim)
    (hi : idx < measurementArray.size)
    (hf : fastFixedCheck idx ((row.coords.map (fastAmplitude row.dim l c)).toArray) = true)
    (he : sample u = (row.coords.map (amplitude row.dim l c)).map decode) :
    ∃ m ∈ measurements, O2M2.pauliLinear 256 m.cut.label.1 m.cut.label.2 u = u := by
  rw [fastFixedCheck_eq _ hi] at hf
  rw [show fastAmplitude row.dim l c = amplitude row.dim l c from
    funext (fastAmplitude_eq hdim hl hcross)] at hf
  let ds := row.coords.map (amplitude row.dim l c)
  have hs : ds.length = 16 := by
    have hlen : (sample u).length = 16 := List.length_ofFn
    rw [he, List.length_map] at hlen
    exact hlen
  refine ⟨measurementArray[idx]!, ?_, fixedCheck_sound hf ?_ ?_⟩
  · rw [getElem!_pos measurementArray idx hi]
    exact List.getElem_mem (l := measurements) (show idx < measurements.length from hi)
  · intro i
    have hii : i.val < ds.length := by rw [hs]; exact i.isLt
    change ds.toArray[i.val]! < 5
    simp only [getElem!_pos ds.toArray i.val (show i.val < ds.toArray.size by simpa using hii)]
    change ds[i.val] < 5
    have hm := List.getElem_mem hii
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
    rw [← ha]
    unfold amplitude
    split
    · have := fastPhase_bound row.dim l c a
      omega
    · decide
  · intro i
    have hii : i.val < ds.length := by rw [hs]; exact i.isLt
    rw [point4, ← read_sample u i, he]
    change (ds.map decode)[i.val]! = decode ds.toArray[i.val]!
    simp [hii]

private def chartUniverse4 : List (ℕ × List ℕ) :=
  (List.finRange 4).sublists.flatMap fun p => (shapes p).map (p.length, ·)

private def smallChart (_dim : ℕ) (coords : List ℕ) : Bool :=
  decide ((coords.filter (· < 16)).length ≤ 2)

private def allChartShapes : Bool :=
  let entries := charts.map fun row => (row.dim, row.coords)
  chartUniverse4.all fun (dim, co) => smallChart dim co || entries.contains (dim, co)

private theorem testGood : measurements.all goodMeasurement = true := by decide +kernel
private theorem testShapes : allChartShapes = true := by decide +kernel


private theorem allMeasurementsGood : measurements.all goodMeasurement = true := by
  decide +kernel

private theorem allShapesChecked : allChartShapes = true := by
  decide +kernel

/-- The three-qubit words in increasing order, packed into 24-bit fields. -/
private def packedAtlas : ℕ := 13801540735554601558400925805437635907566337140786553943098307159190690113547476134755610026785962460377713011056597765785377466039911400537045988223297559211032678509674542329175269134557683245844379066331654675845654985510959424927268383514012623863580377536918546154704864751203974108256028935520411176562334265937122374050328487438011739970382381698463926615843407984914525276877622801479568062174988423837463294385513876527259887325964207855839739046158911240143782958920944761390734980493177878550243535729186976135940250834547399609276406010658199034715303884609385022398500089555256490582078796976255153083297888598087890731237993307249744945448383333338286233773624941832468336371614297331936386478283949683443336867550988849191830984289777109669943796240779859602105071577900650696410821907005017305076951342887313899954273335756629440871444487240909173780664906478162202957475694346220619162961480923770837039099906340098815875971014629798497256458101925472409212837758784139172661512467976106296724160460085515110422979676864761121467890177414287702696024464770673812936716082294501123935200423233835300643727813353225068308224477707681547596936745093243419988542615361042656409439120648312113321924517151985729034952677706557099752940040470812313208430968205458292637308004485154822051588602429232681245857699699862227911640002708005643346238903025109650945493020038802828389891849157837576005877044869250091319177206889675452984055285841688993214568175463301535956610193848306740592109013455238019278542586989532119944463240731651403079322901716785054849353496503453203522257916475932551586316127509276081460305081195933576678817189375629706692525488984000095446718008116566174504896104862802580667244021671859746829660972906784344316765675903542149560662733023333122215433807184135566295376796207632684627598103325027454528509083609345084468377111871629234689527257704493458617180919404674837554984173258323855647126338513707084881926191399734086523317629185288086552025366830381897528671451407642306912161845828274081178154823240103608623833855309021926960871745354852526014519215006140987104676389220476076385535267923280282290672670179888415881165162376906266277287164251062089848866976746926638735204366970073972984693782808678994555163105397303955819004178198132403199075130101616363283172224461214659618008690635276980547247538812866335440343801651835584885071579744609912303982121392565544362897774345917399091197355302170553033511022019138243125400768222914668042194307553380255329610591115322175326936202323418587035365941425039838148411737289210965141656782061683097361017179539590431194972866969291929458789662904552530115886395832980845603696993829662750743939820333539582162279543906498847278266329787983088184894888433174236756958782407689526126733458479418855056749195854652505417585690415355217001626060581357667353947905140793953351954546972517693165106338368950370802088460799063946795517920038196014907951469639293683855162474491971824734744996248853351139251835396804753591294981849063761700121447090527120009248913661395236628656293167327087805338716996436935769235175093976805948704575212422834768170610506993371930748027211836615042246875487079761694546306588539504243256041718527592348384339441604968256982572354865576492231479980188408257511192665004556240269048964301144327830347654539070709075687937717752256341799552377169870355401456185352676435813196286182349950394228636184157884319118142273709520323996419712149407128303018483236287396284264919092545056351441433746922854283660937325261922414640176140566400658066962512933410597710278029635399072666550037870564241548194393536873998323755096434964614810613131609174948944884145284401963254652577566623730839219700391343797283945318478391671222625824445073096286334853593041952166612112581257006722114675422548829233948174941796133106680752342583037720968089435036193128379732683202430375112073966078519994722824815598543320805032521480101976798374451716678214622233774195917478933404517371874952949700135453709917217192576023635339177735788896547646225333089815561257495389866683525748834706021807270620648748837383161254903483366296614026307940328789219732885788686422798854056646271160428093538272695955530259782166129518400680024685393122702684365505951560311915084374038844951223556726794656651565868704329485713039832265820831626317118663125114743303485621506589654774002644351412040723007230161777183152620561851249459813230821229605611222546564657506419663749628503909129531703199553055301212119348540686973591846634536992998785495528017068507402318352368208910857199981893164561307629666144858414290867240683500514964178409005386169867577712625372375306757847115584309120638644682134103682524878225665845353287961661871059635306082307399115966587669055194951943640463031186314673171832983959448946264304954800976200476392559283627973138476514412074918014904049028621859589541743516861749616553603465672399878007970613245940895094546126164223805262323309121555495820716956562537916577123923560083031175170875738176020924379723171068451544785652278881906216686765935677699693081930894408184648610859570419861851583215098215112136798587947569866455727605864525077645724322232683686859031457745425529845645870787740345125818502938415811232220956682776425297805549272018792752449410688720416700859692772160892478550161464087487639285112870114951414399802077548754714170938983689440006317193734895819276016556090360105445573579717119166817578079501149294994168107122403940155153151762549381084224255898337097012485344194147179658124596730880935368135605952918573320577778091971367368188420062808782150732154287425251979002308379851135301947697642737204305995821066131668854533658588559032759022048335976977667705929588410718900246219668474957254907191454045991209654353723086459089614949941398707407095303156795139840991667596015146738580893935054996518806241391751185575739030847292632091851551105030709431517510758188906033438469722486316425877484836712898456465100952987464286361066339764306400307964690224023416321346537887144368315340166491223150354773651593023131350090814042362293963386252914274201923289454908497239507359213419738066364963158403036616796648341287974652539050016574481287901747305238854001320684045387255057404010909548661478612558990523688144237909164130426076573504891599467695279331551989021119962847657904752446323752386820194422874033297480696215310692128482929412081849881892170714356478034155999209582578086770865617426287557187705053679861599667812565625559511654154203640904162661226165528046573139893897469535990607735192990347178814984101793413688034405995792531255192937982701936909390330138164544214359580514221849773359016372776554040859388650716934423130008803247848241840270937409281696065967557794831286635295493527365184236748171769340211740778642112869001111814490832796011318610280346835593641190572629297841437826462883451907523213959660408475323060013659245007423541180565800598505760167054520284739891574744334664829247236986093110626023674136541938646564849250661654240757982018256096400508197319822644377151263659889172729321203442173216594917001754393649380538810707282139382295304907120557851549218383702783277059192858281529777307811978397958629880023886497167273777063755521358075834178227789669846375433366336763209973686455978993072484755258549382999607800625654633082145043120562198145852943621535778742641261162601946499396251753113414758232425790350649267150132889653223141832735805401428144148487058605168424683584212873827236903859965791540302414697402648465476249049935200121619257168528965954188530933980396232101908472736106673330729016348805443131126417914986371322511052485216096814268275704574704447883154801748110742685757345787649683192712667692095688381378102379836356625228500300858198111588536148621379355867070612599666438520097996185217799281343239731652155923719399658065425504407076458124491816405538916472699255751432457757672697852201795662680154812099674798214819585834504092106857559632187138642872220439401373180347057053701448497873067833795710051887321703791427732457653174285293489990178435956190712053976102787534766006606353938780885581523176489065668622090921731726572270824224375929957140639001636008428870008702123160611300415380088290477070919923783209678385395938111674931857040761866815161285085423778910675094198708797792807773599675347039092896535845150520231796186792277652183941964190949670211951353608605391645037444968029202959605010426555595300969518505944587722326438257244352284175077365280940209369877459699891282795617117251619558232539496843907247840298528659049755497454572451864164948109356454136145252185872171078102004788700394168287958486007527559666877083005643603186868592736164752189294948022713478472702032115687083798279879568611102469867819579534242213815924503367381179771595531342289396995025643044759142401

private def atlasWord (i : ℕ) : ℕ := (packedAtlas >>> (24 * i)) % 16777216

private def findCode (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, low, _ => low
  | fuel + 1, low, high =>
    let mid := (low + high) / 2
    if atlasWord mid < w then findCode w fuel (mid + 1) high
    else findCode w fuel low mid

private def atlasIndex (w : ℕ) : ℕ := findCode w 11 0 1221

private def fiberData0 : List ℕ := [124157295477305304603910934248870675999197469868239919839318647427948951954157155271553139858969037933839139600077655976271197123658931087529331535551837342238373424857860067026223598748841207614536807, 326677538319798667474121782234250715047482787016411180785859469825431075254939226248456763527752445689241695239895820340719231516112497047120613731869177551730541631043259049135242221288142474487436313, 575655763658135730143787478809780085740975954871780624282702819056210699853751195571182630300851188722363709771194576318458533256799213162308241052917845042483663436340467346718831685687642650078103869, 711208210848234124526897797247303728557149028791743834222726873529724155116415010073190734089335883249789909501462219409589322269517823193910245133152903485666854958941555598107341379447831801798138356, 870592220049953519414743864722677480186916071423957759089434440567414613248696001116697614772434871194680563613975190331231536316783704015409215400149481858905149924474901145624658848804480413410469924, 1151783466270186989628675145938349776624980360794775394752998790096598788304735314441346653604074760814081977884809523936973428908785678318621006687762474052049568935662678755929277198397674596377055813, 1362943803699089414450998065639243746636352773189217893024804983577085765805734775541021782509812812140604103694395469979001167112777593704550207868417258371206311340740772554374113745486234752233029902, 1582681748387113034368567443483548986760814797392519905563102236304706202326884984256856435845269073341103632910074734143389753271442350558860453026800722614062315137394187334023058999796958197161240674, 1806663785115274333352714455312023275175716322692850460075769859469479074194423319269362041871392897974243227731716530915524462261469487308130948147339231305596966510706551236588854417068092610449440776, 2022687027175352849070576489194140345869310220378152066492832400447710313623198002208312960201613095205915190108409085630668692534714787009823920315032192518705391849007182707338975585001082645838021395, 2179644839983906744885568571661305194956941150829489012918094686826811003863203732335619947468244962121196592638124322494463939363950631242491800050395165063391708964724795554010321494550965181619843753, 2343057374698078388959575220392708111225826136749994812109600420909660833826846049650686052713658255466990944571229158727058235829100517039242818148681142156954714882180882155594660990921173966583742942, 2474710358631218769755106000677433656626645422306425575831796934467783056786217187611837754222161291728465420259289429357652275589838311320360623984891196365113602105887100938739616888698761090314131882, 2697085832166050792341305020054962409072368112414695941790494780445467903183140648147923071194597302183393963031119593510399161970806401536384113207867933485702621580262925104493492322282800010590893191, 2974496603550382391448192207952708455616697833959244156782583882945516735592358575489652854309942609811892808869526601576226820019568261476076941440327126086892610264388155261006862572075471458222215475, 3204918178331110838653820273786742709775716569878684917105232097388745631187581999679932865034827028941146162370952707014395380127424899256213839227179641916308623899379257592247527941699523688508051529, 3326057255072862941685056609295565504576306875807111144492983145470763771404667372895770291334599002287824844513805506370931917410526854019338634513962558264229929103431820234423735432074241782837140352, 3529170396282679568149613833191043101038791861010791806031446174847661192611194681304355020355890060812211164700898338226454070333384286176776023847418892927185836740779183157020221946452409741903094540, 3633820812596619679583700885785055758596695871193069034378569945683759559549592205453477863273077665064419482059600791756517633439689667463452730222098927554439924979946624425125320689390489444194396738, 3809472295038939730731502641012587275955429364170617199782234794781351874779669225215344882713352060486031604682143762725420120139606383972531965617060706213643723236240664317307930800696836677657137484, 3969282910512679782161352806463337406192627664973729777956441075845390500851572089922458250387099100954174785594033630106802876729749644608437838598991992707526920529870903962800382839881710354179268818, 4179508495206861898545240598606328444054571510418561701272017832565216049350343975840442945975110513728602399824149128243472997562311336656587942495197654197441138985980984966067748638104147989958304152, 4378018170218347445856035930808552746268498264260432023455373625064329712676178285851405012331848746343949821423515867548489301586499295619506984437516268312647002551914635459839748433974271154934537192, 4546233823497712861525899006133527838510737409798044497088306285000715819883486411936912076663509206244630286325477589867062838786523164467115958800279931540447098092387259201284660469444513324434923755, 4703703359531143294054373594152405383120913634282900158133331003984598596984753440519689491325504045102731267767820350398512712783319808389492527025141059322667743294639557438884134474754754518516759486, 4948993964879509051802211099590114672144937448615550115440580395806174231388486801936403698023198528546165477767864876097279946278263427755028742886569297822125603591062924194433953459467272585112731787, 5180759452196611098317147605871786940250613514360986388811449178144118700813211100991088641080785687639557452668981764049768006873580406424722424854591105742060745729333168256552423372387524728708801443, 5403156168397980529356582875184937554857869585482242471728760752197211783293503392852462843371756293363995584981189066027855578831520734161084196912127640224389514038217988906999340760327070913774004696, 5620451492005468812128598111278550266034583982063177973676083560169176138276816918321600610517751150576545554452441909234139399499437689608141617756737868415121796880853407470641338206716470175816313750, 5817907571734380938835004295917955511946431971808157446866869396208360426368007006672720925296805536130902218354130615050906783623943286290730857902537438037200777176660972559942290411373565042585370884, 6002958922898163444346120822314189069075789364691956201836482567532998538572366560132946573222414967354782382316377081426786835937922640438311606756751489086176978353592078872347765739580671928813696172, 6144873383368978125866198192277540364375105839779383500428588459539012040177186827923225875590344333689461869380129941151918392268429847446081643468165817093861409870301183929535566222541973552047281206, 6355715371953571342048203368124869603209595176364384481199188557346108640835461893810606656511260086393119237982069647073991059652612079927314749353799704809334635398566620941825531466841388725041571914, 6577690445614739898261517962933454199415014536515564432988532727071339666964345125347654462920316067790509277911089155753661341294717519320358983217658144369315853476566485863926997741655217545424268286, 6758995558565064739339463334476228736581600959516790729551618444848730348750018482549714234064775793131930253649343508133907457605730242332219017934622976384723328550437895986860019731681260512934292135, 6943923614318829592642397628476492500007335207973765139092446091123741463326315683954344401175556074727675684843952741915720475166956577773617492615482823278640591911634294698351220291396854818672005322, 7101211966685579778147644469477033402260777419056467496217424529190433333687304710974332462939903030626620272195426377860537954076168726478262211354940489738431903186401143149772043734318304777414162538, 7230682571063832985212142038456875638795885346792848030894989555051887416624813528853909517602159963611524491861643743849342350091622082059090185860322493626803571294582323325274049594302942648533277176, 7416523333943621035476231520240290102788134897263480578024611491627013600080953947531504813367793122015822463772542844751394894061553456925879865802266267776942132213635615720314899859164253532529435063, 7570095450706092788433272519937496033886233550050415771940870016105346682994584557631845556973108633774950487423817587367429456932598237970194801324543111709764604299581652591664405616027310052772561301, 7723329435876221510295036454946060705764891416340821900464194141038538544876155344936220629107457596321367455456717438155943806218689266831744511969035278941888312750350582449949618959831811410506344814, 7960738844770784063680326387609776827535835788791440771400627664927197802367686884709912893780538809224885027611018086107572438834807759866193391801762259867669070325247111344947694368233321269008974501, 8196063254794017484702168731211866864834623632756800716342107180980978824613341197055108337762224727192147129970302326517778756284920516368664783401726425283660802310648311256797445912526703039594238680, 8386970516717131973892377078820295010139355204588067749725124026122957590100369158396959074479568169751316712701917622883329751440225999677891694686574376236027103224369474961363607250550420148669461508, 8588750841226434689073374704944573278551668576396965859914273228677040818116424094621175335809145769117493080236008860054859863539232594533344189485976601184173286500208482413813248575111734556632970019, 8785044338011473589929158868988750084491185640463104636277567175758901627562132212141371286172500536468909577304337414719620503657330686609068217386849699359455878273018154112093633216753901235672926925, 9004416630683687630706277861093707742547845098914524988213927855065879893166013845391425655050237775543171683738799515574031732138750034511443920196514451825529815088977351802726397102826441961676493079, 9210538938664768258187016626660235582866746813857129492910179710486812072125751848658749125678286158144363305912531018554362007326791873592258732399791732459278306594677796420638635796098526735117303953, 9462909648893133704153618052154902472460636097209687374977224661861706996536065651858827782499933478991514334086926864839262438344476793217895864051263262321846240949049105005967260755308729892971299206, 9654159057357833951639438774749068324781046852177042362337221607426783165246823295129098662468869098087468397476007025248854616833887995386939954316882505729252897010898920233595369032227088288951560362, 506488206823493304278465956275885987481318803489965084035059468178407769842850618951665493124935296556713772885506216782296400064595052402590655690343685297807839314803528209385]
private def fiberData1 : List ℕ := [212003184442201483169806128269825306729515996400861169606713216041723119431114719481037855957133423324934570004881033971918565674168019758531977977883670122470075977775663742083097342389886438319692582, 371697366547506671313674992252809362528221917049364075921812811695196814543970072120281548220864591656696652511053264256758943314377773741194669089149792617858379283048972043847195498725204470753238123, 547380165601908474842660797760375437636240976555926310698706852208252250190632495169648458255869143053925850758178760824380728938768932463398634749345867019294366367481805524652019491393663379390218301, 698324973539396726317129790535386081833627057080700433337918694495066324992861913145653484035714215416050705331491946567264186572276220331355220207528363715072026389069435720570929589062201948199093371, 844577694467329626121420199346797135576370358851485572806235098479566717090652076244416456423709947149405201984224314318264066214684512168261503133978246078354583132589093947834542135759465379060314660, 1023646919552214349654040131534991106814856682165545620436516784209772109236879960849035681387507241234532595444770656715682518248272031543150812123141532024018888713165253925076288632442111336207620985, 1271412119690905006294916878315119825629479587546620060532054155996868192363022265515721842179765706559214579239087695116384748094738383324514601894191440205114657941404154784559201273531566270447092666, 1464834782921726932148260478620581288843371831089445321757720493062754656730870090022339375833663351139662010726265171683111074229847839211422029924656571580068414974924621822156854086385069044840121352, 1670392370251354365155884202650347712768756083887227003931996502782026077936083523129780471724493601918930724556400064546454833843444461274096656646016449574925503793875846926494109912418968141877742507, 1833048123761500474636240578147213000614709142802423819645369337081147752069226714596192226783375324560912001041207419347955107194522438886878139217161399086973337492532256887760072709930661888607076450, 2066198110960090996667360412058435079953372155846534518755752233602818981149697626056404865338892287777000767068937765693813584098122999512252519426485055442388171777256619325092536232781620167412181999, 2249423317881142823810013022531245904312720368387595692117582374728766636339609649317168543447066104867951862895276209325143019340207896753657299388498424016310085996721759952265359992647953772400667284, 2403718855366110927904388451715774000805553953118303493045486735912597258916603302349484418917762373619490008311257941555977907118189148470467144131509937384193819851426369211752043091072311418626225023, 2535328769896599839657524963414026470287282630948231231009008687257417218428048148111998107938493546081732407969824166860986538665354544032812510998386419671385148911915834306392379679272155854530834803, 2725283832218934593960433867221036221797365699512971673052953014119775795141585839236645387304360544973265272175756199739094498234552317346048023286947161421462507268992482954452093249081880729665960794, 2858837857436768023973360581814713804243133127208122205834615016436402686843884327913365317601031963678854304890087459136187842830769596510655641430200950625178081530248043603222894483348832863582267555, 3064051546264254606087367554869894855312519555085571359930386017898989899598115016699252607407000405774554756180496961025458418835359254429685511146552478741344631977905522647107397987081939930773396112, 3170347288201711082779970540413199164787529476004602376946982232933994843057115914793573628803352711037638871190812143790309634519459341780153174214316551581765341806590384635244793320625110451849558141, 3362052064745674640188201154795747428645458050253563325554834456659524611359126259711284812729207929814995148751874183665248650806348832491894348102809466146069787496803162993665052447927618365076048507, 3515587098025260134320457820582404079720083286006025739452201159789648573326170841986480064995515497293631443725312113653167601268836930570958495900157278724183722460273801657179521804720199863078431570, 3690815696966127304387084356116975429393833237380705909692011798002513730435528649943361443051339168972801235022380066113159498089317104322497322811533737218328731405328162128134796377602361940221287447, 3826271785424420285655799243448706150861555339714549459873330660460201581001107451082752445887075553849737178398597298118294466565991110112791074374058345698839941988977812179335176008056309788331840418, 4097624949678553096750491039092265121285815294504237947265986973023517464996144941466480760600097974129854477616564001223018990840538027243276528330531019469492392143708816850679950187520643843735261494, 4272540163615858557783024159303743414957628704028787091409573892274189241879926661572263823146774537701708067226759565335901375154749539741440431180768695390516089140547539396092556608527917695490448275, 4481698356217575438821292828732768420099735737742723574834476679323317669345644666499670437727855047044206083126218855648869070172966175131193981517966689657914795395328413203539630128836446148997628592, 4717858386358636405490919925644983381973298825684451268762869421256971168020077861881989015502038824246454984011733456602794355121820996030204744180986085265797710128239402698325200165177771467142883918, 4934800686558960137565378894608190754624111414113948945669598968977774611148238375203454259128923178180349234093962723408103054513764187194895492696526761681250461882659240513297386433010145003829308068, 5150670557667058873194869645416581930882254123535128048943235933574793935238351186723584346185780921735237731835351265327353499524520447609755769248396840440912114970899348646444478261882233921844460158, 5327583244745031317553632010794863243857670149858003942427056435363841853898582051315725485217908515627016539016461594430386045725533166170640147263883151468403483129650487794792846783122745820097888554, 5608355330414978973958674362906062707169087341945453632214555401470218668815016543800603816146882658244124978760753108602019861356078791037131361800913079840797616007392859960824758298017433034759498640, 5792528283980840193776125769707331167677713928597997174138091694401382103421835186868319599514273772616796584192117161285194005391102498992877285763939023481506485712535175291384764924756797715280868140, 6058329432385594982696101165039997397690540679099050728926906823665610032725229827614301285221653148259301184144997101561654560490699088855473480331030773830118106155339278930784048569762205563889583230, 6284654081555884062375451687375996085759091296757351025727833078313875414119369749429714848062057236235047747776005739763887274842422265367676189241518520617611240228959915048048238064139504109898457325, 6489645707289175882718233030345980192225613258955204015446395348425611949885554826499517865308983240072554835187158592572939288285599713315694227438074578762348261199817641216703886188860930854438144666, 6683991808498427340365740049399751874604513907884147086369166472811644116667910188920538302269389319986535442384641599081532930096117002430988617780771849989028398491783117345584278631027230526382310412, 6903025969450527453950037807135264668196185009910977067815788362795481762604549613855623343000725588604091047020038465375989667000578712724020357114622146447739631227608062331044700994875203907317252475, 7090780913413414152285802383639296394161981624815085064172996463705887161169525615819116510646604592102184967951451845683308605435135569825812249274368348586175416514166446178476119284119122563905753559, 7310216423220199771291555798088307550819591073655570058883673420257721692156336462729763728014036669626780412153265901350422952752690217673744579510864360306424767244974620907781445488223114813688729856, 7539405263056286998316010480512004298301843423357563268129054635196719760645405348628049408257222855110539398699532617751076042424237948020368273907831967738363017588922370667845960333718701212050172817, 7827943790635649081515840570074676681435274018937754363003393061931174368528489471215522475848331025070882492491127165049321168031539132158183169589872607958801966194685208569025466778482148664425312628, 8003520449006686770404029677037175394758439249316246665645795758889858416852334790785187065180487589766128382308743486170903460839183462042904924900882375469185556335984932157283323303800434842149472522, 8195762279679142576311006955229091727978853881684353262892347926283153718961342673705130396525718216847159447555106144481455460977223170288623646296910949007091872340733987974186544091815539091746471105, 8400559435801288595889172629137624510998456961817482331299210384947880679962081677820920889292867409596268185153098058889388897589630778743051830211034024579885966219942061296212562470440823204850438402, 8511925837834229947314043738367638354323523993282044238505648300538016047625347778123783832477179103009855752395373145887379450997192752690047214340048092387499953923508159039964214564226178011388193509, 8691807250287920666429934106866386030885283569182976856011626846447355245892008654071005549806506918767764226820818363004458987017087016801104075713926716657257123829344842579035930541664809491704789384, 8851619909798206303758187714024789984740501951749542346837756358455069631559809746145015371194940945248861930291362797076426905765906849298541239178046403191860488927725980179171777692030775557392790212, 9067776594269487963119574092960517475497237375323070694627013332595556099846896160697670670332715699308174980392741032029854887670373965450167031122282708725035657961299504868431297248504504816781462624, 9211347403149564512672691493713085307241030466788316191673439966302442853983564590205482409708712421899365443126581327798225909876012044079533652755230760209228537021364362240114865431042571778273025201, 9408392863194394858716148758448045304757743585975368386524048934282944821105209860844756578595721603824165777582741008471376065560940361101574313711563409130055755088452730838394197362203224035419357591, 9619943015609829884719155256643001274935213368684531361202173865922641363130360931042354133199956211737531355772962058821516716657345217982482615480764798981936142071599478123017953155033063487500905645, 505190129800822292254021966561381698081283411930626869517824884687904276057607686950432582990990993776919993618079222568042976628658664324665072561421534960105781816899697084725]
private def fiberData3 : List ℕ := [215048850824851320244649302467130498593765346513021843712544402911262066350689666374984092258474822323478638036931952354119701397156999161877873441426971087944629224267380293998525004401432043836155985, 427049480332013001197744180416580531737670039264582843800881822361601035225648961990103354354462383508113469582920953196156786114927696459709369161872768295449967650150195231267668490367287297169056176, 637791971086252365368052123772267391583165585607630571318467960150511005340716072270062895052771603145427278394921955960467593176138937737904819359201351792960526118425325473561588673998775088658285062, 795436485948959326298746352964161282906351131139266829192190793212670734014357675903290276635565299354978779813570246890150274145184902528373424749513995540499950170519878759771016301170405663673018875, 957863898480112739026714362889994379021600708405552370229400028197389229342487646672983469625999288951584874677084679905624185928080432708865003583939673016882390861122396506985337040462891564631816480, 1204896553163749646969693557200239720558516087479175196922757394758116310623983496782937546234358484626680286314875247824800138890088068263026350928714205389631476394374255892678418471544561011492919407, 1401195889925603148575944118760105779271474575476907865547187359203743074720570849769990817592210895947662464125513287792561908771136200115213091208639909412181720997857078388482933566988759526792767789, 1625560076602816785534412062839653035714759076319397786874698919372359688344660305432474277944704860226857550345509229628951425023158470841330255335782393249263467540435204430249919329076789013364883819, 1786126597265856897498222530859922810424413014935144589806518295669311268529115567176004582742121456640752489349438314010760623275046309171190295649546213418217923173395147957368353422469361852071791121, 2016849293240266613705939492681048942699309164163427497192212323088193537682174659212848009794824255352703290704756113538108039383638322090429020463977661534885956563573343788281714366711801630042708371, 2219266607392186125097363430913270157766073172920961913279381949406031183083730503174187462495877304895749985254067869397435845103440290485746636463686320916371925262218450365977645166622792763359166938, 2396560130519203056166753117342405895257111963017537640022157064401431295414241536435174904242576126010207571880872352514276787046343622828452972431443777314302679397443236849432814860506519743467965133, 2559820973222984682299073598604264380072888628485320701223887545970998046735440790633657438574856215408399577573638383126086515330966774791604248955196309347072460256116633090067072792595752998149624800, 2689880022920795751649760703451012732915257589441525287311672126139702405061516978286905307460311447670520623565226860409817876623112596799777755721363085214355291783795020105645917484887956439239772470, 2883382620047759932600179903865349530523250391932914746409208518569849296461879384095693816553443871541865284679362503269248162222233633808286908858566821340953763227964565861175140190877420721095736223, 3065885793405666859160673049409717718091509622322695387472709289018646030641927697122979532095681418892466660945386470376758886986561762171434091705755751298718042161444777237847923422815853274940017201, 3269482772225112469786728788429493442041722915571179699047951643827563275438804457550987574891530460952439225491645620258807286565732438419185911557836593824374714991582418393453860179245201718090631324, 3434237905500800094127082688427354966535703928305371791712464453623281236643786975731849102385916065679163523399125120162826293620372409538371557282927303509466303392398994369659883426673752233919342950, 3689147522638129641049389884966498460018587693597085604226505812004062771233257692508642574414529905051862547591593764965968388925590238953112128714919361332929497371175176409697257138281470781454932362, 3876198755826441129799171603015362227745879458909871082564984496545884150419605504123842170488339834471919774299886141827041057604535021767985913496161688083867488563758201283837396842571319672819649318, 4115806020120892153913488866366755648351125941782230454636431747047838526996067196193632956693867025057113224051019164495887499363800119336867446978653931085996297046022326487783748858291679806314336665, 4297368965651243893702307706565051031847626326300163238799072737025531439581290127731050937193531207377659138031070216768097344124895506684613007060759615200963488673385157410410045889656342636390122412, 4475244729181812119404845953780903949657993138775092187753966257574503533684041196546774507798095897303667752666201402098321548874764715645911865686362824517242205493704405661147790043131642195445195685, 4629092928354922746272637068583616865616823034418539786608045354658272615892358581675334111035156945473278314573035931580154075633247398814848165491587421290766507601590731434562206180859274654376411404, 4871125732047717154956559483396293050758885736358341134285337541524900227512913224289305633803695845636830215079345275802760193940851735510379756358857468140063157655628322682412462829557011578700472792, 5008917571148568859999861100626324719328559549406634348254298006009879917583314627800046407765261445611062400890897849900227226539989027404601492002266936509920769354050069296567523843488018558745330718, 5266852122963408651145332651043442629806784984723758554340391152473725847299661478110029353892561946155843862603642488523433870702798040973424504588308200072149075208222471226520997462557843358110646287, 5484663841849708311659681075279592760401537375011870068422614710942175243662619437200332321204463226121482414259581565510241039052016268936678485126522820300522702595449808243388027173528098035941079721, 5624594699125065451605151358113619057654724248400577859661683515817932348237203567442772559869518242270654337699146118290146709936096133220204990081128890398570051280347751824124845790045675730104906367, 5872901552176081546024214431796237467429789370624414785269638465679372386232749744965252570639397508250324879327869049429826790472594230774537310235991562356086803131561307356300468347310776667243819359, 6082969312764412169696161323506142034706375603543624590133624566461182558343309966862655501841599292573299528794994608273384163691183616817681706650399239319610157266504846114985514307246236215330789860, 6259274793790008270502901160585164809709641782210474655146257350464411965568176172722237176409696366572045302916927526253485303221673436688391648377373901783653821623047781522155375995153505753224426246, 6480847642731657918593131824664423601110043896832710292088905354190265650082614776501028761572361354802043264754498732228582297686364434788565357039087525970615224356198560256952691340811056239938957720, 6686655470698990753166470576077630540295298850920645170662562522168738731947383317795030080242475900757826624628659047136986253941848535035780935453825861116365423520999326202298129647227683576574865674, 6893272639391510672037346065383110154560678689935181928724976909575340123419235952502991746200260067903907498068933298679319101406412837460669159140848695345903087374961508353472821817044527173246440117, 7132448625289552112155958173392098310993517209981939209263624970740126531846801907859614088183691586790927927570372811565859084908566473172218545987394092244978911764889410022459258039183355712198730555, 7306319441807849429067053805697988105791922737466091591743366997036492179189160323825907681362104898454845523430156983996008076665266970572274855339665008825166271572682024277830531710294865136313360811, 7539148379405396568231974508167870773156889991270627778330731245921951119686451999975304951840745353677329403023800501298467306048511565648812546326395389951268055102472069449600495505638407264966224979, 7711914866349811523990977385477807044852732650758690928751857235093168154558727072814238032385003627345069753652330880884554389923094527831657748196636679338867293402386210787669550888402583338210718666, 7827782243768934902134219236453237937320671349073196772089147033733168516770521432930296315135526130295194433515921338566678146429869509816841209261294713969469673761994722100687748521624058572841947990, 7975539767181112611933275721569840030369101737898397429155603535830165147007301701920918255016068710945260537127452252998925130811175020669339400703916663721524633606454219693653668801062711368184406817, 8129193715884433105859230425154775074915869685058176062498390868675381555461360874307705878928403861526322753373848740684155387436456109149438426251150076347655276643051043605336424121088384946695010377, 8361420630187802269292808998484831034822905142625280300934260805287107984387789753256339715727359065335856295588674415046914910452470083675617134152890658105298678884923521166943884991074922004281066493, 8508187848503817798467059129813028813985397340500296294950855383713403976974549022104756342880839770563173905689355429275307918312426141841476629454226029197295957296145055821706632329608363636004603009, 8815260834931619625132509638938337674721768826799765379565241498657746261616083282873371053928969263352967263319462838281438054091624208775192259068406925092255414871704451170607618930450014563353155929, 8982702333179243771817488339019349265980389425707085357964016672592241499026904008127885829159210812771312819976274647355368677950742685463095380746889238831645036970232105175478661545916111708809904641, 9184856193852979985158980472564276167893170826554646899267111203231170386915903771547771471394010983882174096529913790232861844314769335341996835755853830808795694803152871272374476773018308944126648694, 9334229040240350043232809352798490637006323665863088750421658779828569402257951892588349006440992995614891255858809198257798190062734748055043171170813684236955182640329711658266849237702042695413829760, 9510782863978281110503928792072805284769660196071774331052975810953147826095098727800337290462842977098817723605382527797220716671621132486184662234755040795679746631710081300261494322302416896032724031, 9637099617370011893804229389381364030488081305937755958621596105283988279931014671787369717713438940322373191483121290674560555405970135552673764660880804500470485770984367157825071167220571442640106433, 506552156618472583053520455925580174683752054509740325188799374703844479490947533340547042772947535496485676575254110216264867422673382258980349868311388989757895740601596280961]
private def fiberData13 : List ℕ := [132637084158118125546802614145553898563179269590115041250903662071448517877474976030135186132759703893717586301816755713020459548454975067099705543854296491489673160073019370751234459344891197521983551, 304843376449642208856927550944567008842652628458997126983886069997653102366731782357704384673398487366943014655453444536492796467099667311570761030924474949413470204699724848179072644913452331201978678, 513316618847425824407963640073578659823670433574524899881590902386285561733927757835630860536244912863251032229690413352236475745302781824847576383213882961063000805376538888654463954177040691710905300, 737702048197534616773451538788654680427592675624776122163899683157275017430719043864635186078092904814835956742628422365113848194177159692183029813826509818238969006849586534439106175709127005472369163, 901511259737186846115053829592647358778378072156121492941388422810033799515289119161207346065418331571021920458310997905714422119456334623749976661075054953736464333118171920383232448489332329309534257, 1044500047206265372201389606242614311639478866254304264301184189401015349146401962948168798554540154579668540066245826359818543369082222666566422072000610713080223257926706960830368159268540976461666764, 1364580953400424230853061270211682705827957959875275030330718575747194284947751759253556442326287802749723691229423342102290965368235328383360766966381598737305555314991805315252531708259335129077058687, 1504364498570527133058863953481991434578407424461607200335516214858141723481274392408110515822275846611152015067994455941490033918216948204164370471924723250655804648704732126699250900797350795284534114, 1732212564751518713336489879063821393554843863750787703881508923047715285926900000982308899043227489415720513904365731086317326019647015792089436493445440742941211608692815588913564368268077053461048496, 1896455390776507361336028547435374334082614031471124622043661764775387741636450984068996124253722252481841073317293826789734217455482218901747520507180302619407090943056246248245469187434441051579622107, 2106718788866203233507035397834327998465875643719439537763238185347089694655627124722752378158962023049662062434698989522489416788570499183210887694851731926860291229550022582474303217659230065718487451, 2295387899945174344688500328710803882102418006575346105271980657239532024984463630420396097147521898138971768428577599139282020268035101574058117576191770602596498372008867709985031506793130272881257551, 2511526772611593488474425957975534894468105607689136093450295514408124524576728254699170466255803369703372175809848930904349495803848509926530561301121939324430091382160074221854928403992189435912439852, 2723107365572810052890095613076577454691973962287040310365490005282792557609898857862723531732711044833995642635895593117963977583935104990679931141786690563401156091511511373071609319575811055601081415, 2863624405192217664576484114953382370909752210121161621018922758452655877153279377762616380237295342187234884227180434356109171987551056868639106733454163265437770096987236669478746079056622985991032986, 3025548854270603028681948006684729124833790415007411515157959994114668322493425606442470175500615673198312817318490712925893509887380247850955498709329124926930003237375712440547474571644231072389534582, 3219553319868962857998959873291835440288286254684378421901715666805503875682393280129234239989048886161956030361724112595043011103985567588656149655529532721521102948376831307420829457679686768464094308, 3471325510915728264897655069442086537093651161970136619400755133489724999034251504330334184657028657037673720221603975816283739492326529363059074906649212633376575173468209668229575518767372130213552982, 3711843584351056336019732018904581695484018937551660228012633448110533335564769134559280109031289796564066520828935817687120225734938203738945665265901791773721246034984194029231653342881032064732732364, 3889779937048561513027128337753018488850105668698779496150720284237281762936639504472879969182347103522939073036671527381757058840149820235499417081411845488158019366552210897372482777585105586497280941, 4021531250775678543967799269422482265154079857840304118632337593987636693527819281479563183679097478776050845578100729065973422999340794448348029411225452816095052729043633213341886975737536822108895336, 4178469791747606030186896316440072964446171184924328175130115419774958054438274850021245750976212990998583835579640091859350998631298176290666853059551652946065984438075848382620652584084152880879673465, 4395264925863114562362273800244581735124930203974279074904424613692304966462450640670603590288068753030502284841697005810596051980055196511571903336522189827271658638963449729022721220479317042329850174, 4620448964785687770349212209457518174659259728749811565666201216129535761659914089282098960115699413964852290288830560084262473893429790443637499969174830712529859418007792598486603336635314633182728813, 4789531773754669977243347738279876213004680412964360154096063097132227064847044194636842740056574357981557170244234206144296784183703307834050905613818470638144073924372129003883635441838884096550767656, 5005947458814293975590857661853383996714018475229150518761590002880030544751537990831548339201720476074531716161434508486707271952803583405564578528435831841080620549102300567024033452906624643639220825, 5163710816030363382290717337274319811085673074713711826532717464620770999968200363021178902444398327816091377961614104002610624035542707040178255645527888883621766185082404246322762595905013344374251804, 5314264130041099317771057857228665938248455218441179388932198989004179958049706758293223481772520766905630519873348188810735326527149511180122969313465781260691583297149844565578754358224294271889484254, 5491146230511984188781210128629814008930026083503199603436522960660069374864429399272657997907290235255941276732122258663561968811371050304034076544911637612022753675456101498806101884662531135698043429, 5713872318457703380049529083856443721266190700439543740907185909169576570573777312290957344985536785546095363537720852255293844951391176136201564994775263177743046467013237720216049973036825496956870861, 5947951875576322747774720442063793655241526964319873962870999615319161455055671560114610672099739224245851192299873643561696585239854647347740318451455356087519728844500743568680929309558852334744413119, 6054320689617858855854658816990835723083879008922649896682286908893290495238832299481706506814086685196309621297625957083742134450792998124606061273045188605747697618662550293837611253505857057344716870, 6237746059939661856097919624337116525666924054737654249333963549137717674877386075458084192891888651689442186738475212155743625472639954845453471395189588766579827406668657936939990891701564540946860482, 6471678305039425614309944410649923559828188398782522234150946877775795229118306333746521181538973891684571258857020966784166638505187365204367343774737218637535149407956978916685829964388859675194014381, 6604334295983293782263767875156313685536631041986696660077908897074630214339262087923445536177565096783570293102504390342292861956485035015520687833300550839865512069191996391663729721747162671899869186, 6782368832428218112073646954822464098453298489897586412690806102941597452002029215808674281499215221374344061592308198168012902943469910426609425636490054351141867045802822730408404412239222966761894789, 6977910293086657862434432729311139171602204321038313805676251923174709836265505124498295504386741873265769096718361657578579636709550995912279837917972541454449271484042508681873649667911781869821960412, 7250286830961356318122019119253394297939682781232422838520250603464072820012242303657277890812617297995923555855197392200988188907088097887783960759912488856031350808560319188515652473731623126079615503, 7427607509724540855139187933508735449876816219926478897802796874702766649905558429537669098597546070261700357462772999778346300036725028683504467654026224834049362715767724128723282435008616442455275648, 7648261154661123257355266938254038431113047053959369364532568036382329847864761499791308565696556428698566511930057757783175201683742515226470573612849422485228171791563951713624039255134688596120941447, 7816459945090591738840403721334216781001820026867507240158623535785494058845547975685337048109438550444219793133612686986520312116933522529134486543150310754697238250660525367667425492649163346937936145, 7980007236022306994094966206863168695166107286660244808943391260349049200080164907234784686731417938162258113585969276774243672309816721467674223979344609599120472508830491457220709123187556947589331832, 8125628880245894228220921525623047359924438747171044901073896204371639583653918140227672012799078491099809888493145195775648850178788215764293506271284641187365731260741926385095406052069854829286302776, 8306516803576176137045912827241848205801753092639859385486035807757955087424987271913783549819774843100424899078924348462505806824646043893650143981237509324363263715305600671256452325284969112091689757, 8522003137742004930558212887765149163918020472004622641643011096991844304174896513091413086854812203467000192485508080881709380291377817147265761867409519008177620457987517531217244617999716382067743499, 8674872711637808615594830254502760649324838321207822838853205016720256683801443647600566008603730315670711913932489247528725930139270029927326216891905947161068406283085161314651391267169206851148983325, 8883642038181101964225406742706652001166907081292715486763587185710498596640294910718277817424162713503960700074394865536492981842848917131050528851765847755327731620234392944163102826842060131736570192, 9108633797569642373594284191263815184652367585153616834583424928620589806447463445297430456382414201640569244684110373684944544810184804646348932095207799449016054198811466924835667827731650572227512982, 9359294869992378661403445192972498862183064597345231160967761868466033696024543475322582629484605284979934750066254513289617507595771163961417311572769508286309222705377995183035840210153270671603440448, 9603198055463426919929582461962800828165314876905897444453382003156764319000784424853257334342022458435395739292836695760794911819006133994010280193966965166369625174696513612508654835320423657110823922, 505692466843763570590252367124558568961239826891739360509163355571783480641952262799520219954655397353915391352579802762716405491444323955048317981794032486901274486470623062062]
private def fiberData15 : List ℕ := [174803306473517524603708794717498336916221400408721583223766925596834923841765510461409611032770584711158090207539996527377874948368427900284324865872424999007712671750991081495968707616961177260788032, 369485933259127221356633377768018580407070193803251148498432974199741839028501859874407241142668048726329775856956992885593139454040671700022132504720248755623643645322194204417787145648278349099155891, 585520198339598589323337187960076794126259074570744082801970125733485463878679831074708281520166405023093045697244211044733461750757281545563502352936579326277636004951637982927014396176128500277563529, 781362342015155104320171444015192304907438460762372285645231098721367754060350511549741504068560670091328197111039037545893988342318169337372187369005234807116639031686815072970859783446987370953073661, 1016193862529560359234987205182435301810532036146478890347699103604155386866536796333141686731447097553263111204055958915794806724946681408581868355805440696389240019166555028113964861865206621197820508, 1158694943269992114768076254074562395616548985114714392651733448190885904075587961650755880979145395507724956387506358415419324264693115685741215558657148179676492530074551405365221722470645264599515817, 1366931595776708183825603040398956517335563381178321916865123463324950071738245875148954032332809992868596146014998346957176086304192447487097835961614193398952880156249091004808465733970763854411758648, 1568892811854624348243343938465723063397064390532339346327206745455720631947126862203353035590758382013863640669462947225142441880399283985484139588852009428893442212763416814692997569499790713609392710, 1753138180585329523472962033999036970197574660147313117894869272423492092945878634654577435326554415027271992359384539608968664234883565698995944508472312107245849614319091482131374170064901243430029597, 2008630038179643289054468627542029779857480969502387165969482675298049654980740318803602627245245563537985875320050919913593450614071851343631999752447716174502932625422323287803147728094584134532438021, 2185351759727935182024756405004249992148740592245900483212801269811929343072126422213409189557697446261027326104235468443904336423833949353996734656851427328781698116166399880830802808784653376981068210, 2390751888045702093260855199974984687248927878458012562885864327845566355346428094232275011179825016908826759444881245719891456449054126962375278774711428421047577839754140524819184806874814304211292824, 2597335696071973877913501220800417433883346440509397265667889786615082406544813268500557454582179700838496216345554560796973197765274917861496605048805948133476925033106035165903346855062668403071807552, 2877205732439092271054265544861783371740937318495943500456705744367389413485208230595231078227127080809826597212635399752769577326303211944665706915767901633633884758404853221196653443570569547761533770, 3065397721773016957185059090765411256589967544139895889586601323694658245727147215269955418023913382935096239164940393077510709049028602360256593131848953091317059642278027093997159283338142557318998140, 3257680504837437895990292775072602399365349310523291842160169055796457330052436321763298119456500762694798482922852489721693106352838997740118827755215493043929797199559960923723091284873270255864037548, 3478798788695318146080647441577127051635725857357282460051239885804375594890750172505706895654464561357775124680310976179038552930935584734136644636544482901571489072041377614526354052605460670977733449, 3690661668924605608628501285151217835848625849679917821386968052651456307779499540593914402105724008758622170939817260508415828583635171402916560272956131016547806807308642945289384672791709203019045182, 3851801743233129247220954638583980103295766606668412841844388268804209480357721013717178832799107265812912942915196584142613051520939509113925566418638721813002091997488196596633709613845109928668465698, 4046438891656915308062015554930750930318694740493210505244357704965278063656570132570006351154104809163008053268344357585505061006475680192789293030473369258009500692891539885003156435096656177139098646, 4171028414458287840956501242336977973532224547203641877320208718021993276825148860562921226747382870322081305953148331074453146928156784912857366786903059736720107692444607100259770062788472842442625359, 4320992626278697510702803134978023811859479201300821833238140148808004537656321871928924972529282485867961606780433250988871087946013421240542927925607103418269237598038247867759365560927127875214797706, 4512186336452487377242932617258430233850799998940549804934506104625101493204165879205766704039241282931280207558212530241712556763030113329200608222140049482536094910477664716086077938704221444237640259, 4748505869524765932070623196172268347729266776548389897778725959873149980439227372130338267703227729924033030487405295633218649578460725469793415714352745922518688443189152902822576052541087425634476705, 4901638094011516110422576341815263287422088211550201599888773425229103146306839272277874254029519864436162351156258519434703523799033263561774352208739210141197939785588867654097483246885519409163667789, 5051887366998419823256695140133681114590187936572378139103204497520796744330246047021717365031719662663467988099759414437940019518728786384790939998318477845025050441722065750624104793495109976704819961, 5235344126939340053702175911629986059774529060333431985096789975661883478715140508170287934096145591296634803409753208218788556734064881519231460987992320093794547020126597564714376305109195874004685265, 5364916491994339938283054732247999976680349069293129764764005288819634928004641419595362712104042131238415232175008063512552148779474879344643366471691408450100195447470611185504832579642819636179155729, 5565097480285273183494966650249239115334663886335103513257566641278322588464946238491118347260478691850519631591711551530226565652182032322863660249927712382083006254680737424838013845068664529259656352, 5839936714080185399268623510108082256340486129961844497416189844284412158331436897189906418454979481317869593086581871490591260566101953651250931895350191112905606305594601831364213182278874036393758764, 6102449474385706019714784623081680707501113825185283881607527798339763313519751604239379808138204105501281898284006498920005814961152824908696622102348933837284082590060926925251234766772163436922386651, 6318775297605630603252733973691595172984809419506981349603100978377300293396181386700720504953298558639941837484408040319748422803574834152839565871600538478926657877959429269362894046057669549365258733, 6529962425655114808534591787611765194706051693640654970024370351288556716851688245685204946917963419062279826838795385246412974373407070328740905008313103826400943508681813942513112841519720381580674028, 6690854084196761525330543740242096775159619768856626717454778272813400585039784660445890896234507452397530148176933959276240341758374073432078737328720410048446055771525199965281498320037489431176081603, 6859353776676918784961944120989199088588680249753463041878029018599443338726711978051548640048070368137409263523247696839648201302820421505089591624824833629726143446327017795553920839542433310936847111, 7005678985777067238750293884096740088149081069502666472698616448121925448221079678450716507360561809346095055508334735172609394768785124854192198310526706886546532708579603890143210305023733145202784601, 7167170258500732170432030871014259945491868110674735637908448020240013218225619148174472384965128904354589532598865600424762122702091959108230758569889228977643932171829243241621966584646574350003631214, 7379768604222272768518363042950419343104586365935976754221578221288689587376661938585045200055533932348183132668358080920257619018680074553330371492037544724055705447211578752448771642877218377430872750, 7545706249039086217434971783362398477309510938117291208382681575002730012019092025026811811618514031800648813212325566239467244612250521737536324824927913238194691545855421459081529539462183467155384811, 7735288213257620649164348850838421177471572760042153187939209804321277914767547936663533488895512282577761303939962857491244351646411783411226560167587067815609220950293982461641888039464930021651088231, 7952017940221513741420174772902338014935424242814911482604549066163395814361389759810278684971342375264475182323996261862393843504289539898995369724274037123806677142530414069074154695600824661476262821, 8174113243380567161165239061214302547243774542845811433509075574822111372055055663418052960685984429409720613384455779586476531014392304751717869875336570663247977855372983175405772850234494369384266460, 8328806260419714712005385831278774870802774627887590019345439771607061157224104526741580106321362078049952407874444361960616313453916085586835025975427466278170568863698265379381585996322640666905323563, 8556018067100790267738867453787613964390364100392205275547910217916899765316206402087993056395607326242181289300356809123048847271195320133763569643042195991086780650673851513720535125536131798906432458, 8750581340507093026316685075714887372857121623305851661485722427837339202404637391069432083804935077601393058898114652499923580591605280936884972502606595412270577407001667003984793209185820357498270063, 8898394489219306375293232568946809293461837779345376293490278519810363842072283777181582290719134626949892761844416505449380917191673496997642901982899129913374335878811658379477345571258632819146396585, 9100082396838041338984089375020406542804644717801845976897081871683656891313166475984338886749526024613066888234407411820374138885700515920029683568743236266602282548241334358754471584820370934128181873, 9269921038014541539373594578719820435311191077809043002581438084483908404716335769318735828807291974771220949588798178836724610252753101913055530915195284480080639858072937848636615847194345123284504576, 9492568359971359358096864661642244660822436832272821550483375543022388834048280275178303881287194329465257191282707682939901204409190050260039020211138515472595271840838797491684173495361508273328654761, 9685641503742567358430027692313318953887913616788682495165016523862968451896273823910373737058670756273333968472943935831818363212325667116876874410821667204797477904993618236632708500511449322394686103, 506327213361784687504598140393794015045067319166764710134913075642757604518003483652329998514284367256616880046869348738996261134138327066596774893811571112167769485226151592242]
private def fiberData17 : List ℕ := [176463888893055718203353627586387328787478035410845589097745513278473205223273780338094298505714514328512255130066018558724465585876683674999423124716862856792531876450882110903341564930628371641012847, 468442569713744135826437263187214222665436825046069847122633436711908687854944317935342832047330209974607903950655485348944345313521827813636397334735395979173249559412273611879124289707812685315738702, 593236124910902893118258900744992533825954888295472759518349617869495943655775455330778984670879206746826770085227342767652169955906589366019981079351059721240832417292158789553664385561197520647295472, 742200395582443254782394731194439896277720118586956510338784259129128925783567458607286307167495482772860930229908393893011185728931464367968919087577268826331110993024553937253015699676144509910778050, 915018200976299209246905903483599458022177857362031202329782462406741363433854182975754345155480868580824901033110926885045228891349881260498813609241874510152058339180811605890421524670591071004911709, 1183233281994739526354856631210856022684662693745014648337152530843565763206413804091620260950073419087819286773351934428604223314853358968653531565440931929900033284723859530526815963407585019083081783, 1424513246572480652605788449963972392114361829244137544196924994941022153741917678874961593969764202088543403910972034301185511044724803223425881761514720832540385153136421513095196763411381661091011162, 1616926259923954477454057773039383215162772270783417412200223422153314915510960360380680040730373871214736627177452813326007343170355806767154609824364290450869586242228585317081662569331161585737765550, 1817068923658240798934639813247038086963548259578933034764576926226283124580397723493973821784956134798588518674163956772245033864079390489143978759359775471217692406563569978230805265914544893021278293, 1933736370657775205173629543609497950908975314340818159802332642298908982457906148305033497636972152087070117661214300164162285086123990557322223961515243863782029596754448354104683006777411879474887639, 2248090063358826109280406808977431908585898599743485757087009311396887136154947023406083841221735474075206138907870947845608785633035741023036405122569162329187570706740008837781051468994860609258677287, 2431880720950961535550720589950889284952646249530799194099019834191765091979643523851211918385050907810012457447894363720301347915470913614097071651424236548735649767480914366817518642597954183044143992, 2622013900960397347941199472201658892217501850750926788994449417160118712814333765227053622746697217580391024914323219339571336004932505430779627512313089398363352757833267031205130925777502395963458644, 2846434880827007276925327099205297535361841285666825741814105604265018232113691846037040891420724416493310731703021001829434865352949418820571877616368119245947401472113857408090780993877038979273313243, 3005204602990272789420031933251871319895676180455987129712437628483293918540756287840521656771817060912716752697402033666140296984783366105760248886305106807328696692789520780622918171258673726332627186, 3146190150524459692311920973295893772189107127529041253152630368511426771535005504419047049097258572585281923729314070682035211203945282132970357749922263149779363353637308137082061245768835198638075069, 3265301824677122082070858857840336369078943697401190973081522737535200569487213963199590402222945789674741174071578371568445342709978554308235348048344676155693970911358015706063754305072791789474347780, 3406004500858814996994124947771688259700070129357226970338426198989568342850473784859342480567539966825335743677529726108240552235773945725202234979770839795514000642824832541395467018153159293393474150, 3588959246264543093173979788973392683657239696795239497327428553339529269567147894010338977165002381656520166967891468914486942212787899211313736856792332211840253449034362464930618063251173369077879373, 3769409832344862754746669435208727321611979588218816595544678454859718040042234122629192426880141333980835709325873499717914773603388137911306655416089787222455857926072754565176232328708053424776835115, 3961373536501493871779555279852551813353875395417893504574510913770284762106132095217547524563223276603922547987445567496824895920936889276727075703676312080919516024894291457245842815521277934522635312, 4154561872812479071383223555656743656923828814389223834275710023112246069180580924119143245659008573294346359560009845404379213492449359696989060929454638242477923361747079113977475107439677743157741922, 4322882571663808453311089218546002815028289089935008424356112674476882503147412732383233822446600945985554949497594819217926633487595561967168002456417562645021440707466609920455035238072401897365860599, 4483725466818824325574310835885332110604468452235780345247172870349965385868974629490352022741949861103326388381895595119412846410874597788713207412188858472188475111068169134289600472445063966258573451, 4780342215273902046122175330664763286706271187227690121946534985691162826058341965906120263322810729733238148840077083403626244402719898289717515050308818310003817962181679790980000680290151109384446868, 4985498307876474992375999960655356894695584268325665890362511493669444288108358986213498891445077880610544532391273139827302719602390990800468093675024057357434048508704320389484225449393030138358786218, 5180777409954472776665039160070397879987111946192919756762707076008644136323445004787002107456987555116921574918915032676153619201494041236045663392237320772459894697569955848726773611717232979180960392, 5428755402289305101823924733696006559629165963984123160292512870979121873298678284129601329119974134832797955290911622616088833827908065494600113596923543706768840809446936662205866696571747935526272138, 5673064754409169039873097848854381427086275312109865628276461344888705844337178795701536983585963924962339324061311728880093779122990589325273269346527824007322354130149303577244649952828371856505628898, 5895339562257975901313365064718668858887905802659671142476717605042935368264693320177892936891599344330958744668836136379816360558015087611407411939919425015491489229420300365149519705506600817716173662, 6018226382283050554579278204831461225544036129686562378658580148783782108793636153461764748387748770270779779748127191961870860582639247423376164041902292876370944337005707843323407296804312210272766200, 6169983888566404882133043132661447033813699737646268264447168478886430692670692725446955805409851765869224412825119922146821538913695100578608959684667308927978595361048676774273239259007125336556697927, 6324581204068826887642864895105347036576176940808814336089942487104815185803270518920850403416300652794134202659857709266516311265259486300477204211567324481941642195818339165093443397149728001579764026, 6491410532281263805349945967106526368497883377591405124440784054308223070711056651061094535494844196488986255773427983853406589019189317679776421432783968227876264570032059956931729605978784266512368663, 6682055143703810854238502137092447699346074620464342971839796822968788014566719284772352846226492156568598089893766925023579507130470495682418270194169428768482336456096295811849065991322074801551341722, 6918097572375310753638806971389163032364331776554428041381640247848476181009718837636221920771119839491735164244092110934705512404859037990598786549854878721334528814649504343998302891647792161553312933, 7105402331180983941477862721085071449793987749399925465910173681846290399980907071613038907812714829552206192031773783613803012346127024958245543074252744104065097686826814021603446610392109144441586361, 7338512898959882283449753700486560583893185442397233889798416318312438459434226932925328364994552026781050603757401688234869412122246805917135874535141073304720987299985402080176501853502671432392198653, 7534180940047707497423745115101919003446499765108758631837561191623649130877983773819287122493254264709411705057053251599569079059314481905872635197068147770093234115023536199928132025606632618833580103, 7757444592964557492979729483878563183972678363189059104692014436944900677089272228587493343000542383072318445277874001935799999607476651799835146396380580254004452234357660189620994667900474128377287784, 7928698977662920241317448863391369648829636263688857327445932348649474889451249495635408309141390779349574594802071086287051682292779838670816381164809561821098962587380102913054958432964995928716544880, 8103672590935837675990167271068183183781429146524582516011988513760010054739115091992133630788272647289664951540661027226077527900293645541541858716606206986631090651914648535612134315580296257867553193, 8293552975281139508567480958455333878228023663454229850422049151506891248219127161318394889136633527710779841146460859829565107452708113495665303044671672432124762439415108880946473844881254416451092561, 8481154183243718434158193400015853140300163742682660123331144575340442804008879728544088782851313137439623226178297550830897378380685540436379032549407831117829666281221028613638825773608607879719688634, 8670115947516653865419086098029190399106798038428222264601983029633226234015320697711136751853981676601357835989565017967466843734341092565923178560122630678036896265000912661967968572276581753345162028, 8892706184224064248544908925613605456931375631839598011589017239361303092503924387969210291639693808805631585675360172533975757895718397386750404863925565683241454423559380385652565111086499357542294603, 9049370029768129499727169212572169147116332342703336419538361279281123486615206470594789612116042353791179262081902454242885809060056075776676990160201860464196858237407724575273107101779350391466920337, 9217281714899646015089340395655005787697612759609160736120822541914633236505506911043950362691317007296966750788630625100703850617957768242683252424257044150308710251530177099218541360695612099709364576, 9417339845823484518137756105844573916582236216007255372546952559907478576109487573092594697081204448629519876079120093071899039537596886499855196348101297996066699667240225849370709283687249274535848962, 9629879135234722942486154711551928956666534862337131996660598350239859595756887477692572804937198002518896146049809839141181081880146543537703972422724505545232423342471203372952632616784834283642601499, 505778015025766883792689988582684186063043737154496281689144685346512510234740179975947482474506763575372094575663189681196321845705255664544989655382887764853911324990726195478]
private def fiberData19 : List ℕ := [154924424151659646129164596432740158257476336259572959691592923990154724849166970407031566831925049521032184460783474697400153242470612630623247925526254799079359552980255076031858190848304839850615800, 368152459661248100264516534520858285481841315542488340398142720764188527902046277447591810305065757236440695971195621128289581388169168042150414196450938379675448208018135658592460209232408204095383666, 558093360161506129056786492013545570370517834901548286325378360971714120305205380928091368294903438337273614753278967265857456078444171960771428871823376890233519617832163573105312394544439597261069204, 757016209864573738701793198363085497126417459681910219570231992602799801532708259349134604421552129376497986198413427954684095823735147715028268713409756899892766721725527814463753346716472166768415728, 929980378301875887667670297481119859702683905762021606631218156924687090830978136351973587910147726631742642730531432372344531136441539109980823377487084805805742788088418173102910096988701794741926888, 1096824744376441023863287282964117000753235058257774015441242835866968639076129736362707268300465714338384545104496667412579491443634214947675223953042726451808151105027571204459095740746025588088263150, 1233269239996905983704695463459626696160672252208411946524838689148116272978831432814199862363312209502067075733731722656459743273065402957027560114778287491365312763905964926086796645783579019964703118, 1460636753462214264938298641832792776541118128371757096942540394483593670418448828925133922749718447649542657281561742359699334540328588103901021417658279677508116500456303101821790812769698965272859826, 1609014622862055164114302005714131509264260256097262469697066484965243133059257757009992480226099766080866800713822969296764934419185967840687579829438522387234575189203079013350620825796071176554049973, 1775867602828249661724316202374200959560826343058770698319662571651007098572620366416712769347699260656187299114280121907447157796129420433534553585066066107240797865666996071279991167507088935310410684, 2025038107545451492046420962394147732855254744497232927118141327194645193448436114801226827327114203929006786972298764561265027634460857622521737347352917897873662073049506670584562479918181378789028344, 2203386467056881674817160851532203013688051782317667474612780689941534734475260393920754689601296080732565421484615048675012031993727413005051357535705987886555016577042980300896679214115349750000137275, 2404072243779464597377905282216677674915305939231867449157309088657008246977599238168107020110494190395052967199122124257078397294227845956101993756304247335766812563982197747217666508930098219744924586, 2563586629226533212302969147713776175361095395135298875152235861072435485260178668229630684354636507159830069077289337366880738557678187449677588471923794901403072332146837385074625817965922836083549179, 2755340972158624931823409837134904498367036878184837578435281346137905589563601921270341594910538182243021236820814632061068180977739945023578726860583124503544036178358767626446032174836895840015498230, 2936712879184893760730959762096577504872787843092589261522511473188007405089705213789202203883173526633913534583054199925584025896240071633169980348138002436324141474689682278849790648912705727940784431, 3119220140455358128728916740625453946058192650377736454362966301627371224960531032167458021507794027106192624796566627035941389329100039319771828161020139528128482706395957820268948333347560765555958863, 3302059985308116197679099686042270167356471092172639152566565743396758159582961114857970226486033025812859376251154531521908419004008854279656476564693301798655530014590304282970884410669405370676202599, 3469281975532899630961007154433497001199389459669598046437550643477283081079771402852398661269474194528908391981433402170367407716253882038428793890943098634978856957821845935365597568660037059342389767, 3653912268167876055578916511627744682462436600158356101694054005208274401943310423071244232613423762497017818032014488596279372302467967784790813673750365786767381129627709558479659325810142314545822010, 3826515675283446796516206062893935984794335086012657601575422436808586270833303164711724021221045453009990229279662925588569550178765569246473578132105475904304411659919375540978272477202714319046883638, 4057952520809450460310305518678125551619305160634462653526939856014815138057579446157863036954425763783220829577496930044027089207811618686536298815836568895059669020613610625987487678564396025874733243, 4174144963023538991534077601536164472792197621119886956934034710499835516564517022349716237949796861527831412537608269179576951386245055036493212739423122512497397251749136063942443538087889277924954193, 4388512586681715447031183723456620242387363860546277435848675308373610617500778280674264182618146899614477550477880322229722212405231711132713708374717563286033815258824678565174320905512685806283229308, 4630573641088244680511440038292917037918471885006487436746136413652400743009132302153564262442652832009851651540227467892010211757940699662804554984227706736602936230693030050513513973170971076017391954, 4814798496976811413684419628703984209524846867194588780430982152807305996253468839522045488423732581069454980806688591119204439971255993715947808267433236525194748117174134183872597398259780134476704774, 5014464038957492731877545147785859178663695532396388384646351073212878652144315694807142174305415047440263416016705382997744284628372057801830786453292175214542315625872766785897716338875520434322876922, 5283913387968527230006453173257307619654178039686686673034189379176201229204862932255161618009793985160000462700397734484156008426513462871614166322897565134667225896714709934833307324059643421616777483, 5484351332931529848652255191557586837048738900099499673987577304828737514533770101981800557414063919611065779815895514123435728919113996403322329664804027519568006745753076513526998384088137889393803268, 5635532657780087523323460911908076055440919026357750383547658107361072001595336087754133974781403230273036907421245955510144342916549969941911677296400187875691948914477156393716106628921942549141807409, 5830588601779389717350429714606360764194879646016621835705352233607145416880230990155156216358596882870075851775077635060953582517577351830963780982554049438384896778423137409726974357314212441563542635, 5993586574870908476704502281465971831777592878494719743484058399430160693219787975847563476660949335051661724201054047829172852690602143317913119623232264770830326034062772816906885808086859343454221341, 6210243229793010945979255499405407212008530735978363363171214088307312523946163515210455847275377351004492289602955883427315490410756012437348353023302369692735616610642116754432081897851301635536831415, 6515808201869027144124614423067423036425998194768766941515563945084858465280341496874121407314839458189735184500111323427460571990908715210937741165324224193551350154670842423330346697023054321701726433, 6782697547133379674393573435752775655889454678010749997731238777269326665781296157927649430185189349108387620354618999035475238446550210111060241748495768494787330037845944329223143831642912612830165413, 6971742092316172546570891027766255255135831559524245639725569963896684770570219151208629177788325250979420424519836202025936358029511874027282328998065875698422312379485670143629050286458321150281378755, 7185994888560956582647109118813987003116126300445181502796491613475726020997340092297161965287404407475129367855114917254258292964171246186117075377367852759833004077572902811148880817192752777721366716, 7373478714053279232466260052277835158059702289589634262146246199155335754365586758719721420732996968293049772125776962136040117782865759020842882413212084730465729938478839609679683444210710344468702073, 7578585678242786084977243986030942846382325222964953245332734377165956223237746692528395873786638718593425886417187724925927833529446298845113512320776729382821518413926684838964083170060994842154328718, 7805677766387828192985941406351719041923976575767744638519851391100590626987834562531277462262506182150487146624824135837973009026553598658832677624962782834714901444083110412642001897967088391070716317, 7939372460788364966429693929831432798829780365733937172715933873397156738552871067729151716781684691907624707190912004101839443498329949493449505137895831235417573793262506635283035537182796132546334726, 8047567272977701912387821000041845276014465241335398426558816967770003583922102713429183930316883798569503291593323731156788410488929235242302516001901908281801675226585275614323153921282465558557550713, 8329983881251010630739649701156522881693312175815798587217929917621995742466087522402723683047558138639156911737403922028209928197598790206267224267069441601513706009329938243092392186998576277254973767, 8436489349407772944430571643043873262574993204247632550423850728123540392248084556564883534062841623329234629682599827084343238230909834284739888022427360392054386364134332469806210886371589335443958758, 8645485410950157996092213195800224611970577041443222596251024045296815485635029986337037136530460283954391081007725796932672433652344882381366782978342954088343529935647549178477426119902640317091132563, 8855075538884388717358759816174167365300644459612808037256335454725034802749928383002397081268112948041921850120079030625654104633878256385402667762012259851068903892533867656872730913834629543698076607, 9077969013639352607147835300833593470051312177647941126916597575836052814283375729587195792247068024578116453558857508391107891382671700550939375790335684017675217690799562139193090604775798930306499724, 9228055352730354409607704796786928628701235626689338475788925842934173128958193064647262820357198100496517050771005941510088734385517352853137805582980282679104241208206993893745413952557765963905911935, 9381332188335966088464850148098702066219509360179048189645258204959077838848018044764761561797303372273582795649621259957268715194872335926736185415800337735846460443230557503963122699022878564772609071, 9584626075105358322856792282131989443555138039736093451568434207180484442637232822682346222766361390937430319922253515849906492215146971948768421088376816843383973055975640003407835527991107817126380508, 505037552272826253264535028414737062999091043234054181055720250999351100466700554964964159120445429973821518089715818554264780706854835801009678458055759272307031827729819628358]
private def fiberData21 : List ℕ := [192277527116057646548712278215911481278775673906737451216703709249486792844302334596129356055619891563634523580844349824321117916136692921581613443843330099365143955297873000010994439947629915841499927, 403130611508970918470055193968010241248812584778546724276419736049385081661854622487941378735720686356904786642084549923529589668359496890717573026658600112035342659809169971747260223993790113132327307, 603703750751821411137703559969226076215871932908095323847895781069408467710709540936551328574550273659523572396824115592098835656320941833882410760789937481110178485459417943129860877572631664207944267, 811960842930679897040950561877228805974755135491515215409082004996891266591494704309575079392099272227543995798885309838675272321540209988164160054395451906642086703188327246098016033210916692146735461, 992731894693711819354459713228469548818429710214708266603098880617479410237699204634880367937701230539964155552008186804915116861385643301239768401250875427703121361222445087571476233133439713232402747, 1138014896344746845590885856059869630311812424388334844060335994120925225289378360503827968289780762891951208720523290535095390911064162022829130224657434217329053120383589426457483966414858840779498223, 1301577079191746035128813366291034929830818604165568433785205722671612733307512928556421330851828809524856346591065737033201520373898598300818233179028171823516867593979944020378997381757162784142778447, 1571782844262169856748836617610510434561384447128018073487412995958580253903770834389536734492839606558447819141828782703307334289673618187554057952757303735980024718845143722123096386114486477874313644, 1718002423756879710970476082729391220355143076070838741203581568694038735858862600294790238469897599729863497205506017433302521434557325241555948224517748445367492333094303058020474741309573792346462509, 1880497579410707837441463913248866301227250742704687423856057986083517136900858403462338131987240526626673697884145492756393108572267302434352185848037686861101378182412948320229407008655965061049198817, 2050508279277229179662642768797832835693311669698001093309535455995855097631401919294175317576305805105039496116229947035824552778568649868644333558629606599695808521873897785416410869008129800096316409, 2234995055747744415303204091055895771585893206910778654938023692715637858720686007040751330927024902498719690962670987923474857692682479849625442856655782314708074322476966796445263858908358470202630959, 2437971469686374859706892039630383299280641025072365249661573987984955793554739842241034142566597572114748927412349539863714495370285628863695382681278028921696119583810750091077777321574105939122131510, 2645066782026410208584624886196073443780306101342851364185302537882002165461109313549168630382375089424796105076095382243426426157459613873806262967174394173996090502410991814111609789382107549486985460, 2803769564015220952082894862956474954155929593205886033848054152693146090901452139537852993953093208735208790699967321814857257369278734042410027017794295648324813967834027351352879091482712871499537300, 3006694002612132962365942786271500063072497041066411745793751776899043333760122392773518702615010993752737690865935541649671718533601195522900775163244819037546332677125562376117122407213180600621600908, 3198979997625592670121745079296316504384235325634656360876513322425361615871505887012610353995078811464524076989070283655547244463965551893785414761297230782178318845761399923072648898641633259031923908, 3388086226964121647682449408319931091198422425922081969127442504507709161463648468850642635403911861881942734284861838348664802433394469926861184894787677798802835746679729809772910280797879192262875233, 3553115252715679174570268363153209514826858174104506700655565865566590324418855379406333298697766302518421490805149487620603793289814089550596131038106855669911181391380311646981877785062267291953390095, 3703775437363848333686550437593261124951132582329290345802496472581951018605053933315331871520296306710066942417927764556021202039786321519819101981405218620731033723102987259654429102883507105987914165, 3863631385332269233095606050580141160644797890117676013552897427246495396704210225971313826969564834723805538853162343423911835709209646698999026005589461043486690160429097416135603611336288283321125848, 4025704168453108723993054569579668071553607464515386387391319433164264833036013811812581766905916339981765318900059418615178564877364471143046470239824773895504250433747004107472661350583668191504517990, 4212907020615817482670236968254826291880181566856893785931310998581480732402571108701898954026240721673751024252212441540567517324449137206981029161053717913646145921559483352038102304697727647493018400, 4467428501868667216318846670520014110478217997174736814686055349524681209057166620376427037862440344274630175099291084195250016323314947104986993278844801694801497088310949510670135908252749450133631034, 4716707848317806400922627041705641285112374601718128318696096108364389926591183877064692797758410908990053526152629659807201303783210879726346321469961981526900413530438770275451781315156889910404193363, 4877664621991555929594651226281629692607269113861567790241850514324995954680174737435330425888829967010812947502753664094110689282940501975117196922367808405526812769841879060778895434060542148125320285, 5030032984418737411794949216782340147300687542470079587297651463096210793234390082094038667456164031107420058807692718407562130246253915158827250446449632775253055897346141872659911832732933355869016251, 5210511091028453171477827463086543235175370210174581381374153483570337244955632748022316711726815849959670872959209842838180080387508876391090837625284377018286288413746610735479812533709484339647864896, 5440603440130043805033752753885153369129040004286672801433873542965793281457530057766949429489802777518803203107249783269609748260593758932301395584306304357302438052763753904873212267763286982162196793, 5598788804874318400492138422437580224938996948504883446754317105730955811560442442186382169727142755794346298167751328171179949299899482107300601334818342893474103044327120962960566711204096266218898125, 5781144812119871038613897823581919768882504245455087654553457752642319724360032738328090598245774342301466742948476561640166650469141606622403961368373131802733058632238909530496599546686719827073348477, 5987015784381278469999973531122224160335076918413744178807188499709584262109344722242722996954697649734842157794629220609653063582098285509297080365984973716359600442504924333776308847781824052135149855, 6218572202417687879002817208249223924753604088540328282522984077073344570811903554873519697052911140770881624779693998273111272141761536897414046470571576121162035731332526727466700439480728080385176572, 6377499383425045419934142541169734831715037559539573865420679451512228111720220938842375546971648809554946635866888958036997423078379095372791728968105581163425511696634294701538005421131019379444873846, 6560823504140727228017085231958261641429303435842192002137437767604910421955403045408276287152718619812199557415967656898112072833265270705449614188259127125863147213803107009638319052343682729336234218, 6789698229076213002017585583444147627758141875534499284410032692347507160855772282475204391724618436686710289903000711772441322468004061671478794749576810526342164440909699079960436065077560051199088926, 6905695544748643160650265984697138459842426462323570143916320274490512689892353354899940837891381333857265742290175168845806530602943844819787514826159138991478531550060603322491531684274139918106475194, 7095453436643826950643315673182461586976461226966289654617757815674163502133479165692556594984696855757121998137194193112670296625739842625765593341033475599624164083213558742666541422959703842615425667, 7293679729376400133966505114815831612059797894325827491527202736140262229844700676629164726010895151669736557302138104469524678052875741691444735894393575058306032164286246380381119138560242261628311607, 7481615638013945456438471380749347956067847628940601568970854906292092823950173274472580928117280617312786369690877037543819570746408559579714383794337471881628481456426551435353095836544251273156240486, 7748403733603421533305307845621214309913022031903382277755468945111135232387388515620681803956621128467368401330618469820834094698301561112671440965104849094384237267447850297058665850465595545532471347, 8009591707066951724384924715497383286383648065837178148667604566405315547535751689714001655214170176862924380294564215936229050408873266189101977799190213709923710307654151464345670202537729790865334494, 8295153114387226578116297766450887813753088059825157354117810539842541581776082137819891009469947303122568375561537733543790151530464668396697856515592387275026116283492874885037609126013634030816869330, 8421632217742900015029139521006735357879590441953818847369272144461642184321315987376119143281968672091724154710557870444906168161838768653716410231092587206668380050206784209772356971742820469290953341, 8653824311496079194116974469994270241023275460714066266390930750062096697129152323421209289875298996944716936294664962911690514614899229093094330885049854635141245603854871665234913513350350137368533816, 8934992198005602716787441067419345969539006725423067125202683892072493079773738668052804826417881651480005589813537945327949123686479047468719976540713413816687399213763642863189411699433659684250255560, 9144327194195906361409016345414123073454337191940961479012060134085085272419774922928174816112850433301543642735283457203406419549687011172966702265858603756346893823085864004553200704133191856242518588, 9336184246708189445112170468911931607421622762229179383956707086779527878543140216185564237023504780952255588264309858223614983571991017014438141308100530216998471483445490294969790204931396165017514497, 9470969693017783361921072676259147387172053647454687459481720372849123001330912972531961897023820126339029465746476742123383956163230748078642341930198693863409244712349577089173489036620514849409977519, 9614513930246997736631482989341040812305781665146586427215934843655535081167079116800680755867236308433116201160085299211569268298103724109692107467778507424137038179746521454153891639032219352778438805, 506504948119737524652678801490545818105954391194366808387219658520676833952907990747986075122715471001322708869516170709592571521754879517840070083968973662994330864617701225581]
private def fiberData22 : List ℕ := [274674182986195313544024312876894615892214471668747997271594086458419439346699684286703245724251433484102869922369335827917980564384410754591072746713936657916888153260380681081791944984971296568550527, 444050229125079935608750763214617870507103894702962982672029718038703042820710492448130444376262488727799240190284994147987246543601178424608641995290358504543536654309892682350736152619546958026761410, 594907511181978614366449846685204913254807948540227376376373899133253633205865986059684729405011762612341077491020696436648307240196138690391366400989033300595514204020551409696462355426685138981770197, 807090419313742239796262323644187153960356036756397365592417050139557748465903547361040249312686790351830353093945799319723032149320615706010177357546389187148797630181077287948135700223740609392772232, 965816488007876513274742641968570905716096618773172013198744554873150000946637269531871814785872780800482945037281841240245399957388292314787582980858514213625825079719564596286492715428809095988749203, 1111738012302679150473139716211741897460240625611970313559633792635853210266708000011543982419249275774956584612682559866477147994919698318578598962352466597338721386306365318387132161979675651946996648, 1351540914072051991646575483075023639997237253671674268924022924126969262503207353240329603631095776520621348316914333997573034056130039367739586322604463229361985585255931289191593127541240324478794151, 1549617631747638133658422981223394132080855484274130951167051945932666259810380892172499038335790491494341719187991703607171952181633277958161685337836030654654691255562470293854534971067667860319824710, 1815280154982898678476583507635067170048496856216944685045221332858525300523280308130995004285751802073175973982521861343955026273126340502057360197818302677344736955417426534446189337690231216837787765, 2033289044259699864065900731738683785930799197850972055280957919188649999937564687907367554218476560699125224058512158352346545190145484113958923463206444235970454421451857167270495663239028710963900810, 2228096718483788560908571391862012498404449804575416391965013017798247479436717636297070690467556543846971262010372156569508649627246725082863766164227308730550605642513161329896214755800276845667714016, 2446055530507454658476701509088317145384011111302678684312476738255907279489618160857964773998141357944138327576333701401322706712498552993374361071681187891568857727085681238114300420762284552948479129, 2654141877940125859610097524099627017890978776368725881612664891971468242345432654385888940694196417088952509371457099306152146724716614566731815781731863493715515149562618982702387610014502025187806015, 2809908346142183251495761266979038046610666203036034264187239357568784696458814944487770590150281547272559772800952508234993383274548514565728286984154436358294460984407641284624148137362769027994929979, 2961237275085315357610083812109230765579453102365201664199769644032380152703600468472063487044703746107058696462237298693618046672904702102078934090238760764560360829094563405659636442594076331409627411, 3100444711699010533278851090634155453628355397790178438276222008876169939278345235295726293238124375496186301475241480088422460746216642152220023778207737705436092430679938543122351476476198534662410913, 3240806701397494163458642729943959084844356123634583114609810394695301482992728980790115092183585711768051781925018839500646614447451201562508817716229043870213605626480744284435803942344490151112739913, 3437140785691402016352592912416384609518265398300665194912347809264395393779964506709131171471348794213221346352588781156675943698048715217529908865209360272330431585059484393113905997065198682623132146, 3627559757043927031767009477025739011865363135293233193552425458745722051388861650269330205523526842011033525098671739183334816963535346963471593509877131851080253279882723632724752838944655880622259347, 3831446176810493249728671474703908204701616607133379610678803834933877040827728884329803161915115070632422199676217090053039518120535480976482142231817345712531544100817401753219021746539670989411113864, 3996647042586326546477453383100907942233766081196937502447015462253663735462826626381948347995401595477802456785807843297200913744716663887422470377151937985395381219787485956603273309379992871917246916, 4245792946719819971961211015441639408410978259832206645698645291181095864644998344218380002806918089945971371922934510852676487838083890077304293404127174480065900756545576322100933036123308289744398494, 4405391281107057549870337695837992372778980838038604434825321287615657908102125622171362401737444010602036653242968575287109630635761905913388687911260683388278827084400636094853254281010666094653328421, 4601885890360229946809245414000747742806754979518768939837060228822419898781640884257503353468389588459321039953759635495426746812655729632983284743008366104074355262884079719522744704662602863693468017, 4760616265966443191060316253484980520923271110568584134407400169343753767674631509698528052885028427618669178908696294366625333315373661415366560495671644777444851275788967008037782789567569583650729111, 4960697245580781604236490407173630799775361458153132698676766918139748370644624313483575160815807518368862078983685774958771961390593368893989658495945660699230417745309828035864320464262013734692788582, 5146943153195617655734512034473186654940988258562622147783600700284856433270164970129293746290338234824911052126508943056946468829131956026062813301932027931739437317420207911447525001048499403266919088, 5256572250716939532050148553370618740488352027090811539995817647072679343259972127486230581998917532298899205395884899391351185686353540070525398791983710562625037946645083994593674317534096630138553364, 5396171400302597367055884903706023767010713428240198962949619175026723276632274923825958427353961269900900978763305941252144748457594844318874485024265890167827206433940004698050077391190602941050057686, 5590805117787010439761078231581068915303058253184150985935220239091282691864886434580078441318152699333565285402246665955582619522090934114471492157609820616254435977796671417119619344832003208425028277, 5745406959136677717287744459034904329673865287174524629980208802687645927714594241274580075885516008418904410748959706645505957631748637099113877276075978595573900734241257917208805799569486639141511346, 5881473465609682990659505363860031534475759162802698151425704524454173541853745066702720065377073201789809919457799091026889994297023033622768938452004278090056966151206566696390491501334410541967719129, 6136824654096242439580002188003440585865421234101755987651794767761516584701592508634954095833388776127160547312059074498098968571489537172923546678007232539562500093306021411153466760477547258522479180, 6327733887032236655745273327557013442611081833073916457582734164724485945651398625268378106888257481416839718422980721623983030049238197074901976429245621431423700186001141772000186268453649589457140786, 6561393553708373491718752313499638003095019208673084555682002748104795941555491475347927347260963114926433598452343315322857305076655367903360407126368502359647852877448856878506036197274359476687493471, 6719554171743841611935263651271909586349151199464378726758296389803083263944643279990725947444423769729365647271193855438404450786207642142073163297655978624801509877576687363018044687340791847733404827, 6916873378279467605479477597814263622624080514454132152636242515827582440567428990194441037779598670838028047248126193786756608426851747309250641733028997034700234702715136056580649028361947623918328876, 7120499994702451020842722397282463668815519264396272354616400397883966741622276353616222613290441115020810086718029157731510863732661741726618341149706510265941162527572936411462740843776740883891083876, 7359103960107306292333665844609724455327289949115176159775500694274803877117960484532601135445290235848933298572181286347050267069414272415810845288280840065357527167495844869827066448814201345909219610, 7522083902369024974005964702297134575650300866376219802208247237060913314062703054476767278864805394435039912946149392040302516795820728022053302481522685011188637174337892003650439636034415571385867455, 7761579478168158635615569017633939960157395593880311918068330972602658265969862997388592233038658206273845229418173451632597542917481544466052791563064399406804168674573347653430910599743819890672890871, 7959201046733141313742938834144590749141162369841499866237440891753083128570494061635350115165267663366028659675513581335508832361172467926015587305060024118060835262956788193722661846861303117000369174, 8152421429647522368848876273881955695039025037620121985263481213221770300802629663511636707385557047755917255857631915189215093201188293830426718273090748194405010765968381951120427857251821520762993725, 8309538891274659112528823489860384812606496213555786929839425314156495368650939449402963832345489609046335912252669914026317349544827426806123729133853584684124160195318423072106971420689511662029076763, 8613335753328253217172643225148321557164133118819729037027807227602990294453827601111855315925181635713578278840297297795136260008985918308665393452860414561435638205457414542734330929116917629203403161, 8796919750585191904076746191741137911511097441871949541751614092314057291752884714155150465261606057069458959241280099558946040165714499590935996965585437187215846186087986261310401092664510112554590358, 9003357122466393019075033411474865554176458898553085102265405810427039633858524337219241665532958178491975980408515044494734393892547026646666290339732327858066464962204562479661828266761306421970547142, 9246171746020764700622627720035921035534522238655922567333607908658653592296071322865142350326484662269792046674491079390748929959118924919922196720674896950829316312346533322122655825578808461433201143, 9446025406553079382893609531871753087044268248744335316104359253126780295714593862846255065611930770680662595380787249677312525455673434937274320452348281825574524677960326074014048799394308544292311254, 9653201382856703339729854026879777090703775555667047797975340302272686978020207449239048296550113907440650074698443472893910943281328252531844004085128658624137899991262319760769792668681414038248829363, 505493541283661473350050817354445777952336210818023137881199486807500892939614913981547869018775069324852877912262925098713526329675235542554040011698268963964896314957144185311]
private def fiberData23 : List ℕ := [288276169001342853776517003907445813613051523723288000049309310905286717074358003821241213829596529964683830362595596773882142877017620097658511321497020490798279992277852215720193071564489942208967418, 484771289238982777448488772034056429192578790943310994965911464581108771263513087712865652668019994538652473930837390097685114954682498022789255944023306580169150527367122899638485374955279264285423647, 650683165466278061402457912864788032255467397387366714771122994656406626665007098382554393602700801413772009154034113680247373614678558324488853608472681148664183549325091574276010313177635812255714425, 855455648004568505625882778076202015822463360522380806596538776027612054667847099659913720611659358896101496845116131670348671347588789000598219602438389892963674886315350070858539690995282615569599673, 1050752196851390717235901866602793357863737524411807138412851043298223440341772759304832972682234720603191376018525092883381840091792444386066525360244268791423065119261692864071402422979731443139399762, 1208049382115482024642079837338396054399881719078933138214110524789711526117965156340488704072616209249088527876802018573678880893284842006108920081657377536163156381973461639340712441472727958815544423, 1334034719860717774986416107700272131221474044401741437665013965839047522790431606877892209018805737897917994067387016032998085592703788051105862524944100025572377379705000774728752137367502124457260081, 1483855196358712568297197970903246240833991201130098392124457871020376564193829011808667368344712956601252975485667924155867813684472452460662935387335838700205286127563474628198796061090985315980060895, 1686765181216444205946933033239003156761443757092448355287460861510294954387462990251455464808199616562002032771262809867626388102189938131137481989520779766273792311102281458422661586576811189912252636, 1871057196237307674875641514539053072912342941328542987710368910944732801565705705263860072994172118791862300099401791711832481455159280583175983217089271481811558074493622592883165978137894297133976543, 2059767551783848253471333215132698678106656726178262138458835458150405587304519509258074919941280567912726332852759689805716712711917222486581785103634847349124282145233353564706625622667623831731499956, 2287146599143978582115703748395013931548365493479962571616310515621157154309348089228449857055936756970270166103100261660720924904827472215627221324366341301435053170483467203187936655852842184973677224, 2472941007659607230443051478259094530361681221115727702897427591461603110459655047515105469587825520003482257827174295389582826319008624154389046364904090164059047569312320223771137974344111242506151962, 2600496773933339060107022345729495860304978576739034843840912370938314795135275923979218338417259989161563138182352803770737750323926395368941316811558493161832302063892216101431408181959830066833089244, 2786483096919692552824798015573718556798826982610236466913499366838287146962273696269164650905530743062880762840030307282962571538340186720069380668682016694485151040834753798464742866534605988613421213, 2994555282566095892507815715553341396975762066309302105211416314952809620999782144524202100362431972161737816928985019214740136876964967881399914546584862783678247352377395982158174380472983576990277985, 3238428903259330586303477180178298077882550874578641369381709205978876043836336872469773171517767470164665860792414819790606029979900118590002475515784915187204773652391615771822737088433065715343642898, 3449510620674643695700299831835862447473551495271119812573514794246397933626516792193184180821088556600993112119512010281541863925485421400980265822619465415664824167602849867521156701297538369604623242, 3631458198302860014190836973391330190809237170806319442600154026212897510207533449576640802038347678834245460925713987729968222488084254516017278194588434806093698676390719825393279854046458360489976033, 3882442583573780801913772629465313459795931662856737007883827603536313954571852553884273476064013347976194543043653622521170648784358876522178527488142605855097140333616921510767605610931170908990722336, 4061994843241266943497264041781383664516009576306657369718435836936277997096075042010295353778461823978138630116913858629654909431355307021589360229838374559017158896264375430231633737442440583599464494, 4250850028949665480615635155226795742837426624111481488531309772951222041748029843068030069261342887862958113046017702764263745885096246213091563200987655512003647602689303728431074787625343648537983797, 4500360855307387014428250527719142425989003878332088982892568557083992588429950511413770037964034607018525782691526098211739222712975667050877382596433699499098907790133957924775746896406579406345695437, 4674223350076361671182005161940692478490642435164679101059134142413619991069425551250125652167329803213403526271187131959760239896758790012265754870443342021953882954458793368343679472456439785061136822, 4847011882845896851242404525489271703563745434655798382590891435147730628191005779578914134100367071385091320778111346806229853245492105394906470392752949760815668254373967268010974792472813414355424136, 5024200579280344757778994961911724296649217176710829223423110810124382914540405889366042126379529403243146779080120100331787427261195510250697214109232862352784935752706321997414447897712765253769892339, 5233660403822050400850442183478300776144386600555207911206535838800542764704304463681892043502743852141437133049889199206182557459281250793984550661932971113743032108264210882450345769114964016292868574, 5402479467161651987745773241976286513429371274920486806837466377844483229401930088816070069057044577246673139249537550511948586892189187130078239032399135363913133947799126597786516055492357430060686177, 5570942587205074722880272039193963251857443492798159592513132310666818551947114441376628771509341053193420119588716825016641975905764690166277544057976645693513506137615971074122274727127768524934175613, 5757241857144261445095783297730674599983810172632296994949080217178182926747193144431961310589002567110888459062053821478169217670814737755201913955495322234070439606765026395652288694793394096947808566, 5905634399301308040983643749203632533571567442376206091731021023266495644784552555880044914989550425742929208132314953102812964632114095065568058658089176477777800541798098880065211584110953115191591868, 6094214159548863457678837979487562142757761836096263333867621025825683889004537205992553228059983523462339205222521802941031350313534292273506672606166360402950165959940954571408790888518840960612031296, 6306804037374360348325156333160307310204968252311084558940485078830712824989976844909620349407470579782359322117858666228492126517755767363336126585641280119086188454198634833994364007057045313977893037, 6498868626260163196409651477113697371910468236693572178101543999521361632417263009199592063868312302916999066681621542497318641918885790470808919847309311392026590092106073013781069889871307678394502120, 6661117410066945463755239454973604444231636985951937393494493983997934141562556547721001144282070257614564866461067929900547036392056128738036336364589811697418709516971826491578822675427453481199300965, 6843159010430829641764502871168369210507564994596749411219367713098660663214477591255721961541361723939209463910860590469960889624898410922261492996390001600616677296005458499679423221695016483880637012, 7061814525355134995510622219215656261701906555700683269061636325467115135180416988738001463287415745489284642754639787706223733558435718562044755656751709279702423663870852617813612825602641857865099812, 7244885339289458332509485226429758439109682180226606943326848493309262963583055497062295391757120883520788807612497610404609858929831617642598690584571535648592472650493911175641559580459837054479923489, 7452239506198398547610806362290274032951190877615978716243643832651846081590272005246376615049992437236568977811909505731711290486121638010300864288540226395853758490238833192984341227213786338114173477, 7694930834408617903756226161452071164888570161596452284864316254466684379723842751602467568709682094904960758459010289502755116609674390348179693725259050998497602874396308003899075323157346127678126267, 7889547835060128381610063921974252519710166844890129827351101865226552959436445250222416997540535713377595995577224259508949017813742547208203125861060620759590454903640057571068306239489198351949874244, 8019896618006634325920379466043989692979778333629837424235516086749288362254250010549529013366001309859230900401523331983942714430779709095382634784159308383099204542369522578464525078821775590953132437, 8121407053192164478049617902500637788948311975011006694913279922154062482819852575130580901296360956423410534601434484860792791888458744229693973437597276080207073982413810488118176601301094639258612892, 8346428012283950440854531163242868377845815564406464518656201063457679460869311771305728173030919300106007264342520939985056506411016349240574358993645693389324524550876722309028936433953290392176793725, 8591805413365233616032520975195463693582474624439618657025634774607548684072343777624243250111189585951897993171803461319984164533528422070556815280260115911866959040609493469160856621721296795514036400, 8787751434875650872877880988594602621823425159204167779768099433694493096832333794499203487263009381432506405803958670850743153875664799283703488446613984708153464083817218643671838023045224947828151400, 9044634654378506551289293124843299648276230728518075941797661174756930078162395715462670823114252291805874048294210809568597778564096438956217398762975020603606691702324944484896269861752539610675753830, 9187126610280668913781891721500083750502310140732196502243126075646140320285494171527452449043847275937178927000249939855795022590512820687129244024413685368904889675829867785255805801718441201298137804, 9340186273740183187139702366614802716724460289751887450891008911848916560536911384333075930275393893919094323960227344530384411577504027351294642746249747116224459196526720637934533447574918102304019407, 9564439063816655651201886249079964347447863080667977730360784181519306008543423995106035834508912268253964245594912142551880301418115187722930738673281674155496217918319397892132322580796091980861954671, 506110961540218929208928726436734313735359957821246855579039007706371697944509533495381047451446689986820275078120797200135156419061865491685895146091238262837909449341815495662]
private def fiberData24 : List ℕ := [206244654388418999796118465175356643161179690577884368792600594044761379684160085904596214341508202983258656119020943909389948924831301856088491712152147875448950668920358840963686179062571383545577910, 366053955964283774832174738861573034207758349328113852769444863857961722154517837154860322584475841372727048389671814889918971124540426541164027230144275513077219624851870770495081317579411260781105269, 545088068429116519787175159794987751371467606354817065592830382634921629466401667459894685803163651311604188370688514181853450280321303624586892310858919587597004784185942366177934883717313150455804784, 675079083021219995157392820135554243612311310771301978790817708567693041651358281821320484498645716291945281959346290262650152561314803097550649187840119829658678757281807481514753854214715839721217136, 760413001688665481062658043239943830313341893740793474203814625681012403953647001011586317361424173948041318019762828252158175279133956768651922802955528869837482068227610860108477809181323774114251733, 983165150232947304653518840469986745794973519906218947930187396991150061162728989801888304954698150949379473013233104508049000649426707273471467974050649616639211002035417896773515750574726330303050356, 1152083565361473812483617529573105983983636130968350725557922807625739926332454799240448417178125951339844904985993460846035078628623980434522531526652069240166024743050988933962006497100570501988799402, 1405847389391692188397581118987504753138372805683185347083325733935447038224781853241670879698933377829503332565328565904020686972911817599469945097215581297254128644801333731774681084305900813522549918, 1630554671604852953220836699424114782515975942270179353596466976141176760829847906374362400757489362070144995859573909023480635805287676674893977932080344970788039956749333592079839873967752203223949846, 1860284945390238792800666422892805837774868289463362910189140821170465354962139429287156152696907145783719833456923721767336812423222060935152552855521595433330636043115224455737635330948491874074431940, 1961826478185154237142143230169577463592860148308072220760952967942440320501488445122874903558021915405334814157916356014365040269942422443328163183730628438749933544766469584224861844219070572719823482, 2140167391656085197533331959205145994313678843414579256475551746534014816778255415005080559706886189954379846036887593379863097709719624165639857717041903010640703525802585510777259018225926910133277708, 2323182434248544480445579768803399218033602741603696566830813989266717628973612221658589612595617003380825617232191202216529878362574859536375399326915924553716923640889983753403256658115552792398486339, 2486865868493825608285562312531738297571391401555923385235788444500229701064348682077143620478793003219528474811241815588280808918910314067105490602379263273009839554484591340531815205190211878942808592, 2641186371506098467373295368282656220526509877533277198323909168486849923957109850051806295848943638728003854072620371404753102875055112612847205619735186180173708863670739090931444708724074683837195216, 2928218344711890314983350849494429043245870480573593023837318663101131441819319461165456609967753848069409805288125147589408528674864271565673524071277901170511584931024500337578616912197877719083174837, 3124026981902098928822565014432684057781780031710765214080124395036979894079225296000653267005787042441326487511344482987231510060965214694183673155427958760823587872772307997439847441621794951994404891, 3324344332370591788027510094950053756792250163384465139738067028991129687100758540034659027936767761475112812222138580284932640443484015236839027635568765160683994731559700858409827853334088190970895039, 3521734129015246715238678138522315446351321022098325842362292546049972133617930212069394545073542294638796232699165389453102496549380286510333019658546183402440620233952407817042305854005306266142302580, 3743551086805070607546337098422282770777280092160119860192044570369497204589988769322640572942966974102265826901222218974961997333437178084317127022437275423066008611747129238070272150166942442619675537, 3910427353338356648922300480195745403303360278558957794318523009430053888979065109684014519627703708059962796494549417764373006410943789876584771077197035852844504043370584836883198276365491881020136135, 4046049587720213825781630144352950131870652535054525052329138759398523952235352577218084671801092410900637317991582291644970532972797324670287371382617527900406709542045580453173381122708408103488103578, 4203625264437887835818832471595612087643810578654647294612271582940628745230679413538349654408947563505763856502348033379649583033245181280178460093922569119460380806136886521199561753746882196753278046, 4362481563438001116413210256598176525137982721816583118422028946715375396317344638984143028307360942090380320480708026407355779641226950186615705028046859138543606808322882056612412456873486975251882141, 4569616514209619214690014373510811640382468990216522052622634918568442937341316438451104606521784023611376170063514649473096795119238512142755971871216843044140926227306641356148079240190813948699976669, 4751938868906638520269354973047027973102936711552442270508160282761593036976773821355995385338222564122706503634156968810819908023905375935711598426008037466646532954389839891711840637133496510446293425, 4908976615474149120830746657213058806045319227471848768216880638751590392241373273367076862372565041843128114180785459515917509852670560248933690639986512548119247735003199023859024641306961862946015621, 5143813610877893478849791094833962064991866634790768543648432634156004091641661703653543740263611460258792745865462047251076999624367653797996281019683297750345522885478433961997205816959548591048411232, 5314885278964927506100424504914229486709686964566420220275322577229028773861800357307309034554386220016001486833282957907588426779702487230820348793563291874571755286539070363493474558514646022010123074, 5536250810580979816535854042108422983357699736253326219311122856965757511343582987143281014025586008828968281437313240640302850248935601661585345936279385830474803104691736653790809632806566328597701196, 5675996907263150044166793270533522191901559951481237201156721610198246224867347747666909318850032734855750050952168169091630045920061846913012065457575803450916136036670177812494033737998581237910203184, 5862056521131179913299637860930575970013787861280407562209820420382461910583577484799576758727233031708701321678128193474176786609119690481488877108777437907086923315721194036253813860477225470678702632, 6085962127884184864439543550118940809545208082696306818969409704003909635877167744376702494837799829329911065181039869384741078282816071803743715199371826695493739516660281935956689126144352346253654520, 6294487126537362648464458522085791466696790700058966613495410245567084220584728258367202402577922383355988669459933787407918464053449433922361744058291165053473720155204185549923716622306919321915975915, 6607305941231622232714268079191355481334994921087330112035046714831540581531517454127302194504356436988614514880507982047734330635843845031106554498130594072603902943429204713140135559977208515794448429, 6778434840588238676213608200027318075342612162098264895503986949258628110468700705099942243592093811801450998985998961779963997670814739292695175898248414451342767681105470832480754556193340122408008574, 7033973417503583075053442344305201232415326681596327694669573448502243582862254772069240673328447479186067194993191579867729245842155790822600653883695433466774042502530127029067411190105444948915052739, 7196920948367007521474278873538188348116131262279279789667226836044886564569229211419725852044268340224946791785259107009991588763565616788488353054479279256088856928921036345277921052820546317944222619, 7371377655398981245919261739245635127503334725865116398298302903192446417210254057176703361637412252545168551240257912929739611945273721034157292061760083696131909351745355435982997029925196005046894831, 7537310555285537147795108124045194028290842343388472017341219569372112804963571667940597199295426530399507511820834271162254156151378010126593129143310861240961280846991617894070392580937154829576639104, 7781287980721541329331271401046149322495213986737323722282922098260869220679671668763875503811250341481693283478918185680990410905479073928640452229172473811733383541309977834731420652257032576499794808, 7969134100485925015228636516160769997604007176545801087424771671353297927926776690598845627030842916416115671020782662373087873696041266954692107978897461240167109364795897731364877987850436366506295914, 8182415571371102264528110085348708558585482404844801522202034599676844549043055972099336832804568022545491750427929708314000465499625440845190731705631776766439045052020432743664585329161567934708404796, 8343302776893728190699626125479304751715173291506335564920609183910054252800897711880502042292861959955927242945147587451692611727646781101377567733615703253849581473957366431555008351001393060505422201, 8558118760814785945736965124764687955993201964310964161941019257691147048818218968532979822549174710401044153786121555910073915233728325148534350131594669489444260785490585290815135164034673281539799097, 8767748965154585407961425452449406862946270303679070503945227591916866253176302965988887985421329701947900757573221309018009054461919456583005521813303408171731335909845246340961466321855209829543596744, 8985696827271727074071206351059915397242609652363171219727742906094953176630848558428829835748563637184617368176886540838984298217427399118757557919949249476355476614181905419823331557018688089542560546, 9183393511869125996650877561297778723306557010680992573091717267269631932652485163952243216662731678621374050531800104375996057709105018847662131220941323567581583020046989831749714358122074941200732521, 9339462853151606083397090448150208289736461749763529799676596760925415422395603332307068252361958262400089565589829952673054261071260979199031752345287343419187760980287779510889024186907200105304159272, 9562524590720567735879796126922188746087720012484964797496579193801943030226953918284520778755981043175841226226320411146873783300515523959916382438098181184254108333545516143080053803791391620897968150, 506433767413777393440342397984296493739803746875913686153734781018441694037471781149429650321649007680429708807789214367347594758271663970589044802817636555299477233362606690750]
private def fiberData36 : List ℕ := [173440414223444495822311940245881944588255053881882417094657549357046762329320041310475445481551533529732018825510414621779758040883256051193310783427900811129659658971725832919091489761259279760820791, 320574379755399744927168540011280411108591868282654404402411121931932181361129717801099182346614567840699484351178095271388686005049848291228955551333445630070675865786716928683969014364357818151354761, 481771174309172024433279364363311612316310591071175697016816807737001211901981338325983511374611999463183064110736555656584192267744886402090270249292286375973545738688012368897585886422818859948200722, 672642885721706112285576423866137147457936046050105474030102398832256678102466971055717127125679376533578258954802268652029498930553582367914212650177285763905837942527232749048209657613929540995157135, 850420319521821860322954455393640239970607243154593988974345247886976817441769604996001986019249145394966673628775220074357755013298829521393503812906287507198938438960536611802871516705235181536877624, 1044332003402772630851183279020932253139034627818339390059423761030392832437237501758421895038933303549571969024831186339301645836494469273120191005115803418867839128951377959978895213911009588526878741, 1180691528095274624117219759187195160216226653315507194811276697255673441969209328474714336132395975899359202448402928667025371840315710884411185351497014606019355536733769713941711531603384611796347507, 1459013911642596288655157430184662567199097231860162899184840450171339026461452851458157785080396167882392920677306787612342615360531743234301790411330591299313292776557231037049300226135307432308023712, 1628557782571296691293204033423543503712456365341714767990563407690343901502264785041714418831765914966677189824990649415564265534853695056345837929295313630437018809528462221032136035304458220494491742, 1797031341321879904860157499085082843572223703523959492037415790430783248632418010634489292583076793067173687824137275368379023006945074641369778957565198559478652575875271421791431845816012510789397307, 2024794290845153062300122514522061774307229938862607331760518767936561447474797168512678330424461890596179712183592362579312558876221885062866181940541323754067081675239330868907136694369569137764049268, 2240372165812655854136136988217430267020012691947916832467215433041831468173941921233924946616039039345053815442121769836607488047977249424000284606081797770733302222421015993340138982917562117246275926, 2462903054285505605171315831799289578718717445321244046237767437954034033273362095551594533953750540267889531894929343758245917362990447893193452004463818697410596530759498854638691718058399358315321753, 2646198121291022922322157608864046149426131616546769633598137845807515049024677627694067552781195508160097031342290037746191130140968397685147668921250417754780663181476535238033326200712332991281723811, 2823372655922181261308108533898723245100339291911747652039461230404207457235003408300410785011999986868115977639483683462547279249463223952187670666435978769960243383434606171814802311030892276522525767, 2938208629702215877637259567099889134219135904221411566783451534660692534178434509261696681220659742244194138010676325919597095434094846678615672492873139651167161564519184295349361302968896533740530056, 3139582057475314189355315409003425980198629344548122829083579681559253913791744092606277555953260060543827815849626319436565711254708156473563423719951960217892963209310235551884876247721703883506375063, 3336657374214167328237544064415980063876158510543774117358487771116156384973370521153862762181134343580120546748024443805107755795485325959881716734973594176354928417855826557456899621288603010888497720, 3496443170104927088625669115879656409527472864661028805281628960030952479149373570778188641864097240396769389931186559225252833907517920521430375652824458104889814217972554979183423116622816110186189690, 3683219780811208134051938182126931256925461338516494798349900602238014583434209340150743738717404029346866895869115021053937976565037582587700706532761528136877549547613154546840160132447125866981171490, 3936602549861166505043826952326352029366024768209291862688691672252313018506425138228012621811936417408016588801613177432361179379057950692275069723342985757938574996110135034046145439867888075817506866, 4085316652841206362820922960974157562978718106463044075386459571265875456893349763634108724430497821974483868001860427069560847870528177312624252975377926298202971499372940348507540514486883842648369549, 4277296927800569841246714951613674493563954052040736246692170306555875658704071880017677944818696000212802350758952904583059433534772747896620520496802751873139878028009129530540204292855472338471651451, 4473579985851993138843710448583723449174647902938892888962538627389888770175406937257277881821038653435471182403675293615914548455800279735516923639757691252618172973264945993417050802459434179721802340, 4685852098818281752108017931290930061675248917702975045529710747063284013391037726458046464291552249462979138484124510483582780039692939912705206759733468498225795351513199658340773537277160024223693852, 4814025802039915215563228450361434884775122913613212779196200227864089308892870683555683613069927919907396545537556837553305106006818201580486334394047116487569312593531107415643195009142053932648207285, 5043511748028907262679911081800881711024393280469208707446528742086202001910751512845648249968643860426852112259997936354274031259411102712758788392878956104171310457695675482694753024993401550215837814, 5211696449636278128388526678909560878195695373208181532303406665819327969582120115326740127242812996629698423030991877173600508460506072805928767983063501036180997963851811013261979832922995222328391930, 5360784015746773015959813573971242051308999945869427615112745488294966984370576835933060875934888440377312320980129269672582957175263304531976492659074743159704563289063919240460812739725777146833140922, 5599754801335892448397496957095284563604044574921310846640866991505180726442391266988279948598583994481963035410996757751464029417611620583266582313745572826066087785643311044764965563668346854854253154, 5696232900979996027008521885513033821183994846115458249060167105504354714852502501821471762556331744627646992517618448343583737883767375559386201626562019651560038882151684225153412915238552983198440306, 5945305952075670972884438082763383746744509664612499444790588766756602612590277615584440658774181475725643563272580483126758486131435674806393001830444694803792488107458084088580740119632851214747019957, 6148927896626805550000929531188441511644159990205432543390144156441835594380444996166290616229243519156101297982800596172064160361456758877999489042830061754973141633273866578976325693498608868923310285, 6358682053330044500872502809688088887605188177432719958738776377067882142587201386237846679932360173606661441862047314126051982903713965173537593855506150433827017732320321334534515451950095815173127225, 6557674909091709154453546302828804277524530009215224512331180405556223620230466130505255920576009720591051583113305777816513979886258261159640701334165439187887367195228307785410724907878413134894152476, 6737372801899322318423482513441459185745033761451146999978028178442395607100874048427797318997736192585068887330893379069235660160562281440104279963770521445154908415640783472798210084860390205302694037, 6871196120597760311575578447089190938631456319053843927728333500799996376553547170817283144464284256452508147470190264495903326739012513734928942630089896684650409202966492717227632521825999998062456921, 7081058899944902376689241307631252222233329539987470152673787969329782691053090446907970274270865025895499409078299147023177642857704338879594956952208939309414056491763100909483362218579148870885647070, 7275130597748492379251565139575598352579761284110264184495695845108618518501707933722642593745273537958328349632414557465680843102757421417994995113418721179112094997858267251406150345689554132486758680, 7507896902031542375634902880308105259247704363042489348775264858218473125018046608774861210985006006588197061784306989974362023029340668557474711999065622554422095806575465450946262276138459737348944900, 7733949118493853779417967359628053539147493595830954257062738775257365066401416279072281433134957747031678650037717026160016984105757014177189127750491323522994325245607971277793471888975741131669413902, 7917258493478881506020340772505683793459246384509079929922047875683738798514050748426906835712248299358473195028906287773907380236372119083775627304572605353228829052848087843030909469377044090518069811, 8192198539041675080596574249602081731050667162873229656321227623466048356580334069952822639778557964745943220766171903375782442009808817129929402883216200604108887167129325100975681331293193765475944471, 8462429926848788796664404866453729906814157732810503096463401925896729147607728016368425244033004588335316683617108741962242086289992525605774877210467353273322140691716664974780932547627207960426598604, 8698545281438683065464703760848005408880023247521891573634262538957985835217528536318448750328615528897315497146645173065472739394286971909554557556614114572000153078520261921678580005142746253979345163, 8913230670158107321094187193125877348138426706493143873352487116943124251634361097800073634528770754798127281823015722192429207966251245612477423912905665082647811588235312610595017564000209721427550330, 9084198679475185580573569452377415349595628696513526366011834926391920658992776726061750482024576004120395129854066121291577539268379446886902013745032703221991718270301727513633107468770834070997797446, 9278612085917114977121620875964795671875541456476309430933101983894661765568378993177347734994627112805841917359226851254083520341148978912867576777318419914838699581200481581691443853398727067645690873, 9503029853832943800567787564069810522693231411770709232553915035628703309698516935944291222569900529188676210029451196558349489705614621524023397996535393244456950532389956615890947092965045072788195617, 9631901136014316236860638836500832597246245519157433892077863937967995372806443552187739297937411822617064337284762082125667849851027415655610421648499177398146176615922604677677873378705474716474559070, 505366834270431421728042348074984203298479371226040042837340469281500163461141327025143996558734669214960753796529646494215312486326401989212186459389590027577486439571074732801]
private def fiberData55 : List ℕ := [173050672279832109137691361548206214252511760691572257802974443470244749569162788978955485848987760837849191150670318022020733910014388075440706648669834335623060098288242179455811558689850683601977350, 380841884576792043698372805180854271416972272664552833041013696827429780257125513440310644172352544390517016808690889147146307113272378619637336556111714310900649873133716222240131483435040875024231453, 497468525059070093358502860904550671935592980857510635467595301779358682008854948077333672025969960681331243675604229593272158376852039268732810244274341703217757470482518999703475534483871827514858300, 711554883418756567970715617048083397481147420384503510423394353345927417527884827222125860806703895591977523247519666437600618558892139589963281051549166423604906694395915527510778628505166395275399819, 908909567486947301073775727631623893523355144934598318446719393079240097000128734859086292308100788333206996559614448818868898912989328971315186230557040255635779204437285518812987701075040855049912969, 1072980626633874003157306914155879053510638841537447754812293801040229753605547199558233830993238144516334358145560870475982833145871454812630162222730118950265692650327173829388721471070750020959487087, 1300564947323586688407597405722744375487718936961965385001258631420395108479097594511897656894606637075091295941156504645620993805408713405315306463133161001633067664401337712115594912016852516614488699, 1498375364494690200454627942085713675663737843265009024682309775898798033037621012625583835030632295954359355557828679706794082472705281650927834385706505851716678960634364136377514861804401665879563086, 1646332759307776611500630159537579712860618265844339978654175414085283332292452854431905546693870081765509321269676963394115489062579068943860020765418288610199996399589610592650162949036355600548184548, 1817801615202116284251847540876563109783195673841406837892681494239886745720475234804130066362457099865214985304639114579567112522997679846636575208209813575794322282695510944885354801020510158156472602, 1951229644056442754750863403218707349541740915282112104945465668571327982568586611047416163915457876131234913738265300184033172011960239500569245944383654875565932482193457412570050878560965849847239623, 2196834802296209626922705467202900178096729562277346572248468066546801170119972099011209574857158672490041584655701878860297426503134593647407954396661574573889911108730535409547597466976854931538516778, 2437824814589799030861876636331769817088222072288861477609093039824856756912733994204472412205654787008512097477545952654433076798404405558706856446591414415682228365936006207899813495628067629148353697, 2644258755533333325971565646161788320589589009478714605554459104636904974861662757100795487957397003832528000977261684353015142243357713687511645280397570449992156058470847849779676153374327262477657230, 2805262175574376866467257352406957720429282555963925574131762235176247169128056138662083207483015011383273306892172424876836398632321700901120202255988433541642767834576327534364272524423170528312431791, 3026153432319861124383903898278182148733392034399386947422617886809568477101833671780388635626877762256342254784796634896330901492463046165773899278796274906943231586192408837620807378901547174733751394, 3198956126936476253630396236099045694468737151129165639025406656765015386708088575542169187478178889185135454973915469085238250823193980218034160545630191815849845701914293512663300789748655618919047828, 3404661099363918166228325351287824470012881228811740273134550648186182113459824233098019355054086529465551918558565888444220864650368265338106469661295316123637751837586388583278659839226565282368941049, 3628019140082133535049410802495019716289822514405071827613496438035747465702603080486900635539007272968007229154866820971770954973185631583034905522894241098721070722538983950216415171416835556947626199, 3798708366095144324054970494132302940383460089512664832424725358116257137976789396556208954919687485856856909292920005464487308684486462639448433307537184014955406176809911589780651867920490307511660643, 4045851249355535997590546879031641224947871380197138853948526137260877037795296802279743521441389961382438106700972635620992790389158670652878789072116859616597459346564762507799608774923393838838635067, 4339220270103739344805207825362961582220648784914108101536431584650935517226232897756752586203850885164592043375385359180457989963277695837615974752506714952324962382213217398001607756534193538131155830, 4502438043351147230503383807589588813250888711091569833553578317968084234954970668124131053182708595059790666140573311174629853492716940543247806778762994697835217258594990721725746552773143448104313121, 4681980959188627351640385660484935019209666458963361794558955505863713999972898396824981752465041124145949026121057892227981371159234991586913596314990859702839212092856773035219556040658225038290133938, 4846413947626087090298291333200174761472267123699299062554705654778306778113017572298743727232829040545125351610512700565636512303555351241742311418397192675812952777139984487525231555438459602219528758, 5018515632260820433177632778670945510462623612137530962264125798102900279542093038115446576824934897068452280761161492384853657062074637296627035525889434380916194340495377385550562885097892305742290007, 5231842070524217481233878273873856902380012927334967772000263763859032023152017158737151697824151458329981021676663172880730629379082444023402159508952254964101821692408940790375551168853491016493760936, 5425485628878984173901415917151696806950119323953168447292237224056884074270195353929544928825973432776933806613513611711946843375993008635335925707502799943715513389434420377881736804841961320134150562, 5652985489710965061400601188498612142849502750315248681576694390384099041574514439762851316786051949476492806793783402191618265070968974954678099990680507741567399973238646648344755793234579664227449955, 5883967186232607545070468144565697026758986247483572688469080982128132983140902093060553603356131517074550531603840682608360834383984016715883215436802172836964215198666599092116165455576500745977850829, 6112475090884581510818500277248323601673198157267708406393441592433716858169215386296164058115157992614017106724054302832905460822396301176588006287507413596627220820346325809980540430175677596617010313, 6306650301311138371003920044211075715226639733382953607722089909161383193721023160099066408525873070199596529813368656487782292097811823857381465645077977686377714793131570358611404051661475543611497133, 6436255004985202285696357924960607823027532418232218446312038297020791767014142828742179854945366489370846413484436508082080390791336882320212629630699533737506456118650276726545356630163844640537189550, 6653921893740226115040944512232700342942597034330280677156966246295902027563468702781472012240251593725795562815861477673753528113699176601756435361297920905139243642810093957307380950779250394171372089, 6835425344980041263916257503956487970433064938357394111277635865104514022294326065645494207743583523299947734060713024618804710223263830832239583862077247653143118313959680722122233882998742423876686240, 6949074500283166388037027445365193265538162182847513551999314105730767918751860324574705319191687591736456474541773971819247243717070381645016929765286794234770404485706302147071970916404216629044771973, 7059364239248552136022980149288917866635615398830419477798650813424457789046494760714662531563301946454200945150140316524667969092584362266740725029568623552987347124417982678664189226006762229970340033, 7233284257234550506758180739353481391161018762052264856474568300825800375129004166738809253926250340025236833168400747449324234786161255529689503085500518814770994464352982846533312466476537712870685142, 7516259381094413441895140796010197550033714436372552648011319278362545691334275551836338932403338817946868488961774863438812513275279630245112238165918764700753355209062386395093210663934225023830227592, 7669379852870170577885820889027770819192441916637249903121092049604551600398934528892295382147187992792671707787958298372005218318215419408144715090385699183218649815337022229341765796186816327016754298, 7878838071431215419494639278079444618894312688800542761122856977817853744333488100250319003302293340688490169803951241236915486804945765539320330097402394983524925253315668552945272337781843079784128975, 8096139161977989624258476263510999403703873351377125621160459227486757518066441430784296462201901542681897171472255830572024041624799600053237554900437771315095513821790304753246918802058940421650709059, 8254661490295167724547022894408829882102222133152238824236926167217914396061118040901266668306593673024439056966496791715635226607720143567491453578669857954690072855588434327756999050314476708272296018, 8453749536842080256054871876784072300988198222905403668939907609879985232935301746195362713405249392482440614053101450721761062144191664830111719715125666653212424348279961712320916126331055127019090518, 8595325427662990322780680660603621972149655107347886304536020388186495684995785320820582312328363114283416270511653932382907217469732032706959793662808485897095446634985415158626799793006257826049958033, 8816736218746584642553260498869359043493250792012391115438612573554892526319360998221677912793993432172253016343774929712222385314383331367088289005237783443767396961193910129536022119934398778210401390, 8977471805282119287756357312475878030411587192514781814196561067070334730987838006606288178845594080495791301761169715932401570210887492725437256964424584191046436299244538403656039078334950071082370201, 9274114687445073566356108011245776451439274900210087280186908741164528610411706111665996362179582321193046423522644926321257305320703738431659283025829647593454154921347777593792610434557544943347738943, 9511821275398231277285182130502854059201745947583018611602656199289356005185936026903410296308208388934995114999978084185308661618948862722264956202896227439346455483423522563669780228516694592008178168, 9679229048183716318837843201918871235327061024083979095077837614435677055000446414655128011715897832139688722446103447397745185038915745418365252311636218711849382263288815011994554185704891760811356383, 506479013451827836150156689735792818268593393493306959538305776005826931492826671759983681923562206348630471999145343799611149263065093986997974768991866735496404109740533561697]
private def fiberData56 : List ℕ := [109051675031270799854371166352341326136226120163226493705315697491766810248125622364997640762228435871686792380937118446637447557039843560485932604924650997572151190511227877811904706867438690811091190, 274536652707036042941437848815693543161682491153537666386009340472023818048165680207682583603314922305745855860753469624591693253038917826201303888371457230319515857323162803216977887531573315257248620, 490825976469362711767447559664063082662691831588157694565066086133980003267299764010844024107173766463796013872585982729644158852795789946339036432652825797195065727340406515809760245534161008047299146, 659372461311433696843417232762547429948784996944104098201265955973953350304956417009576792898748402142783269665707067238876277389705880203938034446686698982535274159345187854870722781671566709036319502, 894036375898820364528162097856795363662100533356687520464270215271380762743484196434498633388142863836812658351950987248267107154657181269227692664614852945867768153583729615602947089909874769110345792, 1031426428301071559734911436897809279816943081811254095018004492669765946668696133262975866625504771765033302085037082956937545492147440965531272641585791302538259722157086393213501939093608313879494842, 1237952567058565852621887744932626734992569201246845184080311413724620551233493278954181688880688037250307314583904218580429156026146065659372194338510300126719708663235770685582818563447268673827934340, 1410760079512058094211112019095477256446517339946918526841017654897088338454895133952889731818739964193877146715124094274305097834887332161968204606861590968907220522583540645832643736235244326653979265, 1651131570865465375708806000930821747445521022760830911740192720713272298225994792344448777970812847112458353749254479625693444976347354679099505352433024588767548970894081855025127698809017601058361460, 1818434151949552254918267266869433468312870249699983932212626523307265838186460060375501121762857033530172267250975409667703676099244844716553811087970621090386298042632018260799844527377574235444159098, 2018619082186314753572111109863916386967413049562758492875217460754953920978654003609619435761969829801793107233890185858354736593641219659338319411816693283634122920415177876852123930336798431615302846, 2206057867216101463124013593381378870841051589570654661508260236470764932181381462766538529413950701659564317603600854475547241947220900467926551471973326589154705807135453093272631980642552894775106449, 2417020961303943391482127074235551054431384696474475170749974801316690269973318702957688972122718835662101930752204951308499155308407712894486010489710544248559205162212658300074899529835711842826920016, 2642786802646701240829400281511168283279400481575113909546918574680783423930548718645973775426755549349103893748790965511759668015848186458488484139236608781324521150328302594791688659090589048737943726, 2834169872451486338315255964042429374727208341121080318418546660672593047967800021286629917883181594737561855503662111400017339666652258758520734408671969931818700197271465935583785090114467210853978342, 2945864989112407304270611576440555045442445309897599305704234527371213704017481520276680923330106966687545595819402518442303588477603348795166658972107823786293883721158721782071073732723042121837231018, 3159806736330432334218925436324953951689975595533782399708928100573122796921161243126898979401104874269166861507444648792650655493618931934096391805777901604953263080698320784859335330145530537055063100, 3363421015969414954455026762806560152978930506774785107241728828806330143226069831259142993385984651637965971233027220269767782354849211161601022385014418372684197116755607331326247333578529976196922221, 3585853428736647563780714714389504825934996543266468928517098136675484979747138135913392909781608022537810299450857788573573756014086678775105319540485311308194832417334220858333439266538200612995052176, 3866451922637125806033962362616917752176680675063616024648253949443516283000616673829911407572285587799319565074721967404233959893638904491310512370705368754879627874187641750347326217457988672984812552, 4053804641843965988012765501637482152609903797361449297643249452831014113132345283684601666221950866864661485451028692265632422377220316545386741640064151728136987612964904230553642920054478224939862531, 4179215185013762182039833481401888052983537385249832173852995370303536776439139174472808205696932540856775636653060411586778184127513625180745852315358794484939349444610425321213552827235964678025804212, 4295950302123459170769215238962576557148023329496083524847832446699536436156074912218149242058604157312265674016034779199004695834538857841866399426004674169002097178234416152122709402856828691752307860, 4522357367133992475403371092657353451938865135240957566566055808647503840753778531697887103620500519455337651071307552890943085673867150953054854598369484401999854675978552653441460701853032559153387570, 4726217142526828332420775996974052196716486832709219764634707932642634678027034497000358232515063673347608340109443021198689991179514041075379667153830277488518498977788955323764759907945425260067840444, 4892025141109148735967223711990357720349355796931128069006446466470988107563344154296901137667184747981723596019796197119596406375434301386352019469723202179381429302823642117139759154678324651957885453, 5028723819449213497750614280498268268950021970038977149834449974348121751437386487350882640481850625896629816252766145474679844510720021023208874102037003607956176461866822238459159522157975536926626086, 5304061928797698223679143561997416029339954514304132666362134803849339956028680373743515549328382647336668903822606048241679736005180335992579078310708600721533388201020601655189263897167102892213786692, 5498089900137952035860214043879615399475134719135514581471726291084212807524346084923407579734338460461909630233358060414172383611629582073598818740777607402251852826664134494020357506583463496487596790, 5764055004466245329824854639601587409606048384449872129801416950698483562192735552563735955418036732509772923586650456634453293701238017901453318135711576650846664746346027968667520502833748935668792488, 6020485702867469357698508952476279711708687435420382667027031093114813826435512901020866302039652581847636999459975199853978734586006600157050295918128269262926786313251536408490229305190837681498174620, 6238488971266237355980630698174284500579562473806795585246530713097059594971000641155179683836739012557862393521143107600213347258349352026207355110871002864429036142107522479791756186472993724046617035, 6401911360859091471105601000456692411004899379116009679320695415368522683020457368994316190279405308360858157969509806025833501606204389598960376542174011888899660925876873635172441905520833104398893598, 6552722434520432619802717285720042352566050244159075473391987832450202513400581603323431122708040033481647800003593596395483619845447099744059262374201756784366719510258791845545275745191724815799206633, 6703607383257346197395326000669703273205778635703611158718370492905858253959441438260214138205081169134269352463944640159989603616240982430064612300445268839773107102081410501881201873092351785023767015, 6950433231593555646516780521693843692534780059294343035892420339763697909514426898165474535088536445636095991556326012483249894803756371803847415798408781128461069349789046653389733294370947195521982588, 7114972068692839811372887266487482055839878929332206776788084532917606221667733936902824997474308661151110483140295906386440977089429129411954203421447823495434505343731692443173205226925601241516931449, 7322373320034250287410511482522672224803919449394933350348226199462052353962527557640632465754418091656301571541947943709735009261683396369027755965300734578600873103683560824507906855246636134633003900, 7506050026066525576366371750042690732903125783924340487086540914401233516539093602571043394813304024576149817778218638670723365539212375726701808310833382046364143740848392847472767968657322582394704899, 7705053904591180659065859339551089610566476635200610451579949158721666706328440073046310580826334374880025645064061387416661315950879263494679547235379703111215351100823773455067290856572633327153161145, 7925167283575562798436664123505840362175365856625784366605598379281261562520548075039302245419791419820956878019011916447780434787121601256751428166548415475052242040353266035853202750620774752093638978, 8056669597493610063773063598409707445845444059219521891938859193351333062763447620666542029636023575675042055854421732313860474585166414686248411697437672161311316649763209175558141179502312743046301968, 8245535660069768917261981736112652091478370821659111925697021728912368839336036351761194461877127033269076135000135731428208829451894524517029000572246361185250683923303190719429919807997091533737687581, 8471837387318551727059032630735310502239253606522173049481381424402427174954026024425995455520801085593479221992131815104226087790577086398425160468870190358220925654555709907503001000206200019334504625, 8675381077004855035003332935085151094658834232643118748479478558855831987522272256703093296464450138987400681153223841189563382328904566963221801354983685582193152858813113207203670269025573642303161085, 8884673076721575370012236770404384615955689366979796807364378105684687393070968095840177226327428617904159578379200206174659271627645865005351004220585718526889144355057502574791343159338855477265504331, 9058100643106511625696112165092124795073028503911741141751558857064616777016753134024079275774938264168551876733957390862944797087911391612206068085062168231356798887646594730859196436892180417077207265, 9179172414812900308821535286678438378769999692680399166000528232930597241014880006437322038199081081304525793579494768248630406623144982743538983220154676508901469743374867908130239167838600416194919583, 9347195642535978399876960581340700898417371007764584629557083468441198763252564660608532513760803301374011870372115935022716048518875785964540613938354861358751520087156654307522928866710969533883099390, 9579669877612131695132264708177282761802321921131246673799063410921609569831941137049053385229193059053692742248962791462807873032078191830838056550743660091292371311291769226759716223247590812706563103, 506318755912482857653235299227345831614757530134754222122882941129034283306416961677504482569510204868135215077714772469916459671644187370994334674704669525601628273100260213149]
private def fiberData60 : List ℕ := [200668256931265796800570338242602878516453365710143984106057549449138235545321675390753904563512406489280431933323266394845850760747892717375202166732333364864955824574238590094860537930905767643185158, 323724142770174233296396140095271701616438406598075380507869167876267091781195307405328744321465158630619932723539220620292802031766419475522779476198911003885321303619610474540242847538634224732822014, 544534443634797087227943768154289672302842676477052976777914903264056878214924845409348919355323127483335731217173688176033775251068881833702755701017062884654254704323196264982228604311896532659229688, 620935687487280311321349984617605563597105791349882975368525600175919960999290685596148161108681960237060546121896798773599317418854174476772398528760981334359815249989536121320900273848158652514554514, 817063257552511733377151408220974104466884428860117073202216514168637920046710453890315273155570358214899311229486224220228045457531739459625515307114525267043954401741620458151193416489442896779604183, 942487378541820653236899168730900498448220798655262026366304203126380968184385360225937808833137216274238013608112169381934007143577681731175098797799697829328268655896820065051582983869301177319138033, 1139366911831469764396036894024368962348810080046399143319736215630448262083793447376894024740482361647373954387303715717733196299008811384751762603647901946287264306945102164049942489447832180958652901, 1293373080911883117080807146421364118855230221544416648269355799595243594782737857609009419036493554520576495717538005888097755913350733766745150678994025733823788134841358919602660585669302150079850658, 1460682742908021753168948870887651755708674013263152696198510597447028889744296503595370249704834343046342218501399052878304369810101914374893402817822723968404272972055383810689419583800499482938726826, 1766409626897990448752658182862868307945269187074765137099683589769590923464727203704133249274284747982557104867899683611756758606406095804059337515869072194137000787492649975720220780175768255015768718, 1950481184786813444608268818301475485146990515892794807866759557462710691267397289245127234184132878689016783887906756844016633888178848845030407943896801370201942333513825930113619803003411611790865039, 2211329420687930337800155914066079693539240402376572476398668605756045697938225668172055129306395524475991670063582291753060351409499797362689646062132566411339807190254509524510268640688317764038276133, 2371743519341953518683518076077760115261505474331735374299684781095160398011040767265629698580493263074913344528123623371246378319899615786744226894111077476042853636473106097733628253661796121210659850, 2517978574604290185849906448103061699958391732697319944961603295440857957322437296398886390451979906389835104944792442808546699591696544898709114120552768413240408429810213281533721026516723891304622161, 2764202472856968760075582423947144192051456639603174533545432124695305340616169411673107887261959826835687653993502793088373123171796378532513527933000739500509800412341707021958047439948016426121347076, 2980360252249682579816539191952805468020335823715723805630615481960859638895015697874356391265409663558918701424271760458212311056337328664369195076678292144947214904735837928698475919886287575816780564, 3096212080832252510479704126675288346011712711080295106000473477216161156664585587498731226938553336952387441978063990833028027110906311885783998519984854721815674090673712735089592836862983111982406849, 3283538009392307604942285691364623542678443643203034932506764167276031550219139346894927689252526425035444204637818530344809623094078549711216553269958711798017393279935545695818256255959800943357688367, 3411261600472508711518447915175949717262506735546234520487922617983744487608123711383492013779061248984791766742316667729461549755794485694421235629744749659346819489813798391281277726484603434611708477, 3667066697005796890874145026635082511007834436832661320815113754815950809756427430388585062577623868118227588259046665350627388538455351974208348356671009721148565940269756381580869983950391112742130837, 3821047827412476286095462781722452936641011557169142170916155093093173753197981952445961723796155352526733454756567755427616131497199299379400051539947178356919419984755241839401326732446342085127308101, 4035593276712330747936444287100497340423219609756152717489035897497518193871530645092334854111936682389510423822670546888711051308100731766886794312326212340840011977993348201185226249094336858441054505, 4218726942917446656704732455987402310107803253094146828946568058228049989831118703353395098719272479023169369387097258580496601479573414883699079714173614072492359203807058649866679461483323479712102807, 4431610422949308009588632449312990269502104621653464223863812394673024380192807142192889039945620791616455554262443717086406296884120626807793096874240197199406683174730639837447764282108648903238931624, 4656277628628002479565101813283769370227945830605913655151164036085909819334047707090408811634474105230620977101399133217415319941361753736215443267436971578017256514971375791874465561740880995520899959, 4869883069251513168148225559548523088162812956637486490804856631465263869901099797056424975674823583000899277776306801263511473347923760005726853905627594562610636517730830605637356715388334126563975762, 5032729861223589445683494979292546859470357841557460651679015162266294540022764850963367719667421174993973436968679470130815583081337433984464817683646547674436575954439416392230230765658925017008304182, 5303013954441579283160308730927324665108907623308492236261483389647463089445879562557614626075518494974450126520604252661208966554515813360230495801110965932115358383671074299376165263346001537514031784, 5580349244765075838718386072980421897137495697583155321556348225289198296894825046624866507521721248636505557552190764601759504053934682430140630784872182379832707823940841003259732783768720338652119479, 5817432858894631033992512311517166699010117666079481498111368469679764919153731316196850401422479235322323264853721793247050755394584989850320050638244141418317505214469888272739324834268819766641826588, 6009294510460122549705288540534442808781800771503520301559875307713752493994867263071186724024478901747092297312350059931799681683179197190896189665877669858682048699346454247516753463436702631487078530, 6249190267037642788631915614734967417642714122174962403887018328093737321549263355664032647473229746727929533294512607505245130480770669282901756989607506427463149793779375870028966815371305664603790470, 6444036995721692413985321439241944142955091575315273485286205579609881546927475462785750678705338184924010734283671500771642528216047865361275941358128366976093448652566892519564117529362562275168000318, 6582738767984685942813908383878697831803584614451775260660252046242064621854314684285271230578883635319499955615155548977364373638276905634090827634179816656640440165473768608958608331821573351766479395, 6693997496253373068229266500266453597257400836816442219352558047052658967455767707153343679660128419154513835051687184649263838108713149293233131351587155570441793278855069665263784808758756299532929407, 6889561513612876686598490767437417229422124511469362936457879054126487193900702578575153653178270789684396115176098738473899030856803796271645134914817033209864083481108606791559285011440775254479786961, 7086874369293317891237659799442433628638893695655031885901693181300741574797446799070431301152258492608290810530084641714334303172501990870570286622001082830236213127685256619502652225074497494783710262, 7311437332293238024293150332390680544652518336102395264436241122069118662150937199756039945922450501190936890918482650004012061038266741955687410200213612087591636337539139247702520582609665519967224859, 7540896268622881357067677165583617801955536950299072251155414777479561642080529118738907204705843812373859760434992983945032434958648224550711434626045400014459448187828896553156084290043243246963533876, 7758274884122649870921785944986758709910455308931876303564975751124799212014643642333710063687759686950667685556554374427941860700467014057033544315340685070346903008174030598228804223527035118050767691, 7898083687028318752924733111018639086551685289976148780286227350518600763861826909521856083310955865286189033495177020363738492885846316351659464209699374188597962355034261024201721226597079972886982921, 8093781438658367455404311993053462880459964377287195048871970922207027638430499477358088562140826929227831282995986521522613708741229572233583978212877065425176466794284060950716080440182652824550828903, 8366897091878647080701607002827119091474352942410896645491321331034200343554624881761251039438464946271860792981619992663778409116115615630617126268680229554482715732916069660771360879119545172714581171, 8529262382268660612372099794654577046286021107365529044390500881161864355923922801528731558342681207040700530384248935119112821583619225002402626218900445582174294508108507957033245142587892160842254886, 8788951393145859153045026913444307809768600861907648587667876630397804748551213378804261211812103201736248845016096107804843555871992240382783272890302329381024853412085720830898985851138512360522045724, 8931611977010769710375453380794528511856914363204988719697002471754217559271365035270991995255703154966595685830169159689590405744382653789164133347793298505684660171131795925286778213127499446886408530, 9102153160937656387965362590859801060258989481113395903943731798933937255611723765151362728987611998157456348101640336109105560690226232412757053515928465146169492479945405983832401738189230122231067453, 9304906270758462674020588224816086642605249593770749557295907116331868457729865627239031463594983606114701119509867099390760685356101262873391417144722495126644788079320768740975792298843557619721220514, 9586135987454121510817649005223524833055496594527272180786436292147593397336977161259495092124574839171075394846070829415857652341051892959970398184621205184421576058332501126552979129696078358132845025, 9691980011284583085404595288803363076760728277741844997894489284463655124330695569387545204388136826873791479868785313236686181141650430160817336926581767978102202392664699624619226975571236041319081002, 505908729989520693934298395550844994886365351089884130071296042607522552509941662955391513430690499117861811179301141157148937585966075614835426620334053764093958309044359616840]
private def fiberData61 : List ℕ := [164937484836974570472127981857434996041467256449748969576654295710739277940058492436714432064226582804121045332840815470342521988297660039171483342002863003270300130901420979745809538726242418763504793, 292513179883499341073673956502231697307610935316521883267594831195348092828837569227301857893344587477802381341775685197781852559915147756077253647570799801094978544627374469839795621871590801362133687, 530765654800393133205200506177745269663218935930150521371493892623903696496716118389584707628102919166807486601322570920313876942088440229165511809225431826535717047597108293214532604403054264652377213, 734388402310211736368013632271734165393565480198614708832432455996831003469823773311759649810643684807932191474646550012771292892295806008287849838345500226487597748925561067220886928634721880933112076, 1005851503066920229258688220204346874079965101141750494659638232062245420604009470977231721813289700644808191044051322031457140254697545639373693185399995719151128987819791111211691202298504877293994630, 1165081922215259894479435256075124034313710984392431991715358060644670763852580292267404361962860931723417341631381859684525991854414265990031006656061402547293560142640787059797157837978604388526483989, 1340179195886912600493586572597361178996896277895183080497164813898602947146257494329355087236771983940585673211147491227056614955082730829360593784589990620431929340577055747203055527561899354000428127, 1571758535645083408855994268175192449528265381508880536859729953537724976444011286917863441384686194732274036409600538107000159352983828827571420536691257713448771428772371932539510294817092967671096209, 1804560609485746981028752024445382180320654764670873627924567924554467669693769333203956833876188612958808355004244825878164638877866821332424456980276190011667333813591797937391372158027013689153463040, 1994277037918433156962481949922300605481823057160415420507873549010993835901495777124568733633426061063296787913999123055253255806068056125097891376194787074072517832133822661675454957612197670691785482, 2203270690507683984975348231980570324753403209423524996862229967854384512781867140081395894959972383452926189977383471266494634155719804866479122059109712162090348675875002876099509959583740235379456573, 2375768322057863933550340259999393886858382261414999461390963018994281186431088871626213168398717475613428375901795925347781313131493634146536249520643731503187642037785786140828919618234066373897462106, 2576842891739376584080722734206714686255222560949626444465525210910286443358937611177302666649155678173838693680988092074019249180456865974597450487338761659948740120075779260671831268379962519267089016, 2766856718261766402111925882479463176510393870427367097306283567286343361356443665376904322695471004854050884550624531591071574781420908170021522499717146253406023963177754327100771499689920284925409845, 2901731077372326569246576867734261869834383771883565029044073522100171662432405913496798982954926036462888927961895739529418951089718545764759889312830855243162607845677617993893762461646078031654181224, 3096548460451356228348226880706054237366600868539414940661545846932404681478465281544561441693643682055995999519457861725708197508022265075334348408563134636112432482772701062928839106052713361524558865, 3305399764796975996388896936186203029869602254485830501591401367031701851922917223174891178488623627734625401804608756030076856530131721798879497745065830505922124690298618099991601714400702404099757049, 3507945557427458466554865672862437110168498451228006056152854050652840973701406682433337886550656239721164354984781861330916259726339294661555310110641993915025018128932897810925875989548708900233231268, 3703804563970443515078702018878709071529311565620543705243563429697602592640748907416579423227061346801988836145381914182554514634333636629837465544701349142334169417731327711670308468610810226530965916, 3901772951065537785421834593706605176468864426414502498590431697611509253188161088383151932075744323442330225595942055563994501817922392840021160384013824837981561930172822591205738838715587737770629802, 4013861094603756889727739527672896768257995629139893798567006112265132281963423703810295140062256216385346102592338272343452971869736043464986107271687693948598194458935738853506114996846957131396623348, 4247102549715227957206230912163866852794422025298154851749554400671900850664305120284217142700123980863886687501531662158272005621953373304431697007271356348172255074088355337000080096564063490059933844, 4462115630979326667997689641584821686074765644192059275796483976572440539465598393232632082742648019366374102645421418693299266063351691128710703797712172450060260285607936222692455230277816848060259366, 4685448560028303785677321093258053297686289409176434215575217236451458092589499723198508172096465082652034168663302616521621737821390116136091578552108981548765824394265365763070012070844606040058075317, 4834503057595961848447367986590343215999674315362911536467308226332467996016069789155062394368282366992648676563084593093478754950457488016665710064863017713067111539185596725048659886656596121146962529, 5009396152930287198802125978231455507306949224442347805012495065658798188483621785923786542265621068664648272563989909455075702436630285554933691195958677208985341235407731412527658866749505784553742433, 5100924405981594214674572718800149058478419294252915271688303255199018624894721092224696482160134586055364070908970498849017369207984379959978540847139460022328911618786826171667370465989391589588802582, 5287371133909663940708469499720340417611886868329674883412530774075984145814442475434138983972147520542040545287267015166700261720326982628637707628008399703661505194872670146472055108708602891347860225, 5567911520506122530478822877008972440359273326613592175377808055615675050414609601667768168253087916293004683685903883626110816875667937345527266227438010753532231702597414597809639268372380583843955458, 5705068195015890452158481281585885755924781327838826298213347096034165470805297268220439851698325565639001790902279039991152032214268611999756535847158813525791371593935614898882890735200932779774516297, 5898170465294474812474397714566053824439354685704514769312233879859634134485195428566245243519473366307284085656083303821692340949304865586762703496402894011197497151978357536506597477606245835007948804, 6120493160613432582109713337325062932114404272095455603678015507964247073565643607926512273915963056981626119676777693180954496607300780158725028759053266964213117545866553357366065546391263117376852918, 6240856111416107351926655054347888001594500674025806371779921777881998939201222532824395213767734536106396695019477520419630999357441919879943003538014627338553272030959751362694057095857191561493246565, 6505051280828829563737153584748607370376951059561572545786182808128731020391536904851385546915345612805124943961439485708376136086459872173024288738787318658509466562214575652464952615879278015838554566, 6692203763633108744200671044671481497352404204599917940296583915165168325224944621946899861832327371250033264430173623440070099186910591621667206383828461538858376267581135249739062804544589559485356623, 6888219791116058362006336457140471328433347867885719562663411171099924284102413709220932455306881797278790310563295051160973211012747721752264155708181624973025268734833400650445168836011840745088959249, 7106176851108952142209849728707680388405705609308512654644345695047511688423353776010444767958108118302512115498075862399340488420153255859064084829287812925544659613926303438135110530309243010679955764, 7345555117316938015006965725634731937382723479479384879608764132657811704712034209580152175812911694457448165251762912549026919406253968870618987616613134732524358838803015921415597860333123750784580771, 7515549465420103896593273258603947781267569933147678536719506784942000766150113654342202497221322356118053191654787297921393442233200653186695575232914207553332454910094622175001985777802422264591786785, 7715276180594133905203521330845363633485770597495042664145093195419884225541654968498451411671033310894110775761538860175052347513423011861930394802777341689064313622866235667594851339240883901765495008, 7962865672093092383250248962890066795716739024845253588825594251119558499219070795680778529163871008907711005939706827484330658503386751490246440490642217776651446490028455654137231225278310591306218683, 8129112394934194260247350149480195546174088773596249004240586447661387195282370338134130596005818312514058792970974706308326249141348275798583248407935561511432066744664899722800979841162407725733282528, 8431515194124398519423992595771012113541581397862359967074866703008721428998835598162497182274839893219355426601404880733471369049650906641222812101051555216924024922852580345433091548330746315811275941, 8635415703040729863450666361505781095979058827615349336769290255817196607722594095356994358581594416506122179358696008659933788848718519021679969879540314828985762897318811795615341406553134547960259334, 8868815785029065290085573605794145126358269816067004925670909360924526000624469063171995095967770753417838551297417573451999747477832975787822885731157037725601631922228525363843542587604887418201597017, 9006179046709879876757630439045606569854980390687712234248963182386713876448035180741004289269603676743764040864798246427904004462432411127007859538800227161787361511503173821591902021921710550248461353, 9108569339440961046287375415055561090375955195612671141554591052177292765687625827387933386964796297957210526129398775675952577537020582999539922762302678059783887252458464411275464961165583606464835998, 9372815535162024981473802824117900141603772281786356148481240813023734111306390436902490418677126855150837713703671674815029711890155423555694327141626708647180781102675281291448398611373225785521336473, 9532421534417413378377808523887113220306284814435130876141670994556501400899059634303079906317364611901536196581277223663977359449372316085295032099467924759914174380170627537311738645808613235664314924, 9661163243244455578084555456987430631624946923866385942984813938461646109157734687167693798851260280872199868769413831704230205203750985733761923784225829779109650448622307352541756704362910482980026816, 505855449185243465013836643320153095825957479333740117245173297203132169142524866768563680873323266134130317833332224832716021856300567144954252072547235033715285250336682039553]
private def fiberData62 : List ℕ := [212164950342230417955810034511816159153673627968000664607339595119680575809256539351873936912407042162558916086916330404682225136030040863532813964441134587748122234717715841291475589899046387190008897, 318778749067792972375309600398229851558605823936093267982343679116350831501688879945891358737178809840953825958403846739886304150995683010042711929404150755287164067516994411130832247120478211316406619, 564412084882019462084948099807967096180792802704925916011251091538778093925846185878422447403428021571042203192328226872765003777710387943044700572204704254545584803159898715211811707161225852573028926, 714519082821059873522629886341989439997364276589477231412525551889569609939334751474989660872602072211526461426964169835764885801150010858912851918495698770801907235070210528138294076196079427921556629, 863437729114351707691201125176919706238878627269465873717119469226407775012290104229884209186077650200983488036430422520318595288757323804521592805486695105978885871007371465703867252725177224126839477, 1134932365523299873007981421083654380226676308400805688346739704992887340584991686886768796111457443673909844419081969864797446806181770490566584692440078886158588617487832675727958030591944920235772997, 1349640383783479755851634212267891238305666708438826560231830016405469293648122030070603362929055695291213862958790555257008528497668445777980332792578152226020285918332675517546914408552592578186206189, 1484304505515145824308348658090560542762872153336541343903615775505538745434473645483149923942356670997171409104681583625298776711857380932463358029592475138739511543455596872951810022909481675690558117, 1689096770848140617475927516858876886013363708788482644751783402070682176278030680495819911835671314237902292728549572578766795166614840007502848344287499609478514574071385840485810574479971350681643547, 1867659382458415642632081182046512492566477272426145338325634197044284027061398589994717019396293630572825199383396937703692775855870964465189853230437894826704906716594274353499429480633574043483736138, 2063330051367257057905188676539049123209410083850161868849297648189813567973184886894052827448937029156266092706267709684636750973008068983323969414470900536081047963947995073958670545888491744367459446, 2250093230297381838000464260536185667006072727622962840997292719783937058194576365691584857864392408629455371793356855379408092220974080861710889712930906005555368512371540761467417027299255412455355310, 2433916153393275656101126395570473356277841162293428716119737109520007112461474052823936230646104402922775419771188587451659032968094367596269812284326427835071541958172512636724751916895627538790364353, 2558355736239016374144603010315179698743927857593105539794530386016465329082715972942286154896047227447975605016820357661801221033127024747354469169940574773728047044555352198453141258703118523631976847, 2772152507409636394782124891155131713684224208802479166426714132570545783151308928678509018050566265288253984086280536630204583465332826075678802520872048541987780396379426650994810406072372018414025002, 3003081279625281371305790715594933412152471041209731166293973089497444839731211931395619233960875474251373449211697340326990699143592930086351804875501670960623899621037338065613962493414493040694139411, 3152877885496977141595877858376277942958113390928981380234991931231941672506444437292053222847898452343384018665392052885095950043170356629751754130770410963398814386513698236275565475129027596134099223, 3327204873188928248780599127357872930905053881127007812764135182800686700082655391993898925005007306162175962696917900284504811120825814071275389559797471363722229593396913168701569467266125121293964144, 3524667376845034541119592437425745740383476688024324075971114730424141562607361439538474028391585120391097138135016927215683067525008323086279578776830101051451850578251427119902176101783527273021359226, 3735962616524623687247426054778231859304047016055364165468622464421203537381194919434177152311989529875532038802737127884532179363084867936497946239118401089468398432433323227049596889087998337291960445, 3961084168267236408286951148257206702150340989026285915549676661943736675813027930171440437368264751773752794286202286316798228141703675150465807723675840057526933018485952610828166445227589720592970049, 4172980044176179889862062732422531086849451841894338623949750598766975753398274818288964332647926727905237638863637351078118055221143730510768998362156232163168224483457768368469157358544772737537968612, 4301048409791414178270217231153084141754047330087128731681832020464051822110823933578649361618594064964375094447311871922845305318529643594033474368790956376151025851931934652599744334351680768335025238, 4419594560297385087851553387128351383906765675137104648902495698783407309402251071420547097886478418334961282052109490571357876509453653629396613233562714160197744247780420854743161211922940430058246651, 4549961081985278547239428078789547813825697864366302653760675379440797120656742902659333556090462083993487244866968655991936683397923160129722730332227195817534256151784791528576577244469769343030063355, 4760645319614511209051124295219138879542088415827223282343461596206591999722326731612582581785188875961576043894018887649289997775553570261329726458375165793520643441018796111506784840722808969971044669, 4917925058118323615094966269798767262810996839451354378074122745226541220897958658706851225731689358219800649306843294612362684633580393102630864710652626353622751475138165684981209080082882520072578199, 5160840274327189745789537973210788571109331785894010982940446281359416866487266863300566366190370217590633639484973048488040963722977958250662533197396639032845284985329508107658127980033212102669337711, 5365961035379250652309466011967969573072835678130906691388755281230351254781728769073227829390800382457138070221696624081004591638379203604328022002176297599251362643720570339465559401337932851577308231, 5518347355589944259621783018809274339667476966355205136755989381772816061947678895373193310523778578396589635456369696003720065256834759446943349748583786692765537570838862598598736004762499736590724290, 5700867829667898248512596416143240865795925399021991030434355351201989700746440469774697962117270426325954496734699537371797897779227158208449734792657231195760439929779162980847209901395638994021319498, 5842447224470915509512569946083524896961600906386601466253944204939781615450320874540000617645428099919437744814060985592120671229477208522014940150265945124106591059341991480799699902814231354273155812, 6022393022036250842824598207393658834777554757159736404890894156551146510847815200212801099553627466070101128264413650989569126644940155927490266363231357788573664731145196653711516913672565725954654246, 6212595551191417214417813751036066823428844821557964531536656095913282031642318370554865841816474013568929428717859788695108547090017497897160243919394920556247004481735522698596424036119151172205144711, 6425954766006421855302413243096984340045740014712919076872622146718329888775574256206144974521348628721336443720558005235445999523592868495783289262925241809043008148716750785852315412696704875966701845, 6738412308234195969586482676777953944943475791850437330967583173116329725065033154918392979244602740302663421612518336985794894412823643848242356238362520439870087574830731544639194405107710693084199461, 6971025898674621843821247291860608933015059408584039059753137847527783353099265970315793885802166896052346777116158990801686818342692148255147716065736483625962447397649386408509111926408409370665136867, 7189014859225748776570017475680923724066182097446241810135584336509834408032466206096986481106689026201354539597967824083279317105243293259684645385222691501986726149428614334657006419510883542432563328, 7313691761986662805712477031708974092964368922158088060641095321552493457033607963042751829362536192067916211030952535088581403714865546201978474221181121766985304275140055841220623205470310536788763703, 7508504546121444655458452289380191023397715375795349662824872912294545457907552325064096241728948408631644843847080576686206402296646511202800088208962124558115056100022642884176825758915445611996830305, 7706593016611510256709955475968033775334619827683260129739149253182869529536677724834727142905999136120430528420493838750470793188186152064168140298315852243516978381717105438790326636132400511565671169, 7895382722173695989326875737947593098842113982351528367216450177863494519071017182370181272608438066665434840581635466425109787415924609690869580947656610006542350267302618276069377408480772827760258110, 8096777465658668950514175444585450409365538935119629933495928463510495371241932095374023901040118070514913731984455850445032413358244841605089400133350095408422312196957465022137231212591362105035452571, 8340464135871666625881798880134581952517711589811267742142307950776318436373890996179718226936998650642989201523101137246564318825890102492567628313584361139674922083546781170289000183837810809028579860, 8494337446643986735644098712390769109908345089875869566044101186743963926895666082488163952275394658711477711845014508895259924194803577921036859683676417229877958346597592932507388528521208841091643854, 8713021723215153027703705081785522872908683272386871623673491004711429275213632983624137524885973093762389067580833289702810751171442167282103975005431553459286232244130667980849938879603463662385454000, 8874488030287767603575517629980789528296090741669133248274005445435874855921263687887222875073461677281989143766524747626671162895803823438315834185035381942536523005137952077036526471409809876284510934, 9115502205233526133174377089762490913208019034139684432601998193399973939667034173061915608982776930113200815288787509188489107438506136227728221632970612681051849464603086322197594866295626726761245091, 9334311967041255663250184279565806171430816234148363033499850388704083752803266120886103110564340173378395525624460658653740249205596089193658919239170114824589749554038594446998831525059855661743087785, 9568604097534426431937507822594894559970776633231810574984213240036045167037568955706705971949617901995002855893137645936443857486270583341793247953223716669526392478011248028079064705166839484602409221, 506297055628460910729378104116930505255535713837186986934475485766918211412611244454150762781648644114100047276035595368101152166323065762866831777932534375461633735865731807846]
private def fiberData67 : List ℕ := [210692486501514414861535991020846426318596421995150882567648325146842015185356707646798811109470079003066614900660971739385094901496947770855152955098901908835956631244691651085723698307355786306861706, 368415767250860889041112466279196651043245129724297555789879541065142459514114407531044379107005394066788694646250008571887221417783028238587515514331610814987445245647626039067428351878339080399698039, 484758003430876884829528870453457480861476294821236121079584681948318557300846014823779531033790953945095976531313261027424135697333119532900478209713683797564748598483976246018312711015358578715201982, 729158020344886581429398246468589292548227384329338206021172314388080646243240216596208880644573254975199085047634002574604797234345334745653246852681051440934607023395534500652823493078173472117932485, 897806995932649817550218482434115772487938999117026880471639886487389274130045221518076510321949087266295117424559910498538212282200197134790645738971080538417985404173092461226533108208413647293789023, 1099018146839877836225537205007056141889631111292890720917347561004208873328002136389564310392867414488549686172527979857163504335111148659976382500083664090991379765327645307511983403936604675177722519, 1317711767248393415841949760898300724905288907628139668234540764220324161941480965393800900332186280178462308656279361375495881976417085880092236902222922175004095018769870134226778826317249567299158757, 1496450233547334623796672669339070531926462582101984735686372427289970574820612622891090955597089932912167695842580256534215976315493138593044911651405177881452970837397818319161816863974291857871171601, 1709607386979451259066968022457400937461888742547029941432621094749552177525864415438468502288489783407531672567983300606720940470506788564595262550702139781898822053245393036154976690450280160796797460, 1872839979029926709408743730122175392583901135569566929540480602643415490161227961447767357817132468914038028558479904964926001069702033683501990515895204152042484593767485515428427474352047407721966053, 2057378438852978059409783747624731096990304108081843692377195350287895939784609264444627877346347323592100405917298691762908073145566783603473833563104610743409739756128397341385703090372809802218178767, 2261588390704468875014771363677150676130093514731022658665732444273172037030445741111347641329918773993524140755118269039453981957114004900304689762411878102664161386456205557643211076752015693810966534, 2385682980047327770457299072248513337777403746773089718475813870311420970476705611880884206535145121446590966772442577390472507241302831778511549501131626135975810174927901919601061241199356114953141080, 2643248594589093921952385855894401618599207512356291309547088812028988165404059379100320802687509125321490989308438068749683962620840148200524791117621298455071040929290973183970694033894211982827338392, 2803195426473069254229119858172760627047047282894001203901865743925286752733253565170331545743364190122225285607636926828127368899261330180634327385143243956950637568133326569443655960247493483710530244, 2970479027752721949994348616775657263721346144605584749694249445097079063705940989312950196188788992615351340606902725112910836706181170061056633668965615842459314466636679155384864240192529850178335547, 3122373918420714933539390447754196835103232569472059278881985471677508188292600103577848286958385943022765952259084490827542709655662549993949475529121144196381969981292797200245581724785922130834155919, 3275603523633910685874287591763596692929419751960768534089511357597093925911032614260625264221089514095715715866880178686769456966964742097785567084285955141510451393862113664268999475265787489168577380, 3457119457764471018815776041894490866090522782462997057812970496967817476734102952925355878945460914907550477056544017820258064399404207300849739659630501722781697190811441430355284956647264634863958229, 3719546298106956127475094706397717987189218734303353256941402639832662725421185131289014294257820296038331888515840684698905501732200083544755611710389586580186507187689737670655201583845395676819509785, 3856441489904375534607346271445941460820664242334044767045516261794954171297459452051940160269495987367288233966785972837624767693559812569385681018522734689529252262037495536898028811772598209070488475, 3975869760905186317211006377775811198729115996597603631017967578237883844767287715435107436701277035579101814533427647501693237986237082660138033803479673817084848338480593653682856276299081444634286810, 4148154965188625812794348628659703519039369514589052535004603324340541909710913593395456596421885062347999569153713411230040268805139025138963162845356086045409276475244063494196656156882481055134816819, 4352638736497875099933671940589025684066852434312732516419713318436838109857567669904375726690067259723198947754934132180638064013515243036725296879558208115534098209479594179224620690030217652653490229, 4446716919361050053083500791190188105825518141600378126906954591957801179336667613508038826751613835278679760422631949466161067751373429618773622675582824731517192701189030375316694994319127685152789405, 4609530423825145878659043083551580089214871096918808045316352059202249008012606239065115958354717637749652602088685405825621405583861077775059769862843004269344045171541219900278284399651507179979133084, 4829859952904156319121248035200591862450340112523502455752116289248794924806702255847347778227199233864775145870157048900563797924937114901183038230540441092368890195158615414780439361184999429909175490, 5033740241181359233061985465378957305103370075495336380094102820189911204789745431295349347585111541682640926568848109648667723921821216684428468332222633866911950170969438981027262265273372734357869390, 5276610271010156477953324320793679395903583925949232524647732193495950046016814985834611572323750657556702893351028730335962594518794230537096708743250930053558411750664898732796003088214317874622017756, 5387766362647042196296636792787638710244155381275603079835924086590479064573207924936324368343489805086797301419084500875522181438931754718165735470575568943088307160858450943892966910448756176500929630, 5491842860456832296781094803027199008915600671452333810336931911310917471976899599545200553248162378282463901253852038728779196322681387173861550640834310169104527447719023857889959124120209970625618342, 5709524057042982930755226452423835780510555108430632388345510190320618451842304266412469188155024508674437803097132420996533539423000413052170264997584502007912580778234303996650114006881681373137040005, 5974104150322485017967500841256632636800811377142750754691741416946530731143533046604181483269675386234814667838938337346306445996208374109030920146125412494824547051893293358560844980630718809247423014, 6155303925646048978312747369680468775294901545523248576406184953277637441873697565914291876639774649929159804468665993915495474701735087363491812786465574600925281652540208476388578744862390003375105015, 6441932579058237468981410068329369260017665918269414284120081108107840356688012086969891881393485704648613076317991123072860361328643885061521830755813075418109452557769426986234654978849191692643934222, 6674870285079479538174393033455266933498942363183976152593128107164542378808740444686433705158633560816165428792960308429432387121521373071180054942036488420926532536480604428909668901717735236054775906, 6835834723731133493919896219904256375583123671371052214833479913708365126562605067926053252832457637252947562780924963253726458813941190101291653836220882887567957285165633728716807341740987157314788287, 6997894148082132909364184050646035344179243359745378735558496758014053000688193968329781636383773590155637114587735297011718421059406076761754029103817854435852018173136434208510145245900093211568206257, 7233689766963504792101429367089047061260504363225329860707714966856838384880383613115179338956018907350040010450089839398040653625111864203320067485267789153498181075007216623196555775665898493157429766, 7511764391684194662396062499206817870417949400894810779883520764327767202350966163280437771725946371560021562210938049042726487391035507645961151109801952154736919706183371783573581004965078588807803841, 7760665676042105324554221618583697966339787362645269403016691870345672473303439402257860317128270453476804368853804596151341176616284452042865108344559481811011053994009450043157607800388291372165300836, 7958315714277819597207212684825318669503383195970333639242852019610453490629242552485788473660144445635635333527276164563314737500367640742071600038046506722447671332136755546738728886018644304473766970, 8132795488961134726302928255195288817971598790807495418339249040238573839870437751349701323690710697514140987828038167932447747745904321729981584305839869304527225478760310883672696662590275086974943590, 8365592598815219375352156383494522646939618625610850126804221522212283310962604407464365086971775945226448280395796869930444692064833758718883278626709859871700179597382547286483189438117135029002143927, 8564091105102062659297550139562712997068642692050384548939952083570772345173122438001616937531945287557423318578929005082049861625261483931562131566023072207568961054074367513486005396685810481164004119, 8775694692746215420011381304784749144558637471003774071746934811952723318345413057177045707728188365690379208272020484638733724868290545991741360886320845827444856958245458072259067795724944745353515589, 9007053137382717078266422442467884352575923101543264193251847923127839574955202851098472288983509768146733760766278582071851879741245998081741762656686237335994338348774167251364569753004637820918895775, 9274258787540628962511236453754022345107678650918912492753760276540210179210028247063577251636648939192589776947106530975775600004893879438237749123978907211233999563634540505547685941227780103560950664, 9479820316831597258240162052090079176543981997164326905501853172323648817444298632233686201778471468823801026541724790604446725263812372761985497023471699952702797178031116137448724828432856290795337973, 9686277690478028638255453129533188899585512550466946476679102325088788696986025857254971457075629545456918573453297507959119672319179242590632805523570748710781920959260599068747615206857214858346251386, 506281423875858857477611256776225665051168230349740591720787521902086224995494009181264896079557706722159169533589466838566944209733913408079316168804237554149247848773248055844]
private def fiberData69 : List ℕ := [150634780970790378058842571103945021247353750531413984211553356560140741912296185557929043297103775508519569857676061739515660916136194469288988039320241494473677938592288981387135501660896031246714918, 285150203686297022682387074822560017438660831511769475538903893414688377102753781654068898649371498131152237199460293520145964174523061256329476894671487943387970433052034015583606213979154367719117303, 490440249500879001689611594496201314358508453990647977894898240058478172217666011874034720327805803487492806973727090323543485825023387832561703779179008531662104865965778828414871587187003382027862303, 686854048815782456049845131046704423510378726000133685400414283619043453978704488030254562347907042924092889719875118445511477605365881674135259970230614278525172827434284507234163339930078320272159697, 845495730612632281774635732504453402119185625460411609264016478722902602892038673464385961499061012653626588154973845629494265207962988198602068908572726466659580205557298502508369513591024610066834052, 1081564803856799199021757498306666069492124688252416933465206729105455299096410453932651545512590109627140722729719170640233417187655465050302513249708599458348347225141504858011910575006449504074382340, 1256283431536956594550120577456595630652836264837793467921686344786746878723456544782618037541497490740039579823827444399238164195280582356142190593326522858963189335025365606023483242121851916219949543, 1413120357812350682863996122038367027749040041867502736435361688896391355947020428449554990135911120438019224905966103775508578031436561128135659752578424222977115517092091278233748078023650557055967349, 1594060694423892487938013958828445061407614852767239265636446067313983918367783640841131970223541878115439024229453927655645861727429912456629476270705090230962721375786858638124791689175115903130908945, 1803349482230668258109754043477854490296034869154659936687383321663706385856105392519966616657282441745144967136350562298925479687237294569937088785651816569955164373937130195040835142727234864452332128, 1966425345342590175994286341855903710547164811002365887434747167678450201856802612889480402475763501361543907980193874658431856777452358506260013560449308187515431684081365133424177417971583972443674732, 2176017517182340433684370719552784518611877972888600326797457244514463543298958641245620786107861394853251806469515519573221216189230519802861905546487513481482260625256751054474214781774563017894857075, 2305257371543106912700214598839286394479851409949386477695755416841916999699043996664532719613570387801181642198599652154125921418777641759379933766589612969504382282013469556663937176271441885030439277, 2464412090611443779488117395140784399956907390527579156539648694649371293020848413128657669596185440330097901824709261251539961515707301503760727882327375015070685754043399870251478776775954094707038527, 2647164409704568560711459909450441703135884422471950084214498900665781321458971353193533651451966842345515925967600918318216272024426136350307211352054221971859625862459769987219660944381245822425494020, 2929817607917158082405787220641475844541004418394378378910092774558140586290564602238847549089897756033912124277585146919877380945829508959344330898431418425335902976450633671545789886494653388725905962, 3138278805399992011520079460299771616010856246203032165323214697323486375781014698115466683061282931810680870194218941426926491753991680122762522413088748053123786688618108865630068860792646265202854736, 3403934174821374222699397405689262066543242594273264875831219649783461481336496524572318379821327387889064149257204915174130840738679567329712996850518130172477209545224557807348018942806705961566331999, 3571642192600489948326389165570588827208714544711646248138666205462050386551726977462226154252962070648915164153157233184971255712251116282100118296754101170921397369711290515260118812540319224872553053, 3760599284960707095627041500596766436960210896360739118211449653907953987191441727169107127351780921377694159819743571820018732489810242881820237232617333297490586119840313306452511702690561620297028489, 3941214264863516836506497434861115986283218732087777017463939755954145710001402804711652191998407935617458937525839445887414262081324101295630491275748707505768281486319726645961062425086621080718873230, 4096234901775569496569051753900354560030831880423616749556674959133302033165171927758902228760325028406338802429855877568563104667565875030868746624758430613501228392940436575727380582990735969116246230, 4352982488974473638164890805391906307770891230318617526270708822917018751870769047302962730984182234385065555934311166577070832184974642536604743176240309599693354463951510331501275838269220157247999160, 4541921842596255207103886561165325171759463222550913568909669389132104983857444324012723584397654234388882917133006020435751291564860328402428357457504043197901609306148998771076542523668845219390928013, 4761078933958763506840610232176289636029931676880555331035277418466692724541829244427293795059318368792456125595177502982949374430616651773286507138370504690064551187019447292969202753798035132305013619, 4944858276691040700557034159453605574099215354579727751184581323464250062675813707457604763311981848097523658413686177003288687551720151611158936441300563589845509993338031554837606295815807153606007677, 5107371901046790888950799202132066199661798374138075610204663967431399991094420546925546325866684249050198597252786967869899122400818420652686369515041445487367890385311023333418293929973713558695512868, 5281914746967328506368375123080004007728365901264147709332690731366557893638686377137909663373571388515684335638527669428262058430465537502350043791086403707411801488709653504922995202817154557617887248, 5442834437132640044590165520984851273119338526143344412867687819223825369893934487590853161105205338181803136364353298558904230278063270829157364436968090363475554436871061207828842412901987383226929305, 5615206437261183092252464299088456558734129869183626311577530777494072551836627237565357502582533956006830798475806625971186389776094073271426943816961980120042571522815845480346926322231534452724660572, 5900763318598977223947804369846748422539026204587288950855404710518951814267406768250884317752450710245491121203057090057650140371520346610081075518218857960373497303974497193356447797135669663385474006, 6111652318623565577500132738915546855943163760746935769415013108247703993107291195622876959173817379921222376559184726320695372218133713685714518025348101591034686661138765532915537802952600655114732307, 6343582929822881428870792112434684592525669605589031090381925448135920495105075284851998054986012305788271719900301218020343620062073928902093849200938073442103882795518942966118543230649969409729069245, 6614181721856411629903830809374838321839763627032562235614782225266215559993337751057947921585586510358843862312437385346463152944979562132716289946795209028945521745546615924194489377153969642934325679, 6831646403151152203449760342011866845106264598059161660853321512781249323367129589644341200379898865013888749981107890005801455921890260787038529306061921208024733724694583335932353005897153139714890245, 6964149169146906898978674374981112909462616985563835941076839246567233848639680672877310716223053951760075953549150254503937182761387136231467280749962682559353817445365748037499343302095349610146231196, 7113085773211042409879047336727704564728855620937821627092217646663789855747292276079490490118376357042001492100730229415205663114746565186711420039988218466234899377321834126549649842473498328872157409, 7326125909176952515550886576622298074678537074198381537188976779817643292780696668231013689470388649856537987517215168515464756808889420621879421236901615962878896856108505727191214439227136179128314413, 7518984727692421572984704952579931963063970535360730047118663144724831429800182323694970090380476832480935109650116376765940097230463750288944349084462459903069737148478333122999682778945276136635934881, 7784785876118208406766421448001134589978316060346318911980893480821197996940433177250757423605589118524105592512896033101196662701220193382489909493848083272584258790395219823683021787680733698934001676, 7965109078866777630283498413860525718651968644276943045442721193291305806646835807824266291425627037300060041803088396070066203919508854295244177571778276153533559520772676278534360779015659390129361889, 8219353236725997388109275035828245227863700807630237373429509853725270155574108083287836830669865778699694698799267644615292540527308932751013806578324615486389941488706832564487174991048354402136140879, 8410467304997254273432043063023482803947668221039696673969142074393221005032496160912027605263955964513581293680084713938057378165233820399462904665801239427043850904038906308459372333013520938463353561, 8634961356861838609351750788277469254525870810891627137886008730501197411770993047921279073573222331542659968139531481632415997474909214870255694883622962107696884551841897875909179074744991514745555170, 8839028011662936362363028684131834095649147771668713675110695967858294782181133001797265589441314218014537318826910410732590522693351483294580646711659491966555921226376578156012592610205681267608816323, 8979616590382281421677254306789061205323462837351027439851246208007604392137032524760491611271372709501023003183082629028312366579264593581953095585342112154467785014146373808095497133784396444485523849, 9168585508560753729423961210595787838593683316957271224037979866615393380077359312662117026503658851454311017910446873154390707695070690323605015016241557712299769900218620075561202480287121400170764397, 9341061824268883071937685056979323510203338028002622713369055470166465490707257301674008060593570961827137237138729355698644943716939964795806807480269821468300736222585065996583103257161318691705225262, 9464749005951360811240324001204632241285227190256995778157356322015216295038275888127016922953566134903635753859705167394381106600029244689999993540812667316383473220661076331262288991095419399057738109, 9662245746141309674251674982936867362394700385176034539391283924577838367066322551890688325005698701420871812655169865705021844070421226156513630813492722013241817436683698841156245945632110031734002594, 506339505158303070043869262336965602001996758044511715328696252349610345028291150013713031730253844313335127200526813406436662846107963764701011434047493928543240445096985207959]
private def fiberData87 : List ℕ := [141908182498576577737669408008467790121471355255743251363112005573241830017847927371112315748292871611199538970922728532540621640753424291512993400714339210449750806133908194654876252612367568225893401, 285144509743096536402479591485149913882773846857452541176948291040009639155504815864066774101255409581539856472081896223527685865101147627984280616778545678306371990939905868172204805598332584676141897, 478921875375735585435247455142251097459558042411943280860297525709183388265757806837668691246403990209678274198703251444688883793812239400571770137295916083577015730922808143651210685750520554765160495, 723799671092526666012250741833782736577134057020797433136439799006796153375441489191600063500299942254740882478107036225651933373895354774282428876139714882097286760272673100077667398712619821275948083, 870740189130025497327062548327811728205152564769730520475671039563124819833189204690297991423630854344002229930217727291041045682878989120886540822843378981055249406819100510577089672638875201001249939, 1058354025944044747069280420147420997662188474293707886510581180784068047837668707871003125102001578446115152065912509290059907541744336815404569983774861995002836692516307376641082390481370220898759771, 1260650307711636662416194451385379277438905520030852277149055013447406322419217934477836614820390160116079330060590634462495954725584654856174084967217388952070938474956119475920028068594191305564940899, 1451855551789225675625776904699937718289345065723895966971187592806974985084396605877434942293490347749264820784869126003339547610240439225370927935894329943649611615190255298521414490670176011993727077, 1629278502200336211585764471287115885792922316280619808431517498573879368296025130305565728925415427511673270197120943361153870375040603244558470510264978894140068118265565240570701163985571956611091105, 1859591089289165593824410239675013213728693313403162484626221282349118863665529451412608706047440866875173634150510196240556209366192356816315614469376649521242934783439782870599653542174464337094414423, 2071952188240024492272323153224021485890113638933121911372177018749473474228658435946885593918520547696508619788761973200041327740792768523201150088844614216582994913130139496548270078004915050520185273, 2377082815942937228668809102761167814835299627730421491614156833205120410960575645070107000871980731799440241091385470458804527160432771836451130907907330073786519300442306607606606989043620641334664292, 2533065361245738862256852336480296528095379195482306353025765781776869554059615428770469299768915530931948850656933847699527393642220987522753814030205452603435202346113460427291967982288452543249986667, 2743270725134154793235120085628392478004957967457605056569298914096091617874899527748176552450783996416853082418822945380271953696613451630158429068918039683941553475306622974118712850353916432461748859, 2888600446207723591980871705408773055273549976787290166099204090243826336574461493930007697514060123495756058339520507741457159685046144160110517268124432585342830431027793427037833578657661400492495373, 3045834925327712894277760634309189030098666811245833837805195928660011542443563748423962290456304558311730694168276673041503829602048228301878837947222012828592849124122041568282354704321430090227394699, 3158398657672798920509990963518098715812646381547762060093240500368086951311925640220531116514195890346184138818286363469542616557242564001766384154794290373696581626764203596984355560173495562146820315, 3288777516174138310349214355370915728364200314587863655253008028750514839553073975566703853055199661086493686436648162863752775657427261000570998459213984622846862858348398289352531119038314041562116774, 3454437983663529856764628849861873756257341788830837495422258259988288305000576506908026553885323418178834306775663131970125039207931364584383189915876277835134557951023975461347325582390317635561558282, 3574596391203479594913035581120568573487276444617934852103181721043937973819339847010579369738792514386003860915996652392276227065808437531183476088840004726656842000756102193986777622120118473907686495, 3701754385637260570636239484227975397787080015651522711588994573431684898254311913490716264252993610800456632230448459019491683737186927539230711539659480623607053404180011528977909166147091774239887831, 3936470932553554083712215203473518394649461089663731696185054117059909138238947301380021386367356210106524410351157477771224419027944496880342575096967477106054895437130601880985909804438346460956107244, 4065302868252010986055548984939629405958731522844863530766196748029035997337467836081242155664931140428182270474285156975601095142113666486606422523446521234417678412853520152820383708297334887776989856, 4365644612241815054170162791178058838208534524293348709448704014653116266323617003708359069527232303263516109682261525824567849544314142847857117482836367551699105966457768909241783588759449587189928492, 4546209733809637020751650140634660334770613638496265663472644793273668073636527002193642525935487980061519788504277491484192665225105416600206323179534386656503770681641121765850310003990286157397184849, 4761845496965218198671323689871780158520626398658500279889427858970088060142881647347592536214823913914956753657965256890665506621310006541221687370385690602638432539840893175551334207155799108762413597, 4967737200970818090984758523334822152951367646677704722367433136456367303204384230024680112832786720621406842400934092077112355430823612084283203613741532363695591618958931831140210644705510248329653044, 5315897994787789217688976293186352310547351814005988062963653948298831801392710569713704459442180793189617218183539553438290599436702919397463026008570765802068808488974664589438933236031709941530556612, 5471385679550330486086566440270764095951125876140256226371508561845261383996943061771559281038611790833090623585491873357500416225864932698451240196495592859362678725784921573342804095717368893026114447, 5665098222088781709974850046176541108808036257780348538697203641921698158001659720681373937346217975177948521540387915340850323892417182367128874434224535104131594048094338949891994082139579580107212866, 5920441161642010183307917314484987684628549613058826218140848868518282989952768009272823244772687375801571049338369480637605708161831970346090582764755357987471197049973971850145479785168111589598151143, 6130038078361845928427968558801862164342670826623687221658111706385681546707227241061636636482729652933453646107138466871283607452042352843768640157182791804603881604992230788663685419073012137686071461, 6349987793468858281431355009939861424701299466621901084558350940565173291444161597033093851569816138517674906376886142179995253346991472643952145978850056294808350874906887921108703395052195426246904991, 6587214120738136040721047387407416633590380418797592259215282101055672774022160164286505938624387383496842287711638500681198662114338697756412308972560651447542822355900856609347658637858248963782625559, 6821793137446167636688459394547529855787723259768564721746868116210312059613648291393509983102926962331719272044379418924112369887397326563200582497473722974314353856111553210725914128647356754570617296, 6973748179264061698906867266441726873803027638750114101629220117259430967336576295794600764801368926932364560608457375758459451177217125694418206126001266773650361609303370545897401525052151955465591053, 7197401282024979002315796372843267057286166323490353093686685403410966321118056930329489842035331731523786737282070560910543064945393982365585759676850648056370942103486602867416269527285409228371643049, 7364211046653102600676561838311124531835577015472635049333668837752023970553763815990086577340764289075498074207537549263260610835268642586099228386044561372487658742953677837174233107815543291980581762, 7533443065635845772482620351814675986397981461559533781481102379911396590949959354182856737216614891801530331088589696831860273570305399336648754025399983533046765722088432343709447170889360087942988352, 7815906466224655219983330868273696509504248081506555284834214311020682101224364655536546589063124965413313943178320475627366712571688888815086439552320984938194020783056195518649919381243851752757263228, 7958827729574923213821931049329521531651900647902498886795465510432372927666089951978465390991459714396636798563274243948362976334425577333102717568297932599340313297736331519484880175570223007134932101, 8169887620312845286885028048336177607155892724715050852333134467959857765508432124117244821126446116736310376658982185273580250698725564282141128759713342556525853813812649371392748007923387527375887310, 8339588585226883396490475100159279086841413099417719554985572864839194136721928489053391700726600691543914866126537734180123870883013830699465710327096277940052544730703353636497954217952719811277210656, 8559165932189246328784873935545357553944956682298428101264414994624894449994343843680162327051953268445471080189468273893304696444105853193410377243915546261193595766430919114166045958475351074018409470, 8716340917059271796109584255807525254977289314742481510639416261708630696641116030849999790665115106179863917738143831396076623632121856051234828657581516168442238186884420871588812174160016324323003211, 8913319729020341262341482339016628636366205252797820089362382980780099750667434707920897858935442014626856917382095485981470792693443571974261693683367421984546275221351868082523785688076698282423844036, 9096032628608794503541268028702088595767593990833764951894882795875030073925572212927174580947570895214110744872327951606735847564667024553042577413943102835750894586213153624644973345348958410301186174, 9352434711359443771815854917808502004470629307834838173290755637542342421619483628353507914020360717669815728635442947939221430449127960507478367453606027528907531437918534448135377241774065476264922262, 9468132073922563934867224336025594708315760538921117664290704057543452418468540769080238215137141281141748974412774460412355806967643612413171022733230816676565081217414969456648859612579154295169225008, 9641893829984561558642873549414609556068372964067823588916145724896517510239273951149909246676286524757356911509122483933517648150807603463012888136559214106070845899072761102449408706553670993163661505, 506502766767912934717227673951962518821681867599844758645179835896991448333966098158763518571369629565354733747193097889698038914620174988697332389634843946835254398064171112995]
private def fiberData88 : List ℕ := [161945764764434435582535973655743681821575027069859549178634763920818317166986610288288134793009309211395027995561488903589680264409463676473040981965315655634321467388873863088149031190906537077076222, 349989712007368596842036414612711185086373196885864597693708308469883050285556096844402335634234865355242392016311537720959828567249043067971340369871423685302358173823605222315822433261298598220521721, 538860008481366638610914655170019743192090046430158724081374188816710038759404553431738446403825150979304359589534219766689260752790896640105909374529607615053862723291797723185175100226010357407754328, 743940035998206978743607740936988953889002013076787920951144775458713756373476051409895907128510065764476104906916594217494658319704064670449121235620311789123445176489466725321554606038040057230842926, 961346610168723327902247872498363672602427779161403814869293047931882497622104430193166693681973687350987255150258726279735822040153381854581176937191647890592951036411680249828904511480155635434881415, 1141065526720102745665877074610543156163267692830016011799246675347649387603389602873228581882366378844295870435148227768588447034443787509661849682301539879135716657385852102389484694135153642649142370, 1357408358699618461917912968646223643002632867187791430960032636202567796494341085737391917272630513131708710874783508581662000634795628611000453624918838114973852282750762812357908925769294746422792776, 1498631810161831354035115549884839298161839185577050148114403383668877781235915808303226226794092401595835049143934176698050204847060029282038913739957658200333322458317579083734376403457134297308027055, 1674890790719012482624721024713057433683967070647699171874727204708057521403992586020322845363364184615801136233681496195222899109403849222009647407625737271360525486474303141123668675718936912274875219, 1873627419725468046615988700847183870742836302433315905270057883356240268571775106151853622421100908889536589006911587811347900658033990389300779323479994802400412767632177237007021864896903199796026265, 2097406738044759765239334941630257485310464141717287684161899812670570662291314385453445123988631647824091773701551088606681086306879197833182216437450341144080013762027815385218202262807863200232045722, 2259931677307605984484229766766574431285428108106552708261195471502349489920534407740483335236105574595970193335749227832547636254398574461776548580110402146192926003337393532551779237833541551493049272, 2445706887047628668586641023016646199913790085156321842344686813377719469954750277254298937736351271491513826171941102699663181892523838316180000529385521092983028345838197470187436599325430953316864144, 2676994230544282601044215426744444108539854558317455129113469844797418535464169378036976674698657114168278589062850535859431380284391071803001405847443075154392388480697475655873984751828426089908148522, 2814975429216024500163044634873826483109491468897996436238217677690034751093249457667123272472349864834894399042070012984879296558733713022485741447517394349466487487624785364351545357487036661782006753, 3015965976975251359068876822059959786685242911775807563485326037217364203104548117087195637820264304550155239596435398356626992950739958359054455944208077423803097446233025632192065304791225132582324447, 3203286795550043906072778868840151014485372868156034871609974719826855631211530935896010266540476185245248064933668679191841894397669702727589121397190875663363647294788641755787798880735669471635991568, 3391506962498278686427345913523130766912990261363890641566349911467836112921364677712192878021185821439289464796537579717502607997154631985327342469456211622092242312600808288819162274371825358121873956, 3534906223642639372810122553460284164465876166719067063323260843286100113217882461900182822734138127755770376245176672717142478456469292730516959688087236399765920539297149224841062222145472882373103666, 3721332876870311000735065694121908382137645237586973755722547989175233464010550964004052831490696921077200452497326456537470604832570060476564867928078105150480209949434319966218156138830961903961135936, 3916693007927008950552068130792224109976876736533476790931589583488679818871543991475569108483130411566243006279394846126654650795896993911550957836889652459024271591863994713660709670306255663178371281, 4123296598655270587393865420511209136723736470494817510426722224186815915426125506098919123248324721553987466749311129084657838607721036208394508702873460490230767116638205429363026156306881612330000481, 4358803506292035044429506163532923952844999136106919049339615111790489692299241456490367051816627328380372854887449821841163843081983593189452169808854337877760406141084334989942321833311242727346248538, 4579185521725314418918522606956924132921610949594039595686640436113216115680978693533063514991895047071284596839190038941904547113880245320584498010325840099118012955941154868873094456624436023164648641, 4759436674344015295559769023894572962574971614046508667543702988112662744073400486977349552190834042265491138595349942641803825417027554563219597224521468766528673086283684476128358027392593468791366528, 4982641344030615741792888065633152138469191626855109193221554175578405327275742788661383577737527349540332560672789669575298511746942771539393161194498767207197808012984052240288051059329433738326313768, 5098181320676302080258916981845645405963104952232373181443041106762171931770504116001644540583567478354009236529763213405622917275276487071889496144112284638362864516518890112496508722733835270914941771, 5308902641824174389075238542065261943202453505995925213437490275640110134545473259454920384209890558432065712298349220667986427917540865712354898444228080499956815837483067962187908108805087352509467593, 5492146463480164934655181544459623654581401685262388662202145535986478208781123066027795228252958044788565916863765139293344490850627217977252431380721242488948407961885483243798623108241387123017102274, 5772502089513218140546408044039194629138391245206510801235486640469172272032852719261735449946169914304625522481216185491140730052079342253572266418791403202257365416403071887114092820186437108560139389, 5945272518506735563838849921344590017114443577642309200637537099071492307023176296749779779741517078056488447108945496275222646561107618447285419704845997745358239127609742058980307519112587772520098664, 6160244355380466878682758370473502807990984189210836297897254681281077747260257607777336320848511887548764292825132291399543238012228981479653861054429293099494345936983137673092768530790819125010312036, 6424888906817933078534896341059566713635283599606322398636641798386058705649881317791632692892400009752994093793606327171298629395779464832664259895336473267346982921997391793638441891228713113344500916, 6605530239381333050032081788657193082685662520690648445782761326579842133240922585848556431892230295416303630002657613914508293343419506221242242483364818481493380781305275263401626129555128669255588370, 6895561743515419717816341941388786344678079367996717668698035270930976824594993615267407503248212582213919365678889832839977093103177766124974003484906682904203491446592353724165302633941695034890369171, 7112740268727055903435354332499829363467731814085243363473284940341375321639145363841347736573239685102875883508545062168854778271003459478049504906627515518288938817008842268944939134661462222734202931, 7292486194921637712474140549256067700210666370821274018351640431439089207107870269558859174061325583954514902521760940237196259378770890083497675519852183625029914152553411056107961571313329364960063600, 7532890316773056397679345485841448237113495272657481759307660646194243294606627980058822562833908359006190683934846807340981501306875677339671747314548560112090612830783894330001369431974808818103384483, 7761137979884458260356990735361234086193588926081812445328042988045514002643864823622581277503363348144267090927809083526464089794335001934414585128275306315530005377338239940711940151571818521058284703, 7891481798894791212160907047289609630625456772929741979986992343179547522373254475702385424736030246591177433701236964570960043853696076007054299096697614243306409933469137458457978561872179360112779326, 8138227567304135857260246565305116605744414770488796253443200633068044493601459882008912499637856171999867166273853956450670146416217420111008326961763777566604120182370428965865379768584689206518974915, 8310114926750401799930444285912539373730497293999175942500443029587096496170569748618197064056618724382082498057376643270583894975096061559974388061939767153479008926865071463295686925058440851509111462, 8460092789304067842570968796067379946717509355776250657092412673504334053368787551279351432287120090199373959288648011143531946413104758244267052858617572086080045495457190155093306054143116039221310354, 8680406404588001825112653716922487652819703359432086669300358045327802154541882323885495775038778694022956902408368866518427788319107434264289601730691049333853301863085551307746750223792149850971741058, 8883292299724836319458207957459591793442527013574025848117129778637305448700216099148332672672019406545026151266118583396218402604280160073994808520796156115927830412955283056340639355632912784569037103, 9023834451007457293031350522928614406363255597910773479711441671940821554741383758081245865861574844259196342292689887312995217607773734290571328147730293667037485739832026314708756830839837660993911468, 9203240274633212604786937988439057728602222086632448682199936518376988307424392710651180370782941295096045781317074941303342039376365267316070650862883388853235870007504403162232988531419663235435909930, 9372309359755590243844383406672051949801282754421874574864576501187851742750421691528328177576479174151666668430995558183219229550840154490100638168320434900178033102728110221491453407143042586623085702, 9482396891277855581193326162916733253902286544268959364657694623159334735086170357102661518051614309824622279086278063887408186758813151879897348235187795215799943886029751218529831617229403513111908755, 9663153562352684733447306566312693172559769815750457477293402117705430995524398746036349675346280339762001165125591964852281259218804847619655416088890104983174720307394550889035591786799897847894282568, 505736644849175285087773777493966562525651839360164193003850259153178686032425989323504709530931767154183505487710818846472317843683054129388182802218084507670823288376639483998]
private def fiberData89 : List ℕ := [141187243904429326832422459964158738135111764060635655658522194768415349716269273729438326771409471136748038617532145122886578959913811347888178741128968582003008962849929323561467774952688266338411402, 304715701106908624217691364980005482962750210453325916355049329693888378302183597984834270526680197371498387010225594546270128506582066610090719558423378333956848293452936739600145951557200525028972868, 450046443974554437906978795685637810109848701444827754767627859906354002616975899835750428235187981927476861523053341630092580387636568847978218276493359754245478121001845100691195330861905382375189159, 603309847855517421719057973068958765282859059879813797037091870394251566599463917785899725769130579329091229227115249971665283102550446826947516418444233017182798151061049845305332141282066862626972165, 765346350496998839424208433476412537716771318339291829095542826120185561929262540133053455811714948993743657497952904503994559587279238692955261555364456050280320637396991735358327520437936666770973845, 941910613031901892862312329091834759125916914164411859098296458776449989473265535971840303725934326683166965415885114335486531679429522946533906781810493702952308466721440822732370242899873271000439535, 1135183482215918705585397182220134538421198632820798287681084784596303911011680043472766956043241392519095900555336345245551212077289283394956392624900277915909062929676937525318294137560628799188996526, 1249150548353123617778035760222150200435967409383683237400709046848971854059014244748531709804471162453569906341399201650580936575792710192881399776556643860577796526400093587819395927493325814334605426, 1454880924438841156175662258724467246362670636543436613694283442229449613329382691087834152297660400469453701408379748649440290071065478543240781207033499528627537972672961045362691589934287584430988306, 1633834080943419111891897723343396439824837904220444401063941540116583773472285064734764324727473337785785162340280786040465730917039756167941950587323778900405711213668528636991473710011236410178673438, 1930702822123271031000764297793800106215274821491683305186506069832247876594525063471137551240377587416619478439329867448374743564835633290102932386282336943677988518606859790007568801080042103185615746, 2140899134070373652760921979460172722431831289122130366038245703232437887167085225216235100637457169296174730315752131932544820845838831961619130035203848181512968638273408754520001045515629454083517547, 2243597847843823999333400665695234188163279750775415145447868684890718686212831672244273906899674841917375822867963766081254026174140157896380917142371889571866661624890362767483683190799663796827882550, 2482211960029975739574109622648561020972551847478515737273575340698808970252837509904262869656351195923141026518665330723064873987834522257017487654806703922636535754618890830116751821349517873200941304, 2758499130038134048265435670401152117503118119055218727742454000096833215811633021132140867866638791072278049792700097960135364231248018855837924473839600963011706133814151223110955119990379789295219457, 2906043934254489671072566997056460156034790218692923630351609647434620211869308609212165941350718833563506429386659761912665764228706083867925147373680428824466113109873405158403310125246834346905614886, 3146794290668672522575553439857587271502334798415137498626441044667508011341893210141423571823710578705396213443603176510373781066745713235116480986651022962507917237944570431221662035525449510704642843, 3308511787409910576683624708898093481914816895885313048036582672491288250926899925265844462899049225804972689412611371332725689411563339986637257662968129261394932975961322427899659159606644636954774269, 3434216224785459559888046714394411869168241180309872334519876998722478856205296028783881275609635317494028630349564976861707009518845830402253217539271904418507722978014626448758909943213056402518244136, 3565664446405300769709753453325778794810739595343341501365388998411552510223102591988051067197087840819613135287631570687918289717325366700107604873732456524717289398332670337420759733631321652178333825, 3780610295516094309105354916619993175568678387378676233911370442618470175295297230353369136196874080103784830168609703442314213961630316415338220075692095562113636143983500853222978449539760572024527708, 3961410985033121475967949232028036552510628680933504006947254084416652442474827626816621797997353193905157774620253952578687434664443094466401929054699217838857893349580678648084467988377343517707979356, 4222764666292917577387652091500727317963873744918611003629864544547194245940253943668071525116623815907343106369336600229761952542734362357397335710661746336091434381013182955883256300140024986014069031, 4446828096940682616216137700900012499859910949729878784806327164286073882267551294558165001449366790590340911240478614106087899603299873224165330276408812440198864033926295772402628901087634731985724401, 4645408873038421974842228789173928547344131179267899760460189256202111707676138597011148285555223556699783985857910832712767995630969921191976704208954035020951012509304482700542818813558252388269326937, 4833726493708759182219474323243877479421096366158300409859445883884047399751285946181595973899029959280773738220190730658793678005182680316028234298837949648353030054716165586497857188449623591663393471, 5010345724545478381225848323649400777730647885519300882443716174671036970320604016094598269619592001270069357115485276768579822290060099679202341155550409138830058698514043566367348334526629020225947655, 5179665196440526932049931069720120453596257743682279520692678773448940109852836728914249916686126941202980598585807995819025673250094019400487876954588829778607539349207643814054635675913336314236815862, 5447021881521867381738273529224093988135821170970133550992012459580247851942208333901969414090294052432152641417065453354949097664280090820755745253342207701139595206483101168886462279263226522272182594, 5625192123351556496343675935707361592640530927814466483877632800950600857079932503303028921843091185310517401874459412263434959609396678715844570886206704979617314588063733603109423786579952149808288178, 5869477604706833404962931100321286507228469310692691543229999789013247746248223160760281191940173326822065821304770375117814909574174696700760327492229422917395823773065756193214981791188990872103260272, 6033793356703797827458397491818075296724110107528148300872016038614457440582856495706095209048507688827178692809767853923279626660942351436402693265652020832536691733536907523701474185802190215753450127, 6224743907127635973453690484465392375842621798503334427963358658220979024106619813222914628623917272555274312298438271021072725778252600361367339326696788781865741914362657155428526686414904604354349305, 6420558530223776890990430915957390410606737827764635398359500757814383245965031902432866186807228226624224670270732464669012724947228586111764285942546080424869281981549440188768368254552761810661284626, 6546875575607251421630435766668971859795750065985351727634278291655466005767388624372634150516284508775007713272954522063235310421783029807398081056390373117015468671479605124425172584039951357576114206, 6705020133854954706755755658086164286280920216072379748987875309259108809863564862868176822972374466673256562163971036408354065910420770247619445103424736604672845124465019834514934730772290602819680889, 6924675662763476844181995811937327157684279917377497446782678946338443872494776948708914399802750485071687604784855614243875289782113616382672321175485090512631373168711973683717150209797803442756823645, 7078488238411666668500700114885256317486651823771065639084465068236176601076426611122392562116172147200444378815325415113254179191195013177813434713806050004128305776379265658887356646451899308574280830, 7262663308966322297640657388189723902034083176363411152498700153916690279144526864864785244507446230003913893343260941473582399312786628609585850116456284242537374524226456263025311752064607797885069778, 7438175728226207959591828720691362790515066026443347926492520509150883405816973820113550319934568883820102085049166901633929089229385725474321697670633279940377953417824279942412758596776523838868451433, 7710767905278135046346319756384567619682131242860118145201326961023985253685828855335017127269682290697189408118061642824885649617046615678155811176832492365489975611423257136270698820721741887022775271, 7929511165105101531719837236329959997260432773924010878669475846637906560228482357525556839729401419880030454056646278313129092032545864541175738606600704302638242650259058327504490620856671228397009208, 8151211032384797386599566820744629361944279507225908656886191966291662570437502913250441187100690578472255493809015629520056148756198248017825525361393019474688588791472293914997990701552860408279864185, 8327019316789672406546672859678215715912756631882816501523580364381422661664436311936899580201414132034123648142020918910783983895996915436652365101470225240052218580420295258750958959236335516256899564, 8570729565709678494809552720542819196734671989761112535968398357188799369666027191616510947673929782669242625567002563564589784502745845261930432555821125853819988415452870277942138790018724876562273034, 8716491514072963269753865654062629248868533196711450389485546348325621941911625039035622430997883899176783197908563225939984983865175993582090666661022584425364901236749194424101355020563819853787542665, 8961345658043628840473300957602194814381420633332350634641343698929957954114889261357376586305992840516990406396451046312072259505838405266478151720429545223266973383011548590603760141120279925332320926, 9158084595166358209347511502665981574765485592481490071038301887827491482478435766214238588956193360899294143244304200871600396313062098855949198514604219958517699270698933363400456117493310914819116194, 9338135511421905838676571116184246503488346072728090847746240247223207763350436084887536505593331770171829390963038976991568406675500107475639929610100863558188957141255118171635063151385317347359054996, 9608648821557457122600399139511787271497815098969617276256186044041196138661529332939280861113063085973825995534926246076072163881705673889557613860164132080678116521756696818661593968191969651945683580, 505110789787674310506661554219926290248696122243405685906190310513189590197713278922918548548911569939022387283481871530521000794751833972006990615686917838725707532399124494365]
private def fiberData90 : List ℕ := [104842330788280977419664775199881838888887407113354777324855303469705650710112995549428272517991833592207675706036836626527976273245418638679046577513776729754855674029787728849164107839787440699101554, 272594586032424452279872149858101545265034682428699144827794896311740240108025073418491440186580895520271577863194998816532239169512861088720885303281163823432500533880662985734695702929343273603013309, 422807213511882791136042529712144884213856889510618780265257020018918399636963405405651421599961073683078767289855967507267361192663097625408376554679034848661532997495297117955909278844181172358625918, 611061398015844034594899616696683558818469744159729566068497311948536523008944158580676173982463829564176019817738881521127620975378992588875207264567214161730715827270419206918146457762503557715381074, 809276229892072929267878789033752766085712541083117526968630365271693158441097942018595261841297790758561225289253573132531965760520658297657874882709330949547355797681630046526701267592076834918874118, 1016831217226958619109807750161760462480886113462972138045587080359182316093322586791714429918034492405081812530793841634604217790966198209231027447591185678194568035390684126891390081720894933091035443, 1185781897852914597674028139760296937815794489329430874213974690526157577720833554897467634294711941431079069807838573168538657988654424281048459931715236828944328766595351252616949596898411388553435727, 1447227776998590826291033879303430640173184283719916086494612098294036585840873826220104791920574386921653755396240334713579703015181173437326572714039971101183568389651238292219494974736782133745507108, 1633659248186571345561443570311753898860851356950836633510957171141403547866748588647316380190718581524893919004006419221790050159946078590468662138444293683433940543766052935182357156602154629599322232, 1783760625122525469038843020349929195332503347074933989635975070461489606113464068767763713305443403931745345375097260275184871354823562575675563219560858409519035588116203518850428129150846494670434944, 1991270645061918921935131011150371216380756199341791556648276273252530410893337134992355132304656434159780089731315737217982110894915932002277299586774709688447090638724305462301609893311171894336416523, 2197579684608976402310930377372660684854096027419690755946977991611846524013724195450832036361486991202209572208808998028385915263209972924426543232037918319221739764874926776630084728921761522878096297, 2452882109651981154968340606356416071529173348512613747714794924636796090170453780726669940763797010351583408789956307372336853530594920174384826306421001857444345448501582214653790597912761178862459507, 2618106845794981496408285529397055262154982871903112261099664298216224862095091515445299871482206568042273583340024972371359512222394056832931925156224452246107927387946472327742113181577779997237658652, 2874180578774871715295325415316794817946442829975503618612871820741440107302461554249291017378165818271961541522408163576750675909713550327590571921700964928041499449071875407107682137606815605003217748, 3125230882208276206013355351702050665575456338660731205009494906485110598209540139778212642107485644629402815011158489747833471959987991887968371226908505277820859070122264290923658804272944697235391375, 3351866872311471098031804012701143124759478844444526864367732504261472510008260016900957622264889271499283528067960910035693335724436157980183976671152166533472476258221899609269234044016496616829539463, 3644275663523453065017028956230084408338121761226879408911069784324445752638764059347252013716632224371013759161790360013865057646125968345717394657021711443836155191022050113949243079521267611963532310, 3816045786529048287558952997706390477776355164463022832739183015867145659943319150264240591529599501497298281369594178909064158505099027525397899052667138357974354448525063293359532879452782260658250945, 4008025258525527313451496590510267611961489181481670073800767552962374821016507084504963122260193261534104352468140335341566185819935498278392670874554816648924155747625569689349628150639994793573141514, 4245613077096578833496405722305850215380588351082979629169538903019707065928589556655393496953241842575175388908982978894822788396452577916971195870817052935353870479805126200418579373332964519048641153, 4406309390152129807665543110003631308811443329008970050645914955990214197910132338288022638482327338430331897863654729221774994853750633475276183386288543210004441917890121777888449497861143346212735796, 4558488831034771004367084897983319835013638208995893937304041305369843046129449729723580099764434394438657813171658552181412009309672453366581019471465758943592558234001733141214097132117552724654668474, 4717711658211454990031708830122495368836008367476479557703628036215882141280357015459151256056084686393966611788644603256206796899246755800108091720947797430756480373343500102993299545591946001908300230, 4903905152548726574013284242004299504161764436117278924420492213558364843839156811830938750427992891807433217665370468387997988373160839250866233847060797360079589771343797957079121596437819533574152563, 5027813229297243243038085562155191399976399837690873966666370776661778995672000785735572519639177831060347700685051370843181206085069885062166122096458322475819233736021158006885454618972216048501369739, 5312879557087624308772364038734141336970181802730891714708327561030276551310000328441603730841722284668281177724645249833535393856505120030583490651742247885552171898016949708740498258440633996579637902, 5503789958007370472900226374354273918610389964449483341956866683536962638542733427890661191266444451886344544156957945710748261496810516369084046118892872727974520055349681213629869613982402587926129204, 5720469899606660469322921096197229882713999744042279398025302890225966678185208621875133898023297474926112420537805773141484977628282119760349247979635653395986696803815698325048182600864220435277862962, 5909711250245336159045314437264217787075588381664137698065103977907273028092736954680588263922468799925783301020276477160383876602144091663450658333925040875890233436617281750286693174849774170057460697, 6181053245608558521180750954932457280292156243775162876979783687700483786823500617222618765226185790471913511952112823925076389188477397109479164817964431966666865762998080474783230051080687716255625806, 6344273865825166756372806198817806851203945829142349135899414676905180536990885314413808320973911718748283955519817970471329913932903601949458606203650891463773882493037729099814659060721137618984714602, 6607307401282772102208090286960390313314942516813146963478625805690601799981978331862349919170642552571664282675780495735296151091064405796240498108665943334650397970717205020816007454753600082757661851, 6793589954431952463339308992287787638711147480053110496571011529620581918962758171609134975975430617993937426395553293983123732828591334365724095436291711373009623258153201355064058948440854883606067650, 6983105854457273572926789941484178532885255672292980820101906787740917647496708402303704643397346189757015589360903638378294902614671311371847256068929734437031168769577879730547465699813864337363056900, 7148068378051509559565663777761634628404973489956385885727291616664500630703129227496271011539025403157308287606839794532024007419856514499330340529408511212505944191091291043821884439313794392403573132, 7381102150665405419578518714673912832940902780125817083754396476331486216147525239617710777403437047638927161664509525483779464328259287470641676473148302535990926169048050757588901234864517920062845934, 7595336624277408912503409480602955419083014591652424227851086851692145597242326953444484534933136502727161886699111971581780794418143090799020471132667960722813333332725118274428893323231558423655463442, 7791187819901847989412156574741022608681620512681554418666815849465980716091724623743854136872518714707749232575139538122386013400155459952010182208079813337683382428816000347346670024466872072620401141, 7913008269817467396163640367297210092712461347066229043024401734668857269356386932947855383220642679285395565789657049904871538024983119144044305167347982306980857742696554257636772600665922540685570729, 8096337792359254792861308734381869095524794970633381395671099411977941681593120292898602539508484199036451221764489279306152384484086138187282159063137229710496710799615001603898403910959322904189837662, 8234330232865077974311938423242903710513901989575777977121440159227576145202416306498611653268349307169196921662871082400822027248960882838962922031862734164102174352830208494892574366286043337447062182, 8383987045574743804575940282478133712334181430131061360295760437104484924451965430940485302449089305809794610829080278729000117718457011938242463156704382904807205929313462979621833612780929828798440035, 8528277333088525566722147202304549899589172027703497909047903918606696028172816921174829286780939988863993488857721095495964783041162606800267809278315343188677659797952290557160048639526212840298414856, 8685535171812685299537831184312348705625200612620534789783016464649883431723730210632679719957449923464546812014131451790329768772103573419959758404218920045715887921720277831069556251592252421341399581, 8862237694687845746925361922691291593422920192592764116884212161968964448852961020417756552201397009250707650630893979042808908146824209133416226788370058248676529217720483139368443489853175067578005732, 9013961840491827124645787563376871434386960161931573419679245893515678704352730494902602879836345662332922246525721804567792394619251532597065172281531183010853661672135462438313614363653670174640357499, 9198932746696945236595970833898396313563369539881889234674989134264878466954201979247682793224533641572566744342617360941119251820423987269472428690330144756489933615440541304829998819939099537705833417, 9386212831853701385169768529364547770664999640567707142501831863739949013184555108287690301580318602885214566041361974541423713792952196420715215073329145334354237465549209857009830538366508002017910840, 9568477371251262802044789275031371321830387886505362011458402638111272302143898750069635036760521341734684428412445205202208426867578415552072721959121439465278324309863583816728383229938832313164636890, 506255032557082853564869725733820084041177448013143127079092015342545072284660664910122935221699239807240984663814411911027222855525930816963461557107073245709672416358268374206]
private def fiberData : Array (List ℕ) := #[fiberData0, fiberData1, [], fiberData3, [], [], [], [], [], [], [], [], [], fiberData13, [], fiberData15, [], fiberData17, [], fiberData19, [], fiberData21, fiberData22, fiberData23, fiberData24, [], [], [], [], [], [], [], [], [], [], [], fiberData36, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], fiberData55, fiberData56, [], [], [], fiberData60, fiberData61, fiberData62, [], [], [], [], fiberData67, [], fiberData69, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], fiberData87, fiberData88, fiberData89, fiberData90]

private def packedPhaseMasks : ℕ → ℕ
  | 0 => 0x0
  | 1 => 0xca00ca00ca00ca00ca00ca00ca00ca00
  | 2 => 0x936c5a5aff00f0f0ccccaaaa00000000936c5a5aff00f0f0ccccaaaa00000000936c5a5aff00f0f0ccccaaaa00000000936c5a5aff00f0f0ccccaaaa00000000
  | 3 => 0x36c96c93c936936ca5a55a5aa5a55a5af00f00ff0ff0ff000f0ff0f00f0ff0f0999933336666cccc5555aaaa5555aaaaffffffff00000000ffff0000ffff0000936c936c936c936c5a5a5a5a5a5a5a5aff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa0000000000000000000000000000000036c96c93c936936ca5a55a5aa5a55a5af00f00ff0ff0ff000f0ff0f00f0ff0f0999933336666cccc5555aaaa5555aaaaffffffff00000000ffff0000ffff0000936c936c936c936c5a5a5a5a5a5a5a5aff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa00000000000000000000000000000000
  | 4 => 0x6c93c936936c36c9c936936c36c96c93936c36c96c93c93636c96c93c936936c5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5a00ff0ff0ff00f00f0ff0ff00f00f00ffff00f00f00ff0ff0f00f00ff0ff0ff00f0f00f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f00f0f0f0ff0f00f0ff0f033336666cccc99996666cccc99993333cccc999933336666999933336666ccccaaaa5555aaaa55555555aaaa5555aaaaaaaa5555aaaa55555555aaaa5555aaaaffff00000000ffff00000000ffffffff0000ffffffff0000ffffffff000000000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff000036c936c936c936c96c936c936c936c93c936c936c936c936936c936c936c936ca5a5a5a5a5a5a5a55a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5af00ff00ff00ff00f00ff00ff00ff00ff0ff00ff00ff00ff0ff00ff00ff00ff000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0999999999999999933333333333333336666666666666666cccccccccccccccc5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff000000000000000036c96c93c936936c36c96c93c936936c36c96c93c936936c36c96c93c936936ca5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5af00f00ff0ff0ff00f00f00ff0ff0ff00f00f00ff0ff0ff00f00f00ff0ff0ff000f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f0999933336666cccc999933336666cccc999933336666cccc999933336666cccc5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaaffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000936c936c936c936c936c936c936c936c936c936c936c936c936c936c936c936c5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5aff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def allLinears (dim : ℕ) : ℕ := 2 ^ (4 ^ dim) - 1

private def linearPlane (dim active bit : ℕ) : ℕ :=
  (packedPhaseMasks dim >>> ((active * 2 + bit) * 4 ^ dim)) &&& allLinears dim

private theorem linearPlane_spec (d : Fin 5) (a : Fin 16) (bit : Fin 2)
    (l : Fin (4 ^ d.val)) :
    (linearPlane d.val a.val bit.val).testBit l.val =
      (cachedLinear d.val l.val a.val).testBit bit.val := by
  revert a bit l
  fin_cases d <;> decide +kernel

private theorem cachedCross_even (d : Fin 5) (a : Fin 16) (c : Fin (crossCount d.val)) :
    cachedCross d.val c.val a.val = 0 ∨ cachedCross d.val c.val a.val = 2 := by
  revert a c
  fin_cases d <;> decide +kernel

private def phasePlane (dim cross active bit : ℕ) : ℕ :=
  let plane := linearPlane dim active bit
  if bit = 1 && cachedCross dim cross active == 2 then plane ^^^ allLinears dim else plane

private theorem testBit_allLinears {d l : ℕ} (hl : l < 4 ^ d) :
    (allLinears d).testBit l = true := by
  simp [allLinears, hl]

private theorem fourPhase_addTwo (x : Fin 4) (b : Fin 2) :
    ((x.val + 2) % 4).testBit b.val =
      (x.val.testBit b.val ^^ (b.val == 1)) := by
  revert x b
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem phasePlane_spec {d a c l : ℕ} (hd : d < 5) (ha : a < 16)
    (hc : c < crossCount d) (hl : l < 4 ^ d) (b : Fin 2) :
    (phasePlane d c a b.val).testBit l =
      ((cachedLinear d l a + cachedCross d c a) % 4).testBit b.val := by
  have hlin := linearPlane_spec ⟨d, hd⟩ ⟨a, ha⟩ b ⟨l, hl⟩
  change (linearPlane d a b.val).testBit l = _ at hlin
  have hbound : cachedLinear d l a < 4 := Nat.mod_lt _ (by decide)
  rcases cachedCross_even ⟨d, hd⟩ ⟨a, ha⟩ ⟨c, hc⟩ with h | h
  · change cachedCross d c a = 0 at h
    simp only [phasePlane, h, Nat.add_zero, show ((0 : ℕ) == 2) = false by decide,
      Bool.and_false, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt hbound]
    exact hlin
  · change cachedCross d c a = 2 at h
    have hspec := fourPhase_addTwo ⟨cachedLinear d l a, hbound⟩ b
    change ((cachedLinear d l a + 2) % 4).testBit b.val =
      ((cachedLinear d l a).testBit b.val ^^ (b.val == 1)) at hspec
    rw [h, hspec]
    fin_cases b <;> simp [phasePlane, h, hlin, testBit_allLinears hl]

private def localMatch (row : Chart_B5) (cross index pos : ℕ) : ℕ :=
  let action := actionCode index pos
  let a := row.coords[pos]!
  let b := row.coords[action % 16]!
  let all := allLinears row.dim
  if a < 16 then
    if b < 16 then
      let a₁ := phasePlane row.dim cross a 0
      let a₂ := phasePlane row.dim cross a 1
      let b₁ := phasePlane row.dim cross b 0
      let b₂ := phasePlane row.dim cross b 1
      let p := action / 16
      let low := if p.testBit 0 then b₁ ^^^ all else b₁
      let high := (if p.testBit 1 then b₂ ^^^ all else b₂) ^^^
        (if p.testBit 0 then b₁ else 0)
      all ^^^ ((a₁ ^^^ low) ||| (a₂ ^^^ high))
    else 0
  else if b < 16 then 0 else all

private theorem localBits_sound (a b p : Fin 4)
    (h :
      (true ^^ ((a.val.testBit 0 ^^ (if p.val.testBit 0 then b.val.testBit 0 ^^ true else b.val.testBit 0)) ||
        (a.val.testBit 1 ^^ ((if p.val.testBit 1 then b.val.testBit 1 ^^ true else b.val.testBit 1) ^^
          (if p.val.testBit 0 then b.val.testBit 0 else false))))) = true) :
    a.val + 1 = rotateDigit p.val (b.val + 1) := by
  revert a b p
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem localMatch_sound (row : Chart_B5) {cross idx pos l : ℕ}
    (hd : row.dim < 5) (hc : cross < crossCount row.dim) (hl : l < 4 ^ row.dim)
    (h : (localMatch row cross idx pos).testBit l = true) :
    fastAmplitude row.dim l cross row.coords[pos]! =
      rotateDigit (actionCode idx pos / 16)
        (fastAmplitude row.dim l cross row.coords[actionCode idx pos % 16]!) := by
  let a := row.coords[pos]!
  let b := row.coords[actionCode idx pos % 16]!
  let p := actionCode idx pos / 16
  have hp : p < 4 := by
    have hact : actionCode idx pos < 64 := Nat.mod_lt _ (by decide)
    dsimp [p]
    omega
  let A := (cachedLinear row.dim l a + cachedCross row.dim cross a) % 4
  let B := (cachedLinear row.dim l b + cachedCross row.dim cross b) % 4
  change fastAmplitude row.dim l cross a = rotateDigit p (fastAmplitude row.dim l cross b)
  dsimp only [localMatch] at h
  change Nat.testBit (if a < 16 then _ else _) l = true at h
  dsimp only [a, b] at h
  by_cases ha : row.coords[pos]! < 16 <;>
    by_cases hb : row.coords[actionCode idx pos % 16]! < 16
  · rw [ite_eq_left ha, ite_eq_left hb] at h
    have ha0 : (phasePlane row.dim cross row.coords[pos]! 0).testBit l = A.testBit 0 :=
      phasePlane_spec hd ha hc hl (0 : Fin 2)
    have ha1 : (phasePlane row.dim cross row.coords[pos]! 1).testBit l = A.testBit 1 :=
      phasePlane_spec hd ha hc hl (1 : Fin 2)
    have hb0 : (phasePlane row.dim cross row.coords[actionCode idx pos % 16]! 0).testBit l = B.testBit 0 :=
      phasePlane_spec hd hb hc hl (0 : Fin 2)
    have hb1 : (phasePlane row.dim cross row.coords[actionCode idx pos % 16]! 1).testBit l = B.testBit 1 :=
      phasePlane_spec hd hb hc hl (1 : Fin 2)
    have hphase : (true ^^ ((A.testBit 0 ^^
        (if p.testBit 0 then B.testBit 0 ^^ true else B.testBit 0)) ||
        (A.testBit 1 ^^ ((if p.testBit 1 then B.testBit 1 ^^ true else B.testBit 1) ^^
          (if p.testBit 0 then B.testBit 0 else false))))) = true := by
      simpa only [apply_ite (fun n : ℕ => n.testBit l), Nat.testBit_xor, Nat.testBit_or,
        Nat.zero_testBit, testBit_allLinears hl, ha0, ha1, hb0, hb1] using h
    have hresult : A + 1 = rotateDigit p (B + 1) :=
      localBits_sound ⟨A, Nat.mod_lt _ (by decide)⟩ ⟨B, Nat.mod_lt _ (by decide)⟩ ⟨p, hp⟩ hphase
    dsimp only [a, b]
    simpa only [fastAmplitude, ite_eq_left ha, ite_eq_left hb] using hresult
  · simp only [ite_eq_left ha, ite_eq_right hb, Nat.zero_testBit, Bool.false_eq_true] at h
  · simp only [ite_eq_right ha, ite_eq_left hb, Nat.zero_testBit, Bool.false_eq_true] at h
  · have hA : fastAmplitude row.dim l cross a = 0 := ite_eq_right (show ¬ a < 16 from ha)
    have hB : fastAmplitude row.dim l cross b = 0 := ite_eq_right (show ¬ b < 16 from hb)
    rw [hA, hB]
    rfl

private def cutMatchMask (row : Chart_B5) (cross idx : ℕ) : ℕ :=
  (List.range 16).foldr (fun pos acc => localMatch row cross idx pos &&& acc) (allLinears row.dim)

private theorem fold_and_spec (f : ℕ → ℕ) (xs : List ℕ) (base bit : ℕ)
    (h : (xs.foldr (fun x acc => f x &&& acc) base).testBit bit = true) :
    ∀ x ∈ xs, (f x).testBit bit = true := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

private theorem fold_or_spec (f : ℕ → ℕ) (xs : List ℕ) (bit : ℕ)
    (h : (xs.foldr (fun x acc => f x ||| acc) 0).testBit bit = true) :
    ∃ x ∈ xs, (f x).testBit bit = true := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨y, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, h⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

private def crossMask (row : Chart_B5) (cross : ℕ) : ℕ :=
  let choices := row.witnesses[cross]!
  (List.range 19).foldr (fun slot acc =>
    let code := (choices >>> (7 * slot)) % 128
    (if 0 < code && code ≤ measurementArray.size then cutMatchMask row cross (code - 1)
      else 0) ||| acc) 0

private def checkChartRow (row : Chart_B5) : Bool :=
  (List.range (crossCount row.dim)).all fun cross =>
    crossMask row cross == allLinears row.dim

set_option maxHeartbeats 1000000 in
private theorem checkChartRow_sound {row : Chart_B5} {l c : ℕ} (hd : row.dim < 5)
    (hl : l < 4 ^ row.dim) (hc : c < crossCount row.dim)
    (hlen : row.coords.length = 16) (h : checkChartRow row = true) :
    ∃ idx < measurementArray.size,
      fastFixedCheck idx ((row.coords.map (fastAmplitude row.dim l c)).toArray) = true := by
  have hmask : crossMask row c = allLinears row.dim :=
    beq_iff_eq.mp (List.all_eq_true.mp h _ (List.mem_range.mpr hc))
  have hbit : (crossMask row c).testBit l = true := hmask ▸ testBit_allLinears hl
  obtain ⟨slot, _, hs⟩ := fold_or_spec _ _ _ hbit
  let code := (row.witnesses[c]! >>> (7 * slot)) % 128
  change (if 0 < code && code ≤ measurementArray.size then cutMatchMask row c (code - 1)
    else 0).testBit l = true at hs
  split at hs
  next hcode =>
    have hcode' : 0 < code ∧ code ≤ measurementArray.size := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hcode
    refine ⟨code - 1, by omega, List.all_eq_true.mpr ?_⟩
    intro i _
    apply beq_iff_eq.mpr
    have he := localMatch_sound row hd hc hl
      (fold_and_spec _ _ _ _ hs i.val (List.mem_range.mpr i.isLt))
    have hv (j : ℕ) (hj : j < 16) :
        ((row.coords.map (fastAmplitude row.dim l c)).toArray)[j]! =
        fastAmplitude row.dim l c row.coords[j]! := by
      have h' : j < row.coords.length := by rw [hlen]; exact hj
      simp [h']
    change ((row.coords.map (fastAmplitude row.dim l c)).toArray)[i.val]! =
      rotateDigit (actionCode (code - 1) i.val / 16)
        ((row.coords.map (fastAmplitude row.dim l c)).toArray)[actionCode (code - 1) i.val % 16]!
    rw [hv _ i.isLt, hv _ (Nat.mod_lt _ (by decide))]
    exact he
  next => simp at hs

/-- Each packed row gives an atlas index and the projective direction of its image. -/
private def unpackRows (data : List ℕ) : List Row :=
  ((data.flatMap fun word => (List.range 24).map fun pos =>
    (word >>> (28 * pos)) % 268435456).take 1221).map fun word =>
      (word / 2048, word % 2048)

private def entriesOf (data : List Row) : List Row :=
  data.map fun (key, index) => (key, atlasWord index)

private def indexMask (rows : List Row) : ℕ :=
  rows.foldr (fun row mask => 2 ^ row.2 ||| mask) 0

private theorem indexMask_mem (rows : List Row) (i : ℕ)
    (hi : (indexMask rows).testBit i = true) : ∃ row ∈ rows, row.2 = i := by
  induction rows with
  | nil => simp [indexMask] at hi
  | cons row tail ih =>
    simp only [indexMask, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | hi
    · exact ⟨row, List.mem_cons_self, hi⟩
    · obtain ⟨r, hr, he⟩ := ih hi
      exact ⟨r, List.mem_cons_of_mem _ hr, he⟩

private def atlasEntry (w : ℕ) : Bool :=
  atlasIndex w < 1221 && atlasWord (atlasIndex w) == w

private theorem codeAtlas_complete : codes3.all atlasEntry = true := by
  decide +kernel

private def momentTerm (weights word i : ℕ) : ℕ :=
  ((weights >>> (17 * i)) % 131072) *
    (decode ((word >>> (3 * i)) % 8)).val

private def momentValue (weights word : ℕ) : ℕ :=
  (momentTerm weights word 0 + momentTerm weights word 1 +
   momentTerm weights word 2 + momentTerm weights word 3 +
   momentTerm weights word 4 + momentTerm weights word 5 +
   momentTerm weights word 6 + momentTerm weights word 7) % 65537

private theorem momentValue_spec (w code : ℕ) :
    (moment (m := 8) w (ray code)).val = momentValue w code := by
  have hd (i : Fin 8) :
      (weights w i * ray code i : F) = (momentTerm w code i.val : F) := by
    simp only [momentTerm, Nat.cast_mul, weights, ray, phaseDigit,
      Nat.shiftRight_eq_div_pow, ZMod.natCast_zmod_val]
    rw [show (8 : ℕ) ^ i.val = 2 ^ (3 * i.val) by rw [pow_mul]; rfl]
  change (sumIndices 8 (fun i => weights w i * ray code i)).val = _
  simp only [hd, sumIndices_eq]
  rw [← Nat.cast_sum, ZMod.val_natCast]
  simp only [momentValue, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num
  ac_rfl

private def sameDirection (a b key : ℕ) : Bool :=
  if a == 0 then
    key == (if b == 0 then 0 else 1)
  else
    2 ≤ key && key < 65539 && (a * (key - 2)) % 65537 == b

private theorem sameDirection_sound (a b : F) (key : ℕ)
    (h : sameDirection a.val b.val key = true) : direction (a, b) = key := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst a
      subst b
      change (key == 0) = true at h
      exact (beq_iff_eq.mp h).symm
    · subst a
      have hh : b.val ≠ 0 := (ZMod.val_eq_zero b).not.mpr hb
      simp only [sameDirection, ZMod.val_zero, beq_self_eq_true, ite_true,
        beq_iff_eq, hh, ite_false] at h
      simpa only [direction, ite_true, hb, ite_false] using h.symm
  · have hh : a.val ≠ 0 := (ZMod.val_eq_zero a).not.mpr ha
    simp only [sameDirection, beq_iff_eq, hh, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₂, hlim⟩, hmod⟩ := h
    have he : (b / a : F) = ((key - 2 : ℕ) : F) := by
      apply (div_eq_iff ha).mpr
      apply ZMod.val_injective 65537
      rw [ZMod.val_mul, ZMod.val_natCast_of_lt (by omega : key - 2 < 65537), Nat.mul_comm, hmod]
    simp only [direction, ha, ite_false, he, ZMod.val_natCast_of_lt (by omega : key - 2 < 65537)]
    omega

private def matchEntry (a b : ℕ) (r : Row) : Bool :=
  sameDirection (momentValue a r.2) (momentValue b r.2) r.1

private theorem matchEntry_sound (m : Measurement_B5) (row : Row)
    (h : matchEntry m.firstWeights m.secondWeights row = true) :
    direction (m.proj (ray row.2)) = row.1 := by
  unfold matchEntry at h
  rw [← momentValue_spec, ← momentValue_spec] at h
  exact sameDirection_sound _ _ _ h

private def checkMeasurementIndex (i : ℕ) : Bool :=
  let rows := unpackRows fiberData[i]!
  let entries := entriesOf rows
  let m := measurementArray[i]!
  (indexMask rows == 2 ^ 1221 - 1) &&
    entries.all (matchEntry m.firstWeights m.secondWeights) &&
    fiberCheck entries

private theorem checkedEntries (i : ℕ) (h : checkMeasurementIndex i = true) :
    ∃ entries : List Row,
      (∀ w, atlasEntry w = true → (direction (measurementArray[i]!.proj (ray w)), w) ∈ entries) ∧
      fiberCheck entries = true := by
  let rows := unpackRows fiberData[i]!
  let entries := entriesOf rows
  dsimp only [checkMeasurementIndex] at h
  obtain ⟨hh, hf⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp hh
  have hm : indexMask rows = 2 ^ 1221 - 1 := beq_iff_eq.mp hc
  refine ⟨entries, ?_, hf⟩
  intro w hw
  obtain ⟨hj, hjw⟩ := Bool.and_eq_true_iff.mp hw
  let j := atlasIndex w
  have hj' : j < 1221 := of_decide_eq_true hj
  have hjw' : atlasWord j = w := beq_iff_eq.mp hjw
  have hbit : (indexMask rows).testBit j = true := by
    rw [hm, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hj'
  obtain ⟨row, hrow, hidx⟩ := indexMask_mem rows j hbit
  have hmem : (row.1, atlasWord row.2) ∈ entries := List.mem_map_of_mem hrow
  rw [hidx, hjw'] at hmem
  have hd : direction (measurementArray[i]!.proj (ray w)) = row.1 :=
    matchEntry_sound _ _ (List.all_eq_true.mp hk _ hmem)
  rwa [hd]

private theorem verifiedFiber0 : checkMeasurementIndex 0 = true := by decide +kernel
private theorem verifiedFiber1 : checkMeasurementIndex 1 = true := by decide +kernel
private theorem verifiedFiber3 : checkMeasurementIndex 3 = true := by decide +kernel
private theorem verifiedFiber13 : checkMeasurementIndex 13 = true := by decide +kernel
private theorem verifiedFiber15 : checkMeasurementIndex 15 = true := by decide +kernel
private theorem verifiedFiber17 : checkMeasurementIndex 17 = true := by decide +kernel
private theorem verifiedFiber19 : checkMeasurementIndex 19 = true := by decide +kernel
private theorem verifiedFiber21 : checkMeasurementIndex 21 = true := by decide +kernel
private theorem verifiedFiber22 : checkMeasurementIndex 22 = true := by decide +kernel
private theorem verifiedFiber23 : checkMeasurementIndex 23 = true := by decide +kernel
private theorem verifiedFiber24 : checkMeasurementIndex 24 = true := by decide +kernel
private theorem verifiedFiber36 : checkMeasurementIndex 36 = true := by decide +kernel
private theorem verifiedFiber55 : checkMeasurementIndex 55 = true := by decide +kernel
private theorem verifiedFiber56 : checkMeasurementIndex 56 = true := by decide +kernel
private theorem verifiedFiber60 : checkMeasurementIndex 60 = true := by decide +kernel
private theorem verifiedFiber61 : checkMeasurementIndex 61 = true := by decide +kernel
private theorem verifiedFiber62 : checkMeasurementIndex 62 = true := by decide +kernel
private theorem verifiedFiber67 : checkMeasurementIndex 67 = true := by decide +kernel
private theorem verifiedFiber69 : checkMeasurementIndex 69 = true := by decide +kernel
private theorem verifiedFiber87 : checkMeasurementIndex 87 = true := by decide +kernel
private theorem verifiedFiber88 : checkMeasurementIndex 88 = true := by decide +kernel
private theorem verifiedFiber89 : checkMeasurementIndex 89 = true := by decide +kernel
private theorem verifiedFiber90 : checkMeasurementIndex 90 = true := by decide +kernel
private def representatives : List ℕ := [0, 1, 3, 13, 15, 17, 19, 21, 22, 23, 24, 36, 55, 56, 60, 61, 62, 67, 69, 87, 88, 89, 90]

private theorem fiberChecked (i : ℕ) (hi : i ∈ representatives) :
    checkMeasurementIndex i = true := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifiedFiber0
  · exact verifiedFiber1
  · exact verifiedFiber3
  · exact verifiedFiber13
  · exact verifiedFiber15
  · exact verifiedFiber17
  · exact verifiedFiber19
  · exact verifiedFiber21
  · exact verifiedFiber22
  · exact verifiedFiber23
  · exact verifiedFiber24
  · exact verifiedFiber36
  · exact verifiedFiber55
  · exact verifiedFiber56
  · exact verifiedFiber60
  · exact verifiedFiber61
  · exact verifiedFiber62
  · exact verifiedFiber67
  · exact verifiedFiber69
  · exact verifiedFiber87
  · exact verifiedFiber88
  · exact verifiedFiber89
  · exact verifiedFiber90


private def gateSource (gate : Fin 5) (i : Fin 8) : Fin 8 :=
  if gate = 0 then Fin.ofNat 8 ((i.val &&& 4) ||| ((i.val &&& 1) <<< 1) ||| ((i.val >>> 1) &&& 1))
  else if gate = 1 then Fin.ofNat 8 ((i.val &&& 1) ||| ((i.val &&& 2) <<< 1) ||| ((i.val >>> 1) &&& 2))
  else if gate = 2 then Fin.ofNat 8 (i.val ^^^ 1)
  else i

private def gatePhase (gate : Fin 5) (i : Fin 8) : ℕ :=
  if gate = 3 then i.val % 2 else if gate = 4 then 3 * (i.val % 2) else 0

private def gateMap (gate : Fin 5) : Vec 8 →ₗ[F] Vec 8 :=
  LinearMap.pi fun i => (256 : F)^gatePhase gate i • LinearMap.proj (gateSource gate i)

private def gateDigit (gate : Fin 5) (scale : Fin 4) (i : Fin 8) (d : ℕ) : ℕ :=
  rotateDigit (gatePhase gate i + scale.val) (min d 4)

private def gateWord (gate : Fin 5) (scale : Fin 4) (word : ℕ) : ℕ :=
  packWord (List.ofFn fun i : Fin 8 =>
    gateDigit gate scale i (phaseDigit word (gateSource gate i).val))

private theorem gateDigit_sound : ∀ (g : Fin 5) (s : Fin 4) (i : Fin 8) (d : Fin 8),
    decode (gateDigit g s i d.val) =
      (256 : F)^s.val * ((256 : F)^gatePhase g i * decode d.val) := by decide +kernel

private theorem gateDigit_bound (g : Fin 5) (s : Fin 4) (i : Fin 8) (d : ℕ) :
    gateDigit g s i d < 8 := by
  unfold gateDigit rotateDigit
  split
  · decide
  · have := Nat.mod_lt (min d 4 - 1 + (gatePhase g i + s.val)) (by decide : 0 < 4)
    omega

private theorem gateWord_sound (g : Fin 5) (s : Fin 4) (w : ℕ) :
    ray (m := 8) (gateWord g s w) = (256 : F)^s.val • gateMap g (ray w) := by
  funext i
  let digits := List.ofFn fun j : Fin 8 =>
    gateDigit g s j (phaseDigit w (gateSource g j).val)
  have hd : ∀ d ∈ digits, d < 8 := by
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact gateDigit_bound _ _ _ _
  have hi : i.val < digits.length := by
    change i.val < (List.ofFn _).length
    rw [List.length_ofFn]
    exact i.isLt
  change decode (phaseDigit (packWord digits) i.val) =
    (256 : F)^s.val * ((256 : F)^gatePhase g i * decode (phaseDigit w (gateSource g i).val))
  rw [unpackWord hd _ hi]
  have hval : digits[i.val] = gateDigit g s i (phaseDigit w (gateSource g i).val) :=
    List.getElem_ofFn hi
  rw [hval]
  exact gateDigit_sound g s i ⟨phaseDigit w (gateSource g i).val, Nat.mod_lt _ (by decide)⟩

private def gateCode (g : Fin 5) (w : ℕ) : Bool :=
  (List.finRange 4).any fun s => atlasEntry (gateWord g s w)

private def gateBlock (g : Fin 5) (block : Fin 39) : Bool :=
  (List.range 32).all fun offset =>
    let i := 32 * block.val + offset
    if i < 1221 then gateCode g (atlasWord i) else true

private theorem gatePreserves (checks : ∀ g b, gateBlock g b = true) (g : Fin 5)
    {w : ℕ} (hw : atlasEntry w = true) :
    ∃ z, atlasEntry z = true ∧ ∃ a : F, a ≠ 0 ∧ gateMap g (ray w) = a • ray z := by
  obtain ⟨hi, he⟩ := Bool.and_eq_true_iff.mp hw
  let i := atlasIndex w
  have hi : i < 1221 := of_decide_eq_true hi
  have he : atlasWord i = w := beq_iff_eq.mp he
  have h : gateCode g w = true := by
    have h := List.all_eq_true.mp (checks g ⟨i / 32, by omega⟩) (i % 32)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change (if 32 * (i / 32) + i % 32 < 1221 then
      gateCode g (atlasWord (32 * (i / 32) + i % 32)) else true) = true at h
    rwa [show 32 * (i / 32) + i % 32 = i by omega, ite_eq_left hi, he] at h
  obtain ⟨s, _, hs⟩ := List.any_eq_true.mp h
  have hn : (256 : F) ^ s.val ≠ 0 := pow_ne_zero _ (by decide)
  refine ⟨gateWord g s w, hs, _, inv_ne_zero hn, ?_⟩
  rw [gateWord_sound, inv_smul_smul₀ hn]

private def gatePath : List (Fin 5) → Vec 8 →ₗ[F] Vec 8
  | [] => LinearMap.id
  | g :: rest => (gatePath rest).comp (gateMap g)

private theorem pathPreserves (checks : ∀ g b, gateBlock g b = true) (path : List (Fin 5))
    {w : ℕ} (hw : atlasEntry w = true) :
    ∃ z, atlasEntry z = true ∧ ∃ a : F, a ≠ 0 ∧ gatePath path (ray w) = a • ray z := by
  induction path generalizing w with
  | nil => exact ⟨w, hw, 1, one_ne_zero, by simp [gatePath]⟩
  | cons g path ih =>
    obtain ⟨z, hz, a, ha, he⟩ := gatePreserves checks g hw
    obtain ⟨v, hv, b, hb, he'⟩ := ih hz
    refine ⟨v, hv, a*b, mul_ne_zero ha hb, ?_⟩
    simp [gatePath, he, he', mul_smul]

private structure OrbitData_B5 where
  rep : ℕ
  path : List (Fin 5)
  coeffs : ℕ
  deriving Inhabited

private def orbitData : Array OrbitData_B5 := #[
  ⟨0, [], 2251799813685249⟩,
  ⟨1, [], 2251799813685249⟩,
  ⟨1, [4, 2, 0, 4, 2, 0], 576460752303423744⟩,
  ⟨3, [], 2251799813685249⟩,
  ⟨3, [4, 2, 0, 4, 2, 0], 576460752303423744⟩,
  ⟨3, [0], 2251799813685249⟩,
  ⟨3, [4, 2, 0, 4, 2], 576460752303423744⟩,
  ⟨1, [4, 2, 1, 0, 4, 2], 576460752303423744⟩,
  ⟨1, [1, 0], 2251799813685249⟩,
  ⟨3, [1, 0], 2251799813685249⟩,
  ⟨3, [4, 2, 1, 0, 4, 2], 576460752303423744⟩,
  ⟨1, [4, 2, 0, 4, 2], 576460752303423744⟩,
  ⟨1, [0], 2251799813685249⟩,
  ⟨13, [], 2251799813685249⟩,
  ⟨13, [4, 4, 0, 3, 2, 1, 0, 3, 2, 1, 0], 146999743637186674944⟩,
  ⟨15, [], 2251799813685249⟩,
  ⟨15, [4, 4, 0, 3, 2, 1, 0, 3, 2, 1, 0], 146999743637186674944⟩,
  ⟨17, [], 2251799813685249⟩,
  ⟨17, [0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 576460752303423744⟩,
  ⟨19, [], 2251799813685249⟩,
  ⟨19, [0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 576460752303423744⟩,
  ⟨21, [], 2251799813685249⟩,
  ⟨22, [], 2251799813685249⟩,
  ⟨23, [], 2251799813685249⟩,
  ⟨24, [], 2251799813685249⟩,
  ⟨24, [0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 576460752303423744⟩,
  ⟨24, [4, 2, 1, 0, 4, 2, 0], 576460752303423744⟩,
  ⟨24, [4, 2, 0, 4, 2, 0, 1], 576460752303423744⟩,
  ⟨24, [4, 2, 0, 4, 2, 0], 576460752303423744⟩,
  ⟨24, [4, 2, 1, 0, 4, 2, 0, 1], 576460752303423744⟩,
  ⟨24, [4, 2, 1, 0, 4, 2, 0], 576460752303423744⟩,
  ⟨24, [4, 2, 0, 4, 2, 0, 1], 576460752303423744⟩,
  ⟨23, [0], 2251799813685249⟩,
  ⟨23, [4, 2, 0, 4, 2], 576460752303423744⟩,
  ⟨24, [0, 1], 2251799813685249⟩,
  ⟨24, [4, 2, 0, 4, 2, 1], 576460752303423744⟩,
  ⟨36, [], 2251799813685249⟩,
  ⟨36, [0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 576460752303423744⟩,
  ⟨19, [0, 3, 2, 0], 147573952589676478464⟩,
  ⟨19, [0, 4, 4, 1, 0, 4, 2, 0, 1, 0], 2251799813685249⟩,
  ⟨15, [4, 0, 4, 4, 1, 0, 3, 2, 1, 0], 147573952589709901569⟩,
  ⟨15, [3, 0, 4, 2, 0], 2251808370392833⟩,
  ⟨17, [4, 4, 0, 3, 2, 0], 576460752303423744⟩,
  ⟨17, [0, 4, 2, 1, 0, 4, 4, 0, 1, 0], 146999743637186674944⟩,
  ⟨13, [4, 0, 4, 4, 1, 0, 3, 2, 1, 0], 576460760859803649⟩,
  ⟨13, [3, 0, 4, 2, 0], 146999743637220360193⟩,
  ⟨24, [4, 2, 1, 0, 4, 2], 576460752303423744⟩,
  ⟨24, [0, 4, 2, 1, 0, 4, 2, 1], 576460752303423744⟩,
  ⟨24, [4, 2, 1, 0, 4, 2], 576460752303423744⟩,
  ⟨24, [0, 4, 2, 1, 0, 4, 2, 1], 576460752303423744⟩,
  ⟨24, [0, 1, 0], 2251799813685249⟩,
  ⟨24, [4, 2, 0, 4, 2, 1, 0], 576460752303423744⟩,
  ⟨23, [1, 0], 2251799813685249⟩,
  ⟨21, [1, 0], 2251799813685249⟩,
  ⟨22, [1, 0], 2251799813685249⟩,
  ⟨55, [], 2251799813685249⟩,
  ⟨56, [], 2251799813685249⟩,
  ⟨36, [1], 2251799813685249⟩,
  ⟨56, [4, 4, 0, 4, 2, 1, 0, 2, 0, 1, 0], 576460752303423744⟩,
  ⟨55, [4, 0, 2, 1, 0, 3, 2, 0, 1, 0], 147573952589676413184⟩,
  ⟨60, [], 2251799813685249⟩,
  ⟨61, [], 2251799813685249⟩,
  ⟨62, [], 2251799813685249⟩,
  ⟨60, [4, 4, 0, 3, 2, 1, 0, 2], 576460752303423744⟩,
  ⟨61, [1, 0, 4, 4, 2, 1], 1125899940397056⟩,
  ⟨36, [1, 0, 4, 0], 2251799813685249⟩,
  ⟨61, [1, 0, 4, 2, 1], 17213423616⟩,
  ⟨67, [], 2251799813685249⟩,
  ⟨67, [4, 4, 0, 4, 4, 1, 0, 4, 4], 147573952589676412929⟩,
  ⟨69, [], 2251799813685249⟩,
  ⟨69, [4, 4, 0, 4, 4, 1, 0, 4, 4], 147573952589676412929⟩,
  ⟨67, [3, 2, 0, 3, 2, 1, 0, 4, 4], 146999743637186674944⟩,
  ⟨67, [4, 2, 0, 4, 2, 0], 576460752303423744⟩,
  ⟨67, [4, 2, 1, 0, 4, 2, 1], 576460752303423744⟩,
  ⟨67, [3, 2, 0, 4, 4, 1, 0, 3, 2], 146999743637186674944⟩,
  ⟨69, [4, 2, 1, 0, 4, 2, 1], 576460752303423744⟩,
  ⟨69, [3, 2, 0, 4, 4, 1, 0, 3, 2], 146999743637186674944⟩,
  ⟨67, [0, 4, 2, 1, 0, 4, 2], 576460752303423744⟩,
  ⟨67, [4, 4, 0, 3, 2, 1, 0, 3, 2], 146999743637186674944⟩,
  ⟨69, [0, 4, 2, 1, 0, 4, 2], 576460752303423744⟩,
  ⟨69, [4, 4, 0, 3, 2, 1, 0, 3, 2], 146999743637186674944⟩,
  ⟨69, [3, 2, 0, 3, 2, 1, 0, 4, 4], 146999743637186674944⟩,
  ⟨69, [4, 2, 0, 4, 2, 0], 576460752303423744⟩,
  ⟨36, [0, 4, 2, 1, 0, 2, 1, 0], 2251799813685249⟩,
  ⟨62, [0, 3, 2, 1, 0, 2, 0, 1, 0], 2251799813685249⟩,
  ⟨36, [1], 2251799813685249⟩,
  ⟨62, [], 2251799813685249⟩,
  ⟨87, [], 2251799813685249⟩,
  ⟨88, [], 2251799813685249⟩,
  ⟨89, [], 2251799813685249⟩,
  ⟨90, [], 2251799813685249⟩
]

private def coeff (data : OrbitData_B5) (i : ℕ) : F :=
  ((data.coeffs >>> (17 * i)) % 131072 : ℕ)

private def orbitCheck (i : ℕ) : Bool :=
  let d := orbitData[i]!
  let moved := gatePath d.path ∘ sampledSecondary measurementArray[i]!
  let target := sampledSecondary measurementArray[d.rep]!
  representatives.contains d.rep &&
    decide (∀ (b : Fin 2) (x : Fin 8),
      target b x = coeff d (2*b.val) * moved 0 x + coeff d (2*b.val+1) * moved 1 x)

private theorem cutChecked (checks : ∀ g b, gateBlock g b = true) (i : ℕ)
    (hi : i < measurements.length) (ho : orbitCheck i = true) :
    HermitianPauli measurementArray[i]!.cut.label ∧
      ¬ Covered (quadraticRays 3) (secondary measurementArray[i]!) 3 := by
  let d := orbitData[i]!
  let m := measurementArray[i]!
  let rep := measurementArray[d.rep]!
  let R := (gatePath d.path).comp (readVec point3)
  have hg (j : ℕ) (hj : j < measurements.length) : goodMeasurement measurementArray[j]! = true := by
    rw [getElem!_pos measurementArray j hj]
    exact List.all_eq_true.mp allMeasurementsGood _ (List.getElem_mem hj)
  have hh : HermitianPauli m.cut.label := by
    have hm := hg i hi
    simp only [goodMeasurement, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hm
    exact hm.1.1.1
  refine ⟨hh, ?_⟩
  dsimp only [orbitCheck] at ho
  obtain ⟨hmem, hspan⟩ := Bool.and_eq_true_iff.mp ho
  have hmem : d.rep ∈ representatives := List.contains_iff_mem.mp hmem
  have hrepLt : d.rep < measurements.length := by
    change d.rep < 91
    exact List.all_eq_true.mp (show representatives.all (fun j => j < 91) = true by decide)
      _ hmem |> of_decide_eq_true
  have hr := hg d.rep hrepLt
  simp only [goodMeasurement, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hr
  obtain ⟨⟨⟨_, hd⟩, h₀⟩, h₁⟩ := hr
  obtain ⟨entries, he, hf⟩ := checkedEntries d.rep (fiberChecked d.rep hmem)
  apply no_cover_checked R (secondary m) (sampledSecondary rep) ?_
    (quadraticRays 3) {w | atlasEntry w = true} rep.proj ?_
    (col_rank ![rep.row₀, rep.row₁] hd) (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩) entries he hf
  · intro b
    have hb : sampledSecondary rep b =
        coeff d (2*b.val) • (R (secondary m 0)) +
        coeff d (2*b.val+1) • (R (secondary m 1)) := by
      funext x
      exact of_decide_eq_true hspan b x
    rw [hb]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1))
  · intro u hu
    obtain ⟨w, hw, h⟩ := rep3 u hu
    obtain ⟨z, hz, a, ha, he'⟩ :=
      pathPreserves checks d.path (List.all_eq_true.mp codeAtlas_complete _ hw)
    exact ⟨z, hz, a, ha, by rw [LinearMap.comp_apply, h, he']⟩


private theorem gatesChecked (g : Fin 5) (b : Fin 39) : gateBlock g b = true := by
  fin_cases g <;> fin_cases b <;> decide +kernel

private theorem allOrbitsChecked (i : ℕ) (hi : i < measurements.length) : orbitCheck i = true := by
  change i < 91 at hi
  interval_cases i <;> decide +kernel

private theorem verifiedCharts0 : chartsPart0.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts1 : chartsPart1.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts2 : chartsPart2.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts3 : chartsPart3.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts4 : chartsPart4.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts5 : chartsPart5.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts6 : chartsPart6.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts7 : chartsPart7.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts8 : chartsPart8.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts9 : chartsPart9.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts10 : chartsPart10.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts11 : chartsPart11.all checkChartRow = true := by decide +kernel

private theorem chartPartsChecked : charts.all checkChartRow = true := by
  simp only [charts, List.all_append, verifiedCharts0 ,verifiedCharts1 ,verifiedCharts2 ,verifiedCharts3 ,verifiedCharts4 ,verifiedCharts5 ,verifiedCharts6 ,verifiedCharts7 ,verifiedCharts8 ,verifiedCharts9 ,verifiedCharts10 ,verifiedCharts11, Bool.and_self]

private def admittedCuts : Finset (Cut 3) :=
  (measurements.map Measurement_B5.cut).toFinset

private def support4 (u : Ket F 4) : Finset (Fin 16) :=
  Finset.univ.filter fun i => u (point4 i) ≠ 0

private theorem smallChart_support {u : Ket F 4} {co : List ℕ} {dim l c : ℕ}
    (hs : smallChart dim co = true)
    (he : sample u = (co.map (amplitude dim l c)).map decode) :
    (support4 u).card ≤ 2 := by
  have hlen : co.length = 16 := by
    have hh : (sample u).length = 16 := List.length_ofFn
    rw [he, List.length_map, List.length_map] at hh
    exact hh
  have hb (i : Fin 16) : i.val < co.length := by rw [hlen]; exact i.isLt
  let cs := (List.finRange 16).filter fun i => decide (co[i.val]'(hb i) < 16)
  let value (i : Fin 16) := co[i.val]'(hb i)
  have hvalues : (List.finRange 16).map value = co := by
    rw [List.finRange, List.map_ofFn]
    have he' : ∀ (n : ℕ) (hn : co.length = n),
        (List.ofFn fun i : Fin n => co[i.val]'(by rw [hn]; exact i.isLt)) = co := by
      intro n hn
      subst n
      exact List.ofFn_getElem
    exact he' 16 hlen
  have hh : cs.map value = co.filter (· < 16) := by
    rw [← hvalues]
    exact (List.filter_map (p := fun x : ℕ => decide (x < 16)) (f := value)).symm
  have hcs : cs.length ≤ 2 := by
    rw [← List.length_map (f := value), hh]
    exact of_decide_eq_true hs
  have hsub : support4 u ⊆ cs.toFinset := by
    intro i hi
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_finRange i, decide_eq_true ?_⟩
    by_contra! hn
    have hne := (Finset.mem_filter.mp hi).2
    apply hne
    rw [point4, ← read_sample u i, he]
    simp [hb i, amplitude, hn, decode]
  exact ((Finset.card_le_card hsub).trans (List.toFinset_card_le cs)).trans hcs

private theorem remaining_support (u : Ket F 4)
    (hu : u ∈ {u ∈ quadraticRays 4 | ∀ cut ∈ admittedCuts,
      O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u}) :
    (support4 u).card ≤ 2 := by
  obtain ⟨p, hp, co, hco, l, hl, c, hc, he⟩ := atlas_sample (by decide) u
    (O2M2.atlas_contains_quadratic_representatives u hu.1)
  have hmem : (p.length, co) ∈ chartUniverse4 :=
    List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem hco⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp allShapesChecked _ hmem) with hs | hs
  · exact smallChart_support hs he
  · obtain ⟨row, hr, hr'⟩ := List.mem_map.mp (List.contains_iff_mem.mp hs)
    have hd : row.dim = p.length := congrArg Prod.fst hr'
    have hco' : row.coords = co := congrArg Prod.snd hr'
    have hdim : row.dim < 5 := by
      have hb := (List.mem_sublists.mp hp).length_le
      rw [List.length_finRange] at hb
      omega
    have hsample : sample u = (row.coords.map (amplitude row.dim l c)).map decode := by
      rw [hd, hco']
      exact he
    have hlen : row.coords.length = 16 := by
      have hh : (sample u).length = 16 := List.length_ofFn
      rw [hsample, List.length_map, List.length_map] at hh
      exact hh
    have hl' : l < 4 ^ row.dim := hd.symm ▸ List.mem_range.mp hl
    have hc' : c < crossCount row.dim := hd.symm ▸ List.mem_range.mp hc
    obtain ⟨idx, hi, chk⟩ := checkChartRow_sound hdim hl' hc' hlen
      (List.all_eq_true.mp chartPartsChecked _ hr)
    obtain ⟨m, hm, hfix⟩ := checkAt_sound hdim hl' hc' hi chk hsample
    exact (hu.2 m.cut (List.mem_toFinset.mpr (List.mem_map_of_mem hm)) hfix).elim

private def columnSupport : Finset (Fin 16) := support4 (cols4 0) ∪ support4 (cols4 1)

private theorem columnSupport_card : columnSupport.card = 12 := by
  decide +kernel

private theorem noCoverRemaining :
    ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ admittedCuts,
      O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols4 4 := by
  classical
  rintro ⟨atoms, hcard, hpool, hspan⟩
  let total := atoms.biUnion support4
  have htotal : total.card ≤ 8 := by
    calc
      total.card ≤ ∑ u ∈ atoms, (support4 u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ atoms, 2 := Finset.sum_le_sum fun u hu => remaining_support u (hpool hu)
      _ ≤ 8 := by simp only [Finset.sum_const, smul_eq_mul]; omega
  have hsub : columnSupport ⊆ total := by
    intro i hi
    by_contra hn
    let eval : Ket F 4 →ₗ[F] F := LinearMap.proj (point4 i)
    have hker : Submodule.span F (↑atoms : Set (Ket F 4)) ≤ LinearMap.ker eval := by
      apply Submodule.span_le.mpr
      intro u hu
      by_contra hne
      exact hn (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
    have zero (b : Fin 2) : cols4 b (point4 i) = 0 := hker (hspan b)
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (Finset.mem_filter.mp hi).2 (zero 0)
    · exact (Finset.mem_filter.mp hi).2 (zero 1)
  have hh := Finset.card_le_card hsub
  rw [columnSupport_card] at hh
  omega

end O2M3

open O2M3

theorem O2M3.branch_5_certificate  :
    let cols := branchColumns (256 : F) (5 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4 := by
  refine ⟨admittedCuts, ?_, noCoverRemaining⟩
  intro cut hcut
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcut)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have h := cutChecked gatesChecked i hi (allOrbitsChecked i hi)
  rw [getElem!_pos measurementArray i hi] at h
  exact h
