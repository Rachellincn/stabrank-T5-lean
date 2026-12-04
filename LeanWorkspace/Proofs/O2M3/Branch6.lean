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
    {codes : List ℕ} {entries : List Row}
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

private theorem no_cover_checked {n : ℕ} (points : Fin 8 → Bits n) (cols : Fin 2 → Ket F n)
    (pool : Set (Ket F n)) (codes : List ℕ) (L : Vec 8 →ₗ[F] F × F)
    (hrep : ∀ u ∈ pool, ∃ w ∈ codes, readVec points u = ray w)
    (hcols : Module.finrank F (colSpan (readVec points ∘ cols)) = 2)
    (hker : ∀ b, L (readVec points (cols b)) = 0)
    (entries : List Row)
    (hentry : ∀ w ∈ codes, (direction (L (ray w)), w) ∈ entries)
    (hcheck : fiberCheck entries = true) : ¬ Covered pool cols 3 := by
  classical
  rintro ⟨atoms, hcard, hpool, hspan⟩
  let V := Submodule.span F (↑atoms : Set (Ket F n))
  let W := V.map (readVec points)
  let B := colSpan (readVec points ∘ cols)
  have hBW : B ≤ W := colSpan_le fun b => ⟨cols b, hspan b, rfl⟩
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
  have Wle (S : Submodule F (Vec 8)) (hS : ∀ u ∈ atoms, readVec points u ∈ S) : W ≤ S :=
    Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr hS)
  obtain ⟨⟨S₀, hS₀, hm₀⟩, hm⟩ := fiberCheck_sound hentry hcheck
  by_cases nz : ∃ u ∈ atoms, L (readVec points u) ≠ 0
  · obtain ⟨u, hu, hnu⟩ := nz
    obtain ⟨w, hw, he⟩ := hrep u (hpool hu)
    rw [he] at hnu
    obtain ⟨S, hS, hmem⟩ := hm w hw hnu
    have hWS : W ≤ S := Wle S fun a ha => by
      obtain ⟨w', hw', he'⟩ := hrep a (hpool ha)
      rw [he']
      apply hmem w' hw'
      by_cases hzero : L (ray w') = 0
      · exact Or.inl hzero
      · apply Or.inr
        have hin (a : Ket F n) (ha : a ∈ atoms) : readVec points a ∈ W :=
          ⟨a, Submodule.subset_span ha, rfl⟩
        exact (same (he' ▸ hin a ha) hzero).trans (same (he ▸ hin u hu) hnu).symm
    have hW : Module.finrank F W ≤ 2 := (Submodule.finrank_mono hWS).trans hS
    have hnon : 0 < Module.finrank F (LinearMap.range Q) := by
      by_contra! h
      have hbot : LinearMap.range Q = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hin : L (ray w) ∈ LinearMap.range Q :=
        ⟨⟨readVec points u, ⟨u, Submodule.subset_span hu, rfl⟩⟩, congrArg L he⟩
      exact hnu (by simpa [hbot] using hin)
    omega
  · push Not at nz
    have hWS : W ≤ S₀ := Wle S₀ fun u hu => by
      obtain ⟨w, hw, he⟩ := hrep u (hpool hu)
      rw [he]
      exact hm₀ w hw (he ▸ nz u hu)
    have hlow := Submodule.finrank_mono hBW
    have hhigh := (Submodule.finrank_mono hWS).trans hS₀
    change Module.finrank F B = 2 at hcols
    omega

private def cols4 : Fin 2 → Ket F 4 := branchColumns 256 (6 : Fin 9)

private structure Measurement_B6 where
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

private def Measurement_B6.cut (m : Measurement_B6) : Cut 3 :=
  ⟨((point m.shift.val, point m.mask.val), m.phase), m.pivot, point m.tail, m.offset⟩

private def secondary (m : Measurement_B6) : Fin 2 → Ket F 3 :=
  negativeBranch 256 m.cut ∘ cols4

private def sampledSecondary (m : Measurement_B6) : Fin 2 → Vec 8 :=
  readVec point3 ∘ secondary m

private def Measurement_B6.proj (m : Measurement_B6) : Vec 8 →ₗ[F] F × F :=
  moments (m.firstWeights, m.secondWeights)

private def goodMeasurement (m : Measurement_B6) : Bool :=
  (m.phase.val % 2 == (point (n := 4) m.shift.val ⬝ᵥ point m.mask.val).val) &&
  (sampledSecondary m 0 m.row₀ * sampledSecondary m 1 m.row₁ !=
    sampledSecondary m 0 m.row₁ * sampledSecondary m 1 m.row₀) &&
  (m.proj (sampledSecondary m 0) == 0) && (m.proj (sampledSecondary m 1) == 0)

private theorem goodMeasurement_sound {m : Measurement_B6}
    (hm : goodMeasurement m = true) (entries : List Row)
    (he : ∀ w ∈ codes3, (direction (m.proj (ray w)), w) ∈ entries)
    (hf : fiberCheck entries = true) :
    HermitianPauli m.cut.label ∧ ¬ Covered (quadraticRays 3) (secondary m) 3 := by
  simp only [goodMeasurement, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hm
  obtain ⟨⟨⟨hh, hd⟩, h₀⟩, h₁⟩ := hm
  exact ⟨hh, no_cover_checked _ _ _ _ _ rep3
    (col_rank ![m.row₀, m.row₁] hd) (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩) entries he hf⟩

private structure Chart_B6 where
  dim : ℕ
  coords : List ℕ
  coordWord : ℕ
  witnesses : Array ℕ
  deriving Inhabited

-- BEGIN GENERATED measurements
private def measurements : List Measurement_B6 := [
  ⟨0, 5, 0, 0, 2, 1, 0, 2, 0x4a22056f9d972c60f61a42ecc5fdaa24e0, 0x78d592180471296dc0ca0276553cdab1d0⟩,
  ⟨0, 5, 2, 0, 2, 0, 0, 1, 0x3219039c6a5458fe72450178d86a8ab89, 0x467934a0510ae2d26180106b4503f4029d⟩,
  ⟨0, 6, 0, 1, 2, 1, 0, 2, 0x79babee49b6a4a9c722d8b2005f9128084, 0x2d9e8d6080c12dafb53062ccfd0222ac81⟩,
  ⟨0, 6, 2, 1, 2, 0, 0, 1, 0x7c089df65f1ec84154238acde0a58cd4b3, 0x77759a7793facc8a858df9ddb503ac6568⟩,
  ⟨0, 7, 2, 0, 3, 0, 0, 1, 0x1292aa734bf1e4e8d6afa2e56084947ad7, 0x3567b167097aa9ee43edba47fd480aacef⟩,
  ⟨0, 9, 0, 0, 4, 1, 0, 2, 0x6e6a0c114110610d07f28a9285e144cf8e, 0x4e291baa177c831424068ada38b62ccc94⟩,
  ⟨0, 9, 2, 0, 4, 0, 0, 1, 0x7d5188ee173d83a631d1e9c094a9dac6e5, 0x5591b0ac18dee88ad2e9cbe85db87cb62b⟩,
  ⟨0, 10, 2, 1, 4, 0, 0, 1, 0x2f3e1d7011b14554235759f81486c4112f, 0x33928147ce75085551dcfbf931a82e3508⟩,
  ⟨0, 11, 2, 0, 5, 0, 0, 1, 0x21b6ab829fb283e251737b9bc942c05273, 0x709d262c96386caa759a8384c5682491ff⟩,
  ⟨3, 0, 2, 0, 0, 0, 0, 1, 0x651da3fb038946fe23e660bf85147cbe8c, 0x7ccd9f76c903e4af371422e98cc82ac1bb⟩,
  ⟨3, 1, 1, 0, 0, 0, 0, 1, 0x7251663d2d282d67528d201a963f6b572, 0x7e7425984209640d0191d998b10d966f09⟩,
  ⟨3, 1, 3, 0, 0, 0, 0, 1, 0x6c4b9ac6103909f0445352814de54e4a8d, 0x3d613a391bc6434172ee38ca3ce7ee4a7b⟩,
  ⟨3, 4, 0, 0, 0, 0, 0, 2, 0x18f53116cb9fe2177353e96c9cef1cb242, 0x26b68e404a7ccca7830852f45c7ef2906c⟩,
  ⟨3, 4, 2, 0, 0, 0, 0, 1, 0x1f621e4f1e1a87e347f162c8d8d164c2e3, 0x6ef8a91b95336de1e46fc815cd724a17a2⟩,
  ⟨3, 6, 1, 0, 0, 0, 0, 1, 0x5b36b71b070620cfe4ddab94dc81c8b75e, 0x7ac2b2df8d10a6c07188c14dac8da49f1f⟩,
  ⟨3, 6, 3, 0, 0, 0, 0, 1, 0x1ad083250233492e901b33af2519f2d948, 0x2638b8f2d740817823e7f9fb295f2cd501⟩,
  ⟨3, 7, 0, 0, 0, 0, 0, 1, 0x4b5ab6a8880fc41324d249df103b305daf, 0x647dafe8175f4203b0bcfa804834e63ef8⟩,
  ⟨3, 11, 0, 0, 0, 0, 0, 1, 0x2dbb9298d8e7c543a543d8e60dbb607886, 0x53f316a3146bc6df110188ca6c09b049dd⟩,
  ⟨3, 11, 2, 0, 0, 0, 0, 2, 0x6aa14e3423a094b90a1995c94e3d4cab6, 0x64ffb99107f70fdf5091b0af393d122245⟩,
  ⟨3, 12, 0, 0, 0, 0, 0, 2, 0x64549a6f5529ab77d3a2a90ae1d93e4b64, 0x3dd6a3b31d3dc286f3523b1649201af23a⟩,
  ⟨3, 12, 2, 0, 0, 0, 0, 1, 0x28168c349db40a46f30dc39ec4b79cbe62, 0x6c130c4fd361427b92559338f09f2e00f8⟩,
  ⟨5, 8, 0, 0, 0, 0, 0, 1, 0x1e3b9e63d204c93b63df19298825c00960, 0x19a2aa946f6c46644f53127f8806eb289⟩,
  ⟨5, 8, 2, 0, 0, 0, 0, 1, 0x367598b41677c838d1f8a0dac528824e7c, 0x6138bc0dc20b8361f662a87b797fac6668⟩,
  ⟨5, 11, 1, 0, 0, 0, 0, 1, 0xf828fd2d805a29816c4c054e585d825ba, 0x34584081ef904bcc61fa94fc001d62950⟩,
  ⟨5, 11, 3, 0, 0, 0, 0, 1, 0x6988b44954ee244fe0cc084444ba60dc10, 0x6ddd93a2c542226a049320ee00e410eecc⟩,
  ⟨5, 12, 1, 0, 0, 0, 0, 1, 0x396503b31012c8827185aaab0d22b8f791, 0xda70ae81043cd25d37d439ee8b1caa46a⟩,
  ⟨5, 12, 3, 0, 0, 0, 0, 1, 0x7f4189a3d443e43f06eb3a05d4c76c86e2, 0x45ae2493dc338839f5350b366982005340⟩,
  ⟨5, 15, 0, 0, 0, 0, 0, 1, 0x4007bf8a880ae6d9978bf1fc2012d8bf42, 0x5405abfe42ea6b04f0cd09b40c8ee6ba03⟩,
  ⟨5, 15, 2, 0, 0, 0, 0, 1, 0x5c7a926583cc017e75d6eaa1107158a587, 0x7ad23e741297a30ca652eb7220d132c436⟩,
  ⟨6, 0, 0, 1, 0, 0, 0, 1, 0x7b01bae75b322eb715457b7dac8c9af02f, 0x518271109d5a1e5d065da19ecb71898d4⟩,
  ⟨6, 0, 2, 1, 0, 0, 0, 1, 0x2ee78e09078983d5c471335479e1e8d7a6, 0x6a712c4a866ec36e72fdf39e2d524a4ec9⟩,
  ⟨6, 2, 1, 1, 0, 0, 0, 1, 0x1d3c2d069232838ae6c2faa379dc7e82a1, 0x3c762cfb1209a4e7857b48e884bec4a930⟩,
  ⟨6, 4, 1, 1, 0, 0, 0, 1, 0x6e340e5555a624c3510890eca5782ab532, 0x67d31fff8dd104dd70d78a8f49208a9685⟩,
  ⟨6, 4, 3, 1, 0, 0, 0, 1, 0x3ab4a54d584b2d5a923972dc711710abe5, 0x3baf271bcfd8a7fcf25f1b2eb5c10a4cf1⟩,
  ⟨6, 6, 0, 1, 0, 0, 0, 1, 0x28f427fb85d9419a87da5aa695e6a8c432, 0x25089b30ce9eb31530500bb841ce4eb46⟩,
  ⟨6, 8, 0, 1, 0, 0, 0, 1, 0x494a9c31cb30a6e3c4b5ab1799f68ca7cf, 0x5fc7ace4cc95a98ce2507a10ed1f2e9f48⟩,
  ⟨6, 8, 2, 1, 0, 0, 0, 1, 0x2b1b18ce49532d25844bb06f548af0217d, 0x439a3bdf55b1a7f242b792d2a1c4962f65⟩,
  ⟨6, 12, 1, 1, 0, 0, 0, 1, 0x4db30346c29ae93be1463b70f5b6306b35, 0x188e0ce69fd10567174aa334747a7aa267⟩,
  ⟨6, 12, 3, 1, 0, 0, 0, 1, 0x59fb2ba95084558522cebee8826a60fca, 0x1d27915293184be472e430a23445f45ab5⟩,
  ⟨8, 2, 0, 3, 0, 0, 0, 1, 0x3497b8cb4b9ea08e13bab14495e778f38e, 0x40329d36531f2b62c0c790cae047f81b3f⟩,
  ⟨8, 2, 2, 3, 0, 0, 0, 1, 0x7856ab65d93d0e0363aa0944b467b0c2b6, 0x537081de5f884b29a7620aa3e4c8909eb3⟩,
  ⟨8, 5, 0, 3, 0, 0, 0, 2, 0x5f8fa4b1d8548f72c6cd1a775993deaafa, 0x347130e9571946d651157b614d01d60491⟩,
  ⟨8, 5, 2, 3, 0, 0, 0, 1, 0x652a2bf38847c0ab668c83d3a92f8692d0, 0x34869d580ab2a86582cc0a14f5842a26bb⟩,
  ⟨8, 9, 1, 3, 0, 0, 0, 1, 0x1437277513f7e20570bcbaada112d4f199, 0x715f987151ef83f21329789558f41a55bc⟩,
  ⟨8, 9, 3, 3, 0, 0, 0, 2, 0x3453e08082e2dc0a6afe1870074300e8e, 0x613e3d1e5da06738511602c151929e00d7⟩,
  ⟨8, 15, 1, 3, 0, 0, 0, 1, 0x72d86bd0defeb34f6d9b2a869a19ada53, 0x3735969f9f6769dca76d3a05e5ed26fd68⟩,
  ⟨8, 15, 3, 3, 0, 0, 0, 3, 0x7e77b5f08b0ce1b815fc008a4c71bec735, 0x63c80a1751168fe056e03917d575144b32⟩,
  ⟨11, 0, 0, 0, 0, 0, 0, 1, 0x5b8b94e144f04a646607232a14e8120ec7, 0x5c288ef01df2ca745fe0805c447106275⟩,
  ⟨11, 0, 2, 0, 0, 0, 0, 1, 0x5b9c9deb4a3c8e66e0c8729315d70a9771, 0x42c69acb5e5da9c3f396a91c85ddc4606f⟩,
  ⟨11, 2, 1, 0, 0, 0, 0, 1, 0x78d2044c59620ab367e18901dcf4983b77, 0x6565b7b39162eef0f4ebd886c5f6566276⟩,
  ⟨11, 2, 3, 0, 0, 0, 0, 1, 0x452226ab5870a4a330f300e39dbba23fe6, 0x22307ebc91945e041c80026304614b655⟩,
  ⟨11, 7, 0, 0, 0, 0, 0, 1, 0x3ad9a39038c8bc0c7337119f9b4a8a87c, 0x639214421b91e4be03ba03394948c05401⟩,
  ⟨11, 7, 2, 0, 0, 0, 0, 1, 0xd7e3028dc5ecd4b4720b1e905a81870df, 0x6beb72e58c80013d4a0e91aac257291d5⟩,
  ⟨11, 11, 1, 0, 0, 0, 0, 1, 0x5ea1993309bfae8e1149d1e1dc7daadaa0, 0x6220b88597de25a2b1167a6d109188c5ca⟩,
  ⟨11, 11, 3, 0, 0, 0, 0, 1, 0x2a32b1039c4002e2e6d0aa699843146cee, 0x73b733b045f7c278b01452de18bac0972e⟩,
  ⟨11, 12, 3, 0, 0, 0, 0, 1, 0x24da8b7fcab1e20811dc9a09a1f4a0c398, 0x17818091dc44c6aa0454eb2860b47607f7⟩,
  ⟨13, 8, 1, 0, 0, 0, 0, 1, 0x6b3e09965d71e10b320ff377498498a927, 0x5f7da2f30358410f159998403d2e8044bc⟩,
  ⟨13, 8, 3, 0, 0, 0, 0, 1, 0x17601381c52a626740f95305a52d748359, 0x45c3a9810ec3e6ed80dbb36549f3d0e2c4⟩,
  ⟨13, 11, 0, 0, 0, 0, 0, 1, 0x52fa29a44b71eb6384e35296c544a8fbc5, 0x4ad622db8d4b668c417592f67123ce72f7⟩,
  ⟨13, 11, 2, 0, 0, 0, 1, 2, 0x303e851281d2aaed6592235680747cd328, 0x7d9a166c57a2848b912a1baa2da49035ad⟩,
  ⟨13, 12, 0, 0, 0, 0, 0, 1, 0x6ab1a161858dcd3c0538d1691da0709c50, 0x46871493456a0153f5ea90dc317cf078b0⟩,
  ⟨13, 12, 2, 0, 0, 0, 1, 3, 0xb824765bf182b3d6b17831b4562a866d, 0x55df064fd483266cc36b6002099470d38b⟩,
  ⟨13, 15, 1, 0, 0, 0, 0, 1, 0x281da238d49be504851c28e5e9ccae05fc, 0x53df3743c4c1264e51657ad0882b6863da⟩,
  ⟨13, 15, 3, 0, 0, 0, 0, 1, 0x4dfb9b3d97e00b9564a7a30f99a458c766, 0xcb8a6858d81a73595c1f932c874f64c7a⟩,
  ⟨14, 1, 0, 1, 0, 0, 0, 1, 0x49532ecd1a90a50334ecda26d0d290a76f, 0x1dd5089bc4c887e42090813f519192d21e⟩,
  ⟨14, 1, 2, 1, 0, 0, 1, 2, 0x65c81e9994ace15c74ec992eb83e509b69, 0x22ddb3805a5f6fbb532593fd557242297f⟩,
  ⟨14, 2, 1, 1, 0, 0, 0, 1, 0xeacb5b28b42220c75693172a4bed45d8c, 0x41f31e2d94c16a3dd3d8e169a59112c16a⟩,
  ⟨14, 2, 3, 1, 0, 0, 0, 1, 0x7d74994318b5c76ac280d1b37cb8f8edea, 0x7636ab5151384b82b580e9cb944b646539⟩,
  ⟨14, 5, 1, 1, 0, 0, 0, 1, 0x103f2a574abe4b7350127812d1b51a4a7b, 0x99c1a64c3458ccf954659ad19f48c3067⟩,
  ⟨14, 5, 3, 1, 0, 0, 0, 1, 0x19b31dd1d5ceee6651cb18ca95f4723761, 0x52d42fed93f6c37595c648a80819a28f10⟩,
  ⟨14, 6, 0, 1, 0, 0, 0, 1, 0x4edc957886092f5151374b645c3d84352e, 0x3fba3dae9558c8194624f39d54f426a4c7⟩,
  ⟨14, 6, 2, 1, 0, 0, 1, 3, 0x402c3fd316bee5179137a0118dbc30f929, 0x619a29634f49a5a5b2a0c3a48c2504a444⟩
]

private def packedPaulis : ℕ := 0x8600c21449e6a682ca34cbee0408e29641c6248aeab6c3cec50cd25745f6e58eda77c7fe4704f2d54dd66786faf5cfde450cf2554df6658efa75cffec704d2d745d6e786daf7c7de0600e21641e62682ea36c3ee8408c29449c6a48acab4cbcec934315b7d156bbe19f9f73d4b3c11d97535e9b6397bff1d8a382118710528b209bafb2d0830019a7925aaba2938f30d0a38011a7905a8b229b8f32d8830219871252aba093afb0d493411597515ebbe39fbff3dcb3c31db7d3569b61979f71dd35db741149371d79fe39ebb535d97431c93f1d7bfe196bbd155b7c114b373df9f639e9b1259878010a332db8fa092ab9051a7021883b0d3af229a8b515db7411cb371dfbf619ebbd35597c31493f3d79fe3969b9259a78218a3b2dbafa29aab10518700108330d38f20928bdd65744f2c507fef5ceda6785f6d54cd2470fde77c6fae58dd6d54cd2c507fe77c6fa6785f65744f2470fdef5cedae589c69440e2060bceb4c2ea2681e61648c28403ee36cacaa481c69640c28603ceb6c2caa689e61448e2040bee34caea248e78efa75c7de4504d2d74df66586daf7cffec70cf25545d62482ca34c3ce8608e29649e6a68aeab6cbee0400c21441c6248aeab6c3ce0408e29641c66586daf7cffe4504d2d74df6e78efa75c7dec70cf25545d6e786daf7c7dec704d2d745d6a68aeab6cbee8608e29649e62482ca34c3ce0400c21441c6a8b2293afb0d0a38019871252aba09b8f32d8830211a7905ebbe3979f71d493411db7d3569b619fbff3dcb3c315975156bbe197bff1dc93431d97535e9b639f9f73d4b3c115b7d1528b20938f30d8a38219a7925aaba29bafb2d083001187105b2dbaf20928b1051878218a330d38fa29aab9259a700108332db8f229a8b9051a78010a3b0d3afa092ab125987021883b0d3af229a8b9051a7021883f3d79f619ebbd35597411cb371dfbfe3969b515db7c3149330d38fa29aab1051878218a3b2dbaf20928b9259a700108373d7bf6396bb5355b74314b3f1df9fe19e9bd15d97c11c93b2dbafa29aab9259a78218a33eeb4c2eaa489c61648c2060bee34caea2481c69640c2860bceb4cacaa481e61640e20603ee36c2ea2689c69448c28403eeb4caca2681e69448c2060bee34c2caa689e61440c28603ceb6caea2481c69648e2040bceb4c2ea2689c69440e20603ee36cacaa481e61648c2840

private def chartsPart0 : List Chart_B6 := [
  ⟨2, [0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842108421018820, #[0x184850f124058e1c2c90c1e28809124058e184850f1e288091c2c90c]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x842108421018a1084020, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], 0x8421018a108421084020, #[0x5ed1ab260cdb3162d9a2f64d59b060cdb315ed1ab264d59b062d9a2f]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], 0x18a10842108421084020, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 2, 16, 16, 1, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842101c03080a00, #[0x0]⟩,
  ⟨2, [0, 16, 16, 3, 16, 1, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x8421084210808301c200, #[0x203451612305952e2c6903028609123059620345152e28609302c690]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a108403084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], 0x80a101c2108403084200, #[0x5e5cb326060ab1625cb2f6460ab0605cb315e60ab2645cb306260aaf]⟩,
  ⟨2, [0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16], 0x842101c0308421080a00, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3], 0x1c2108403080a1084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16], 0x8421080830842101c200, #[0x185050f124058e1c2ca0c1e28809124058e185050f1e288091c2ca0c]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16], 0x80a10840301c21084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 3], 0x1c030842108421080a00, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 1, 16, 16], 0x840301c21080a1084200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16, 1, 16, 16], 0x8403080a101c21084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 2, 16], 0x8083084210842101c200, #[0x203453b12305ba702c690722860912305bb203453a7028609722c690]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842101882084210, #[0x1a4050e124458f1e2c80d1c28889124458f1a4050e1c288891e2c80d]⟩,
  ⟨2, [16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842108402018a10, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], 0x18a10842108402084210, #[0x5ecdab260d1b3162d99af64d5a3060d1b315ecdab264d5a3062d99af]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], 0x8421018a108402084210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩
]

private def chartsPart1 : List Chart_B6 := [
  ⟨2, [16, 1, 16, 3, 0, 16, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x842108421080a001c030, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 1, 2, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842101c20080830, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], 0x80a101c2108420084030, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a108420084030, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3], 0x1c0308421080a0084210, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16], 0x840301c2108420080a10, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16], 0x80830842101c20084210, #[0x1a4050e125058f1e2c80d1c28a09125058f1a4050e1c28a091e2c80d]⟩,
  ⟨2, [16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16], 0x8403080a10842001c210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 2, 16, 16, 1, 16, 3, 16, 16, 16, 16], 0x842101c03080a0084210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 2, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3], 0x1c210840308420080a10, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 3, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16], 0x80a1084030842001c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 3, 16, 1, 2, 16, 16, 16, 16, 16], 0x84210808301c20084210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16], 0x84210188208421084210, #[0x184450f124058e1c2c88c1e28809124058e184450f1e288091c2c88c]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3], 0x18a10840208421084210, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16], 0x84210840208421018a10, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16], 0x842108402018a1084210, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 2, 16, 16, 1, 16, 3], 0x1c03080a008421084210, #[0x0]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 1, 2, 16], 0x808301c2008421084210, #[0x20345151230596302c6902e286091230595203451630286092e2c690]⟩,
  ⟨2, [16, 16, 2, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 1, 16, 16], 0x84030842001c21080a10, #[0x0]⟩,
  ⟨2, [16, 16, 16, 3, 16, 16, 2, 16, 0, 16, 16, 16, 16, 1, 16, 16], 0x840308420080a101c210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩
]

private def chartsPart2 : List Chart_B6 := [
  ⟨2, [16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16], 0x8421080a00842101c030, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16], 0x80a10842001c21084030, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16], 0x842101c2008421080830, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3], 0x1c2108420080a1084030, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 16, 3, 0, 16, 2, 16, 16, 16, 16, 16], 0x8421080a001c03084210, #[0x0]⟩,
  ⟨2, [16, 16, 16, 3, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16], 0x80a1084200840301c210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 2, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], 0x1c210842008403080a10, #[0x0]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 2, 16, 0, 16, 16, 3, 16, 16, 16, 16], 0x842101c2008083084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3], 0x18820842108421084210, #[0x1a4050e124858f1e2c80d1c28909124858f1a4050e1c289091e2c80d]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16], 0x8402018a108421084210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16], 0x840208421018a1084210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16], 0x84020842108421018a10, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 3, 0, 16, 2, 16], 0x80a001c0308421084210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 2, 16, 0, 16, 16, 3], 0x1c200808308421084210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 3, 16, 16, 2, 16, 16, 1, 16, 16, 0, 16, 16, 16], 0x842008403080a101c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 2, 16, 16, 16, 16, 3, 16, 1, 16, 16, 0, 16, 16, 16], 0x84200840301c21080a10, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16], 0x80a00842101c03084210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16], 0x8420080a10840301c210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3], 0x1c200842108083084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16], 0x842001c2108403080a10, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩
]

private def chartsPart3 : List Chart_B6 := [
  ⟨2, [16, 1, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 2, 16], 0x80a0084210842101c030, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 0, 16, 16, 16], 0x8420080a101c21084030, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 0, 16, 16, 16], 0x842001c21080a1084030, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 1, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 3], 0x1c200842108421080830, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842108406284020, #[0x2a70b9a2c6cc193260e15345cd962c6cc192a70b9a345cd963260e15]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x842108421018a1084020, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], 0x84062842108421084020, #[0x78edf397ae9fb870fddbc72f9d3d7ae9fb878edf3972f9d3d70fddbc]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], 0x18a10842108421084020, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842101c2020c200, #[0x1c286891e2c6111c286891e2c6111c286891e2c6111c286891e2c611]⟩,
  ⟨2, [0, 16, 16, 1, 16, 3, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x8421084210808700c200, #[0x2a286892c2c6102e28689302c6102c286892a2c61030286892e2c610]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c20284210842100c200, #[0x1c286891e2c6131c286891e2c6131c286891e2c6131c286891e2c613]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], 0x8087084210842100c200, #[0x7428689762c6107028689722c6107628689742c6107228689702c610]⟩,
  ⟨2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16], 0x84070840308420284200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3], 0x1c2108403080a1084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16], 0x84202840308407084200, #[0x3658c983854d172e68b1b3064a9c3854d173658c983064a9c2e68b1b]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16], 0x80a10840301c21084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3], 0x1c2100c2108420284200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 3, 16, 16], 0x840700c21080a1084200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 2, 16, 16, 16], 0x842020c2101c21084200, #[0x6ac5a306cc99af6ac5a306cc99af6ac5a306cc99af6ac5a306cc99af]⟩,
  ⟨2, [0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16], 0x80a100c2108407084200, #[0x6258bb06454c2f6260b30645caaf6254c306458baf625cab06460b2f]⟩
]

private def chartsPart4 : List Chart_B6 := [
  ⟨2, [16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x842108421018a1008210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842108406208210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], 0x18a10842108421008210, #[0x78e9fb97aedf3870f9d3c72fddbd7aedf3878e9fb972fddbd70f9d3c]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], 0x84062842108421008210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 1, 0, 16, 16, 3, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842108087080030, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 1, 0, 16, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842101c20280030, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], 0x80870842108421080030, #[0x1e286891c2c6131e286891c2c6131e286891c2c6131e286891c2c613]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c202842108421080030, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3], 0x1c2100c21080a1080210, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16], 0x840700c2108420280210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16], 0x80a100c2101c21080210, #[0x3858c973654d183068b1c2e64a9b3654d183858c972e64a9b3068b1c]⟩,
  ⟨2, [16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16], 0x842020c2108407080210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 3, 16, 16], 0x840708403080a1080210, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [16, 16, 0, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3], 0x1c210840308420280210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 0, 16, 16, 3, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16], 0x80a10840308407080210, #[0x6cc99b06ac5a2f6cc99b06ac5a2f6cc99b06ac5a2f6cc99b06ac5a2f]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 3, 16, 1, 16, 16, 2, 16, 16, 16], 0x84202840301c21080210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16], 0x84062840208421084210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3], 0x18a10840208421084210, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16], 0x84210840208406284210, #[0x7ae9fb878edf3972f9d3d70fddbc78edf397ae9fb870fddbc72f9d3d]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16], 0x842108402018a1084210, #[0x4081020408102040810204081020408102040810204081020408102]⟩
]

private def chartsPart5 : List Chart_B6 := [
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3], 0x1c2020c2008421084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 3, 2, 16], 0x808700c2008421084210, #[0x2c286892a2c61030286892e2c6102a286892c2c6102e28689302c610]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 16, 3, 0, 16, 16, 1, 16, 16, 16, 16], 0x842100c2001c20284210, #[0x1c286891e2c6141c286891e2c6141c286891e2c6141c286891e2c614]⟩,
  ⟨2, [16, 16, 16, 16, 16, 3, 2, 16, 0, 16, 16, 1, 16, 16, 16, 16], 0x842100c2008087084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16], 0x84202842008407084030, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16], 0x80a10842001c21084030, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16], 0x84070842008420284030, #[0x3854d173658c983064a9c2e68b1b3658c983854d172e68b1b3064a9c]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3], 0x1c2108420080a1084030, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 16, 3, 0, 16, 16, 16, 2, 16, 16, 16], 0x84202842001c2100c210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 16, 1, 16, 3, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16], 0x80a1084200840700c210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 16, 1, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], 0x1c21084200842020c210, #[0x6cc5a306ac99af6cc5a306ac99af6cc5a306ac99af6cc5a306ac99af]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 2, 16, 0, 16, 16, 16, 16, 3, 16, 16], 0x840708420080a100c210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3], 0x18a10082108421084210, #[0x2c70b992a6cc1a3460e16325cd952a6cc1a2c70b99325cd953460e16]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16], 0x84062082108421084210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16], 0x842100821018a1084210, #[0x7aedf3878e9fb972fddbd70f9d3c78e9fb97aedf3870f9d3c72fddbd]⟩,
  ⟨2, [16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16], 0x84210082108406284210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 3, 2, 16], 0x80870800308421084210, #[0x1e286891c2c6111e286891c2c6111e286891c2c6111e286891c2c611]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 2, 16, 16, 3], 0x1c202800308421084210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 16, 16, 3, 2, 16, 16, 1, 0, 16, 16, 16, 16, 16], 0x84210800308087084210, #[0x1e286891c2c6141e286891c2c6141e286891c2c6141e286891c2c614]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 16, 3, 16, 1, 0, 16, 16, 16, 16, 16], 0x84210800301c20284210, #[0x8102040810204081020408102040810204081020408102040810204]⟩
]

private def chartsPart6 : List Chart_B6 := [
  ⟨2, [16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16], 0x80a10802101c2100c210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16], 0x8420280210840700c210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3], 0x1c2108021080a100c210, #[0x3654d183858c972e64a9b3068b1c3858c973654d183068b1c2e64a9b]⟩,
  ⟨2, [16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16], 0x8407080210842020c210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 1, 16, 16, 16, 3, 16, 16, 16, 16, 0, 16, 16, 16, 2, 16], 0x80a10802108407084030, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 0, 16, 2, 16, 16, 16], 0x84202802101c21084030, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 0, 16, 16, 3, 16, 16], 0x840708021080a1084030, #[0x6ac99b06cc5a2f6ac99b06cc5a2f6ac99b06cc5a2f6ac99b06cc5a2f]⟩,
  ⟨2, [16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3], 0x1c210802108420284030, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16], 0x84210840628421084020, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], 0x8421018a108421084020, #[0x5ed1ab260cdb3162d9a2f64d59b060cdb315ed1ab264d59b062d9a2f]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], 0x84062842108421084020, #[0x78edf397ae9fb870fddbc72f9d3d7ae9fb878edf3972f9d3d70fddbc]⟩,
  ⟨2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], 0x18a10842108421084020, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], 0x842101c202842100c200, #[0x5628909562c88c5028909502c88c5828909582c88c4e289094e2c88c]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16, 16, 16], 0x8421080870842100c200, #[0x1c28a091e2c80c1c28a091e2c80c1c28a091e2c80c1c28a091e2c80c]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c20284210842100c200, #[0x1c286891e2c6131c286891e2c6131c286891e2c6131c286891e2c613]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], 0x8087084210842100c200, #[0x7428689762c6107028689722c6107628689742c6107228689702c610]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], 0x84070842028403084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a108403084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16, 16, 16], 0x84202840708403084200, #[0x2e64b1c3068a9b2e64b1c3068a9b2e64b1c3068a9b2e64b1c3068a9b]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], 0x80a101c2108403084200, #[0x5e5cb326060ab1625cb2f6460ab0605cb315e60ab2645cb306260aaf]⟩
]

private def chartsPart7 : List Chart_B6 := [
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842020c21084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16], 0x8407080a100c21084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 2, 16, 16, 16], 0x842021c2100c21084200, #[0x5ed18b660cd9356ac9a2f6cc59b060cd9355ed18b66cc59b06ac9a2f]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 2, 16], 0x80a10840700c21084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], 0x8421018a108421008210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16], 0x84210840628421008210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], 0x18a10842108421008210, #[0x78e9fb97aedf3870f9d3c72fddbd7aedf3878e9fb972fddbd70f9d3c]⟩,
  ⟨2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], 0x84062842108421008210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16, 16, 16], 0x84210808708421080030, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], 0x842101c2028421080030, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], 0x80870842108421080030, #[0x1e286891c2c6131e286891c2c6131e286891c2c6131e286891c2c613]⟩,
  ⟨2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c202842108421080030, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a100c21080210, #[0x0]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 3, 16, 16], 0x84070842020c21080210, #[0x0]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16], 0x80a101c2100c21080210, #[0x3064b1b2e68a9c3064b1b2e68a9c3064b1b2e68a9c3064b1b2e68a9c]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 3, 16, 16, 2, 16, 16, 16], 0x84202840700c21080210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], 0x8407080a108403080210, #[0x0]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842028403080210, #[0x0]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 3, 16, 16, 16, 16, 2, 16], 0x80a10840708403080210, #[0x5ecd93560d18b66cc59af6ac9a3060d18b65ecd9356ac9a306cc59af]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], 0x842021c2108403080210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩
]

private def chartsPart8 : List Chart_B6 := [
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], 0x84062842108402084210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], 0x18a10842108402084210, #[0x5ecdab260d1b3162d99af64d5a3060d1b315ecdab264d5a3062d99af]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16], 0x84210840628402084210, #[0x7aedfb978e9f3870f9dbd72fdd3c78e9f387aedfb972fdd3c70f9dbd]⟩,
  ⟨2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], 0x8421018a108402084210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c202842100c20084210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16], 0x80870842100c20084210, #[0x1e288091c2ca0d1e288091c2ca0d1e288091c2ca0d1e288091c2ca0d]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16], 0x842101c2020c20084210, #[0x1e286091c2c6941e286091c2c6941e286091c2c6941e286091c2c694]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 3, 2, 16, 16, 16, 16, 16], 0x84210808700c20084210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16, 16], 0x84202840708420084030, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], 0x80a101c2108420084030, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], 0x84070842028420084030, #[0x2e68b1b3064a9c2e68b1b3064a9c2e68b1b3064a9c2e68b1b3064a9c]⟩,
  ⟨2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a108420084030, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], 0x842021c210842000c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 2, 16], 0x80a1084070842000c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c21084202842000c210, #[0x5ecd8b660d19356ac99af6cc5a3060d19355ecd8b66cc5a306ac99af]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], 0x8407080a10842000c210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3], 0x18a10842100821084210, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16], 0x84062842100821084210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16], 0x8421018a100821084210, #[0x7ae9f3978edfb870fdd3d72f9dbc78edfb87ae9f3972f9dbc70fdd3d]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16], 0x84210840620821084210, #[0x4081020408102040810204081020408102040810204081020408102]⟩
]

private def chartsPart9 : List Chart_B6 := [
  ⟨2, [16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16], 0x80870842108003084210, #[0x5628889562c90d4e288894e2c90d5828889582c90d5028889502c90d]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c202842108003084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 0, 16, 16, 3, 2, 16, 16, 16, 16, 16], 0x84210808708003084210, #[0x1c286091e2c6941c286091e2c6941c286091e2c6941c286091e2c694]⟩,
  ⟨2, [16, 16, 16, 16, 16, 1, 0, 16, 2, 16, 16, 3, 16, 16, 16, 16], 0x842101c2028003084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16], 0x80a101c210802100c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 0, 16, 16, 3, 16, 16, 2, 16, 16, 16], 0x8420284070802100c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a10802100c210, #[0x3068b1c2e64a9b3068b1c2e64a9b3068b1c2e64a9b3068b1c2e64a9b]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 0, 16, 2, 16, 16, 16, 16, 3, 16, 16], 0x8407084202802100c210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 2, 16], 0x80a10840708021084030, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3, 2, 16, 16, 16], 0x842021c2108021084030, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 2, 16, 16, 3, 16, 16], 0x8407080a108021084030, #[0x5ed193560cd8b66cc5a2f6ac99b060cd8b65ed19356ac99b06cc5a2f]⟩,
  ⟨2, [16, 1, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842028021084030, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x842108421080e0280600, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842101c05080600, #[0x0]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], 0x80e02842108421080600, #[0x811e145831a1c4890e3c08b0a341831a1c4811e1458b0a341890e3c0]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], 0x1c050842108421080600, #[0x0]⟩,
  ⟨2, [0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842101c2020c200, #[0x1c286891e2c6111c286891e2c6111c286891e2c6111c286891e2c611]⟩,
  ⟨2, [0, 16, 16, 1, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x842108421080c500c200, #[0x145c689165c610145868916586101460689166061014546891654610]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c20284210842100c200, #[0x1c286891e2c6131c286891e2c6131c286891e2c6131c286891e2c613]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], 0x80c5084210842100c200, #[0x14e068916e061014ec68916ec61014e468916e461014e868916e8610]⟩
]

private def chartsPart10 : List Chart_B6 := [
  ⟨2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16], 0x80e10806108420284200, #[0x811e145831a1c4890e3c08b0a341831a1c4811e1458b0a341890e3c0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3], 0x1c210806108405084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 2, 16, 16, 16], 0x842028061080e1084200, #[0x3a90fa13c89320409921d427d11e3c893203a90fa1427d11e409921d]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 1, 16, 16, 2, 16, 16], 0x84050806101c21084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3], 0x1c2100c2108420284200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16], 0x80e100c2108405084200, #[0x2ec4bb02ec8baf2cc4b302cc8b2f30c4c3030c8c2f2ac4ab02ac8aaf]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 2, 16, 16, 16], 0x842020c2101c21084200, #[0x6ac5a306cc99af6ac5a306cc99af6ac5a306cc99af6ac5a306cc99af]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 16, 1, 16, 2, 16, 16], 0x840500c21080e1084200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842101c0500c010, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 0, 16, 1, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x842108421080e020c010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], 0x1c05084210842100c010, #[0x831e144811a1c58b0e3c1890a340811a1c5831e144890a3408b0e3c1]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], 0x80e0284210842100c010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], 0x842108421080c5080410, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 0, 1, 16, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], 0x84210842101c20280410, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], 0x80c50842108421080410, #[0x1c2c6891e286131c2c6891e286131c2c6891e286131c2c6891e28613]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c202842108421080410, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3], 0x1c2100c2108405084010, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16], 0x80e100c2108420284010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 2, 16, 16], 0x840500c2101c21084010, #[0x3a90fa13c89320409921d427d11e3c893203a90fa1427d11e409921d]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 1, 2, 16, 16, 16], 0x842020c21080e1084010, #[0x2040810204081020408102040810204081020408102040810204081]⟩
]

private def chartsPart11 : List Chart_B6 := [
  ⟨2, [16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16], 0x80e10806108405084010, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3], 0x1c210806108420284010, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16, 16], 0x840508061080e1084010, #[0x6cc59b06ac9a2f6cc59b06ac9a2f6cc59b06ac9a2f6cc59b06ac9a2f]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 3, 16, 16, 1, 16, 2, 16, 16, 16], 0x84202806101c21084010, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16], 0x80e02806008421084210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 3], 0x1c050806008421084210, #[0x0]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 3, 16, 0, 16, 1, 16, 16, 16, 16, 16], 0x842108060080e0284210, #[0x811e145831a1c4890e3c08b0a341831a1c4811e1458b0a341890e3c0]⟩,
  ⟨2, [16, 16, 16, 16, 16, 2, 16, 3, 0, 16, 1, 16, 16, 16, 16, 16], 0x84210806001c05084210, #[0x0]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3], 0x1c2020c2008421084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 2, 3, 16], 0x80c500c2008421084210, #[0x1460689166061014546891654610145c689165c61014586891658610]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 16, 3, 0, 16, 16, 1, 16, 16, 16, 16], 0x842100c2001c20284210, #[0x1c286891e2c6141c286891e2c6141c286891e2c6141c286891e2c614]⟩,
  ⟨2, [16, 16, 16, 16, 16, 2, 3, 16, 0, 16, 16, 1, 16, 16, 16, 16], 0x842100c20080c5084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 16, 1, 16, 16, 16, 3, 16, 0, 16, 16, 16, 2, 16, 16, 16], 0x842028420080e1080610, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 1, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 2, 16, 16], 0x84050842001c21080610, #[0x0]⟩,
  ⟨2, [16, 16, 1, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3, 16], 0x80e10842008420280610, #[0x3a8cfa13c892a0409519d427d11e3c892a03a8cfa1427d11e409519d]⟩,
  ⟨2, [16, 16, 1, 16, 16, 2, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], 0x1c210842008405080610, #[0x0]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 16, 3, 0, 16, 16, 16, 2, 16, 16, 16], 0x84202842001c2100c210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 3, 16, 0, 16, 16, 16, 16, 2, 16, 16], 0x840508420080e100c210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 16, 1, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], 0x1c21084200842020c210, #[0x6cc5a306ac99af6cc5a306ac99af6cc5a306ac99af6cc5a306ac99af]⟩,
  ⟨2, [16, 16, 16, 1, 16, 2, 16, 16, 0, 16, 16, 16, 16, 16, 3, 16], 0x80e1084200840500c210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩
]

private def chartsPart12 : List Chart_B6 := [
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3], 0x1c0500c0108421084210, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 2, 16, 3, 16], 0x80e020c0108421084210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 16, 16, 2, 16, 3, 16, 0, 16, 1, 16, 16, 16, 16], 0x842100c0101c05084210, #[0x831e144811a1c58b0e3c1890a340811a1c5831e144890a3408b0e3c1]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 3, 16, 16, 0, 16, 1, 16, 16, 16, 16], 0x842100c01080e0284210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16], 0x80c50804108421084210, #[0x1c2c6891e286111c2c6891e286111c2c6891e286111c2c6891e28611]⟩,
  ⟨2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 2, 16, 16, 3], 0x1c202804108421084210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16, 16], 0x842108041080c5084210, #[0x1c2c6891e286141c2c6891e286141c2c6891e286141c2c6891e28614]⟩,
  ⟨2, [16, 16, 16, 16, 2, 16, 16, 3, 16, 0, 1, 16, 16, 16, 16, 16], 0x84210804101c20284210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 16, 3, 16, 0, 16, 16, 16, 2, 16, 16], 0x84050840101c2100c210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 16, 1, 16, 16, 3, 16, 16, 0, 16, 16, 2, 16, 16, 16], 0x842028401080e100c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 1, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3], 0x1c21084010840500c210, #[0x3a8cfa13c892a0409519d427d11e3c892a03a8cfa1427d11e409519d]⟩,
  ⟨2, [16, 16, 16, 1, 2, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16], 0x80e1084010842020c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16, 16], 0x840508401080e1080610, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [16, 16, 1, 16, 16, 16, 16, 3, 16, 0, 16, 16, 2, 16, 16, 16], 0x84202840101c21080610, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16], 0x80e10840108405080610, #[0x6ac59b06cc9a2f6ac59b06cc9a2f6ac59b06cc9a2f6ac59b06cc9a2f]⟩,
  ⟨2, [16, 16, 1, 16, 2, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3], 0x1c210840108420280610, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16], 0x8421080e028421080600, #[0x0]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16], 0x842101c0508421080600, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], 0x80e02842108421080600, #[0x811e145831a1c4890e3c08b0a341831a1c4811e1458b0a341890e3c0]⟩,
  ⟨2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], 0x1c050842108421080600, #[0x0]⟩
]

private def chartsPart13 : List Chart_B6 := [
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], 0x842101c202842100c200, #[0x5628909562c88c5028909502c88c5828909582c88c4e289094e2c88c]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16], 0x8421080c50842100c200, #[0x1438a09163c80c1438a09163c80c1438a09163c80c1438a09163c80c]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c20284210842100c200, #[0x1c286891e2c6131c286891e2c6131c286891e2c6131c286891e2c613]⟩,
  ⟨2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], 0x80c5084210842100c200, #[0x14e068916e061014ec68916ec61014e468916e461014e868916e8610]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3, 16], 0x80e10842028061084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3], 0x1c210840508061084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 2, 16, 16, 16], 0x8420280e108061084200, #[0x407d21e429911d407d21e429911d407d21e429911d407d21e429911d]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3, 16, 2, 16, 16], 0x840501c2108061084200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842020c21084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16], 0x80e10840500c21084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 2, 16, 16, 16], 0x842021c2100c21084200, #[0x5ed18b660cd9356ac9a2f6cc59b060cd9355ed18b66cc59b06ac9a2f]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16, 16, 2, 16, 16], 0x8405080e100c21084200, #[0x0]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16], 0x842101c050842100c010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16], 0x8421080e02842100c010, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], 0x1c05084210842100c010, #[0x831e144811a1c58b0e3c1890a340811a1c5831e144890a3408b0e3c1]⟩,
  ⟨2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], 0x80e0284210842100c010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16], 0x8421080c508421080410, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], 0x842101c2028421080410, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], 0x80c50842108421080410, #[0x1c2c6891e286131c2c6891e286131c2c6891e286131c2c6891e28613]⟩,
  ⟨2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c202842108421080410, #[0x8102040810204081020408102040810204081020408102040810204]⟩
]

private def chartsPart14 : List Chart_B6 := [
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3], 0x1c210840500c21084010, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 3, 16], 0x80e10842020c21084010, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 2, 16, 16], 0x840501c2100c21084010, #[0x407d21e429911d407d21e429911d407d21e429911d407d21e429911d]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16, 2, 16, 16, 16], 0x8420280e100c21084010, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16], 0x80e10840508061084010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842028061084010, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16, 16], 0x8405080e108061084010, #[0x5ecd8b560d19366cc99af6ac5a3060d19365ecd8b56ac5a306cc99af]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3, 2, 16, 16, 16], 0x842021c2108061084010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16], 0x80e02842108060084210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3], 0x1c050842108060084210, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16], 0x8421080e028060084210, #[0x811a144831e1c58b0e340890a3c1831e1c5811a144890a3c18b0e340]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16, 16], 0x842101c0508060084210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c202842100c20084210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16], 0x80c50842100c20084210, #[0x143c8091638a0d143c8091638a0d143c8091638a0d143c8091638a0d]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16], 0x842101c2020c20084210, #[0x1e286091c2c6941e286091c2c6941e286091c2c6941e286091c2c694]⟩,
  ⟨2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 2, 3, 16, 16, 16, 16, 16], 0x8421080c500c20084210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16, 16], 0x8420280e108420080610, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16], 0x840501c2108420080610, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 1, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], 0x80e10842028420080610, #[0x427d11e409519d427d11e409519d427d11e409519d427d11e409519d]⟩,
  ⟨2, [16, 16, 1, 16, 0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], 0x1c210840508420080610, #[0x8102040810204081020408102040810204081020408102040810204]⟩
]

private def chartsPart15 : List Chart_B6 := [
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], 0x842021c210842000c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16], 0x8405080e10842000c210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c21084202842000c210, #[0x5ecd8b660d19356ac99af6cc5a3060d19355ecd8b66cc5a306ac99af]⟩,
  ⟨2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], 0x80e1084050842000c210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3], 0x1c050842100c01084210, #[0x0]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16], 0x80e02842100c01084210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16], 0x842101c0500c01084210, #[0x831a145811e1c4890e3418b0a3c0811e1c4831a1458b0a3c0890e341]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 16, 1, 2, 16, 3, 16, 16, 16, 16, 16], 0x8421080e020c01084210, #[0x0]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16], 0x80c50842108041084210, #[0x582c889582890d502c889502890d562c889562890d4e2c8894e2890d]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3], 0x1c202842108041084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16], 0x8421080c508041084210, #[0x1e2c6091c286941e2c6091c286941e2c6091c286941e2c6091c28694]⟩,
  ⟨2, [16, 16, 16, 16, 16, 0, 1, 16, 2, 16, 16, 3, 16, 16, 16, 16], 0x842101c2028041084210, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16], 0x840501c210840100c210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 3, 16, 2, 16, 16, 16], 0x8420280e10840100c210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 1, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], 0x1c21084050840100c210, #[0x427d11e409519d427d11e409519d427d11e409519d427d11e409519d]⟩,
  ⟨2, [16, 16, 16, 1, 16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], 0x80e1084202840100c210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16], 0x8405080e108401080610, #[0x0]⟩,
  ⟨2, [16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], 0x842021c2108401080610, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], 0x80e10840508401080610, #[0x5ed18b560cd9366cc9a2f6ac59b060cd9365ed18b56ac59b06cc9a2f]⟩,
  ⟨2, [16, 16, 1, 16, 16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842028401080610, #[0x0]⟩
]

private def chartsPart16 : List Chart_B6 := [
  ⟨2, [0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16, 16], 0x84203842028420184200, #[0x5aad6ab5aad6ab54a152854a15285cb172c5cb172c529d4a7529d4a7]⟩,
  ⟨2, [0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16], 0x84070840508420184200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16], 0x80e1080a108420184200, #[0x811e243831a2c285163c08712341831a2c2811e243871234185163c0]⟩,
  ⟨2, [0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3], 0x1c210142108420184200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], 0x84070842028403084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16], 0x84203840508403084200, #[0x325cb1c3460a9b325cb1c3460a9b325cb1c3460a9b325cb1c3460a9b]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a108403084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16], 0x80e10142108403084200, #[0x2ec4b3130c4ab12ec0b3030c0ab02ec8b3230c8ab22ebcb2f30bcaaf]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3, 16], 0x80e10842028061084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3], 0x1c210840508061084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 3, 16, 16, 16], 0x8420380a108061084200, #[0x3e8121e4c8511d3e8121e4c8511d3e8121e4c8511d3e8121e4c8511d]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16], 0x84070142108061084200, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842020c21084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16], 0x80e10840500c21084200, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16], 0x8407080a100c21084200, #[0x0]⟩,
  ⟨2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 3, 16, 16, 16], 0x84203142100c21084200, #[0x62d58b562d58b568c1a3068c1a3064d993664d993666bd9af66bd9af]⟩,
  ⟨2, [16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16], 0x84070840508403084010, #[0x5cb172c5cb172c52a14a852a14a85aad6ab5aad6ab549d527549d527]⟩,
  ⟨2, [16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16, 16, 16], 0x84203842028403084010, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3], 0x1c210142108403084010, #[0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨2, [16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16], 0x80e1080a108403084010, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩
]

private def chartsPart17 : List Chart_B6 := [
  ⟨2, [16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16], 0x84203840508420184010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], 0x84070842028420184010, #[0x3260b1b345ca9c3260b1b345ca9c3260b1b345ca9c3260b1b345ca9c]⟩,
  ⟨2, [16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16], 0x80e10142108420184010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a108420184010, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3], 0x1c210840500c21084010, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 3, 16], 0x80e10842020c21084010, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 3, 16, 16], 0x84070142100c21084010, #[0x3e8121e4c8511d3e8121e4c8511d3e8121e4c8511d3e8121e4c8511d]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16], 0x8420380a100c21084010, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16], 0x80e10840508061084010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842028061084010, #[0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16], 0x84203142108061084010, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16, 16], 0x8407080a108061084010, #[0x62d98b662d98b666c19b066c19b064d593564d593568bda2f68bda2f]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16], 0x80e1080a108061080210, #[0x5cad72b5cad72b549d527549d5275ab16ac5ab16ac52a14a852a14a8]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3], 0x1c210142108061080210, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 1, 16, 2, 16, 16, 16, 3, 16, 16, 16], 0x84203842028061080210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16, 16], 0x84070840508061080210, #[0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a100c21080210, #[0x0]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16], 0x80e10142100c21080210, #[0x3260b1b345ca9c3260b1b345ca9c3260b1b345ca9c3260b1b345ca9c]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 3, 16, 16], 0x84070842020c21080210, #[0x0]⟩,
  ⟨2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 3, 16, 16, 16], 0x84203840500c21080210, #[0x8102040810204081020408102040810204081020408102040810204]⟩
]

private def chartsPart18 : List Chart_B6 := [
  ⟨2, [16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16], 0x8420380a108420180210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16], 0x84070142108420180210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 0, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], 0x80e10842028420180210, #[0x4a8111e3e8519d4a8111e3e8519d4a8111e3e8519d4a8111e3e8519d]⟩,
  ⟨2, [16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], 0x1c210840508420180210, #[0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], 0x8407080a108403080210, #[0x0]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16], 0x84203142108403080210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842028403080210, #[0x0]⟩,
  ⟨2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], 0x80e10840508403080210, #[0x64d993664d993666c19b066c19b062d58b562d58b568bda2f68bda2f]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3], 0x1c210142100c21004210, #[0x5ab16ac5ab16ac529d4a7529d4a75cad72b5cad72b54a152854a1528]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16], 0x80e1080a100c21004210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 16, 1, 16, 2, 16, 16, 16, 3, 16, 16], 0x84070840500c21004210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 16, 1, 2, 16, 16, 16, 3, 16, 16, 16], 0x84203842020c21004210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16], 0x80e10142108061004210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3], 0x1c21080a108061004210, #[0x325cb1c3460a9b325cb1c3460a9b325cb1c3460a9b325cb1c3460a9b]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16, 16], 0x84203840508061004210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 0, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16, 16], 0x84070842028061004210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨2, [16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16], 0x84070142108403004210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16], 0x8420380a108403004210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 0, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], 0x1c210840508403004210, #[0x4a8111e3e8519d4a8111e3e8519d4a8111e3e8519d4a8111e3e8519d]⟩,
  ⟨2, [16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], 0x80e10842028403004210, #[0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩
]

private def chartsPart19 : List Chart_B6 := [
  ⟨2, [16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16], 0x84203142108420104210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], 0x8407080a108420104210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨2, [16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], 0x80e10840508420104210, #[0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨2, [16, 16, 16, 0, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], 0x1c210842028420104210, #[0x64d593564d593568c1a3068c1a3062d98b662d98b666bd9af66bd9af]⟩,
  ⟨3, [0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16, 16, 16, 16, 16], 0x8421084210398a418820, #[0x34287971e68b8a222480d2034889322c7181c64c0b2470a8c3830915, 0x12446901a40491166cb0e363859632486181864c121470a8f383c515, 0x342c7171c68b8b246cb0c363091632287981e64c0a222480d2034889, 0x34486171868b92146cb0f363c51612446901a404911670a8e3838595, 0x2c2879b1e58d8a222480d20348892a2c71c1c54e0b245cd0c2e3091a, 0x12446901a404911660c8e30385992a4861c1854e12145cd0f2e3c51a, 0x2c2c71b1c58d8b2460c8c30309192a2879c1e54e0a222480d2034889, 0x2c4861b1858d921460c8f303c51912446901a40491165cd0e2e3859a, 0x32287981e64c0a222480d2034889342c7171c68b8b246cb0c3630916, 0x12446901a404911670a8e383859534486171868b92146cb0f363c516, 0x322c7181c64c0b2470a8c383091534287971e68b8a222480d2034889, 0x32486181864c121470a8f383c51512446901a40491166cb0e3638596, 0x2a2879c1e54e0a222480d20348892c2c71b1c58d8b2460c8c3030919, 0x12446901a40491165cd0e2e3859a2c4861b1858d921460c8f303c519, 0x2a2c71c1c54e0b245cd0c2e3091a2c2879b1e58d8a222480d2034889, 0x2a4861c1854e12145cd0f2e3c51a12446901a404911660c8e3038599]⟩,
  ⟨3, [0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 4, 5, 6, 7], 0x398a4842108421018820, #[0x72287be1ee5f0a8e2480d2036009702c73f1ce1f8b8e4c90c2432013, 0x13106901a404c316e9e8e74385bd271061218489c314ede0f763c53c, 0x722c73e1ce5f0b8c4c90c243209370287bf1ee1f8a8c2480d2036089, 0x271461218489c214e9e8f743c53d13146901a404c216ede0e76385bc, 0x7a287ba1ef5d0a842480d2036289782c73b1cf1d8b844c90c2432293, 0x13006901a404c716fdc0e7e385b8270061218489c714f9c8f7c3c539, 0x7a2c73a1cf5d0b864c90c243221378287bb1ef1d8a862480d2036209, 0x270461218489c614fdc0f7e3c53813046901a404c616f9c8e7c385b9, 0x70287bf1ee1f8a8c2480d2036089722c73e1ce5f0b8c4c90c2432093, 0x13146901a404c216ede0e76385bc271461218489c214e9e8f743c53d, 0x702c73f1ce1f8b8e4c90c243201372287be1ee5f0a8e2480d2036009, 0x271061218489c314ede0f763c53c13106901a404c316e9e8e74385bd, 0x78287bb1ef1d8a862480d20362097a2c73a1cf5d0b864c90c2432213, 0x13046901a404c616f9c8e7c385b9270461218489c614fdc0f7e3c538, 0x782c73b1cf1d8b844c90c24322937a287ba1ef5d0a842480d2036289, 0x270061218489c714f9c8f7c3c53913006901a404c716fdc0e7e385b8]⟩,
  ⟨3, [0, 1, 16, 16, 4, 5, 16, 16, 16, 16, 2, 3, 16, 16, 6, 7], 0x39a1018a10840a484020, #[0x6468bc7350191736c1996666cb306264c47330189838bda156870aaf, 0x6068bb334cd81736c6216866cb315e64c3432d179838ca2158670ab2, 0x6268bc6350589736bda16686cb2f6464c46330591838c19956670ab0, 0x5e68bb434d179736ca296846cb326064c3332cd81838c62958470ab1, 0x6458dc22d1591b30c19996660cb06254e422b1589c2ebda1a685cd2f, 0x6058db32ccd81b30c60198e60cb15e54e342ad179c2eca01a8e5cd32, 0x6258dc32d1189b30bda196860caf6454e432b1191c2ec199a665cd30, 0x5e58db42cd179b30ca0998c60cb26054e332acd81c2ec609a8c5cd31, 0x6464c46330591838c19956670ab06268bc6350589736bda16686cb2f, 0x6064c3332cd81838c62958470ab15e68bb434d179736ca296846cb32, 0x6264c47330189838bda156870aaf6468bc7350191736c1996666cb30, 0x5e64c3432d179838ca2158670ab26068bb334cd81736c6216866cb31, 0x6454e432b1191c2ec199a665cd306258dc32d1189b30bda196860caf, 0x6054e332acd81c2ec609a8c5cd315e58db42cd179b30ca0998c60cb2, 0x6254e422b1589c2ebda1a685cd2f6458dc22d1591b30c19996660cb0, 0x5e54e342ad179c2eca01a8e5cd326058db32ccd81b30c60198e60cb1]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 6, 7, 16, 16, 2, 3, 4, 5, 16, 16], 0x840a418a1039a1084020, #[0x48e5f243ad591d48c19a43ae9e9d48e1fa43ad989d48bda243aede1d, 0x40e5f204ccd82640c5b204ce9ea640e1fa04cd17a640c9aa04cede26, 0x44e5f223cd989e44bda223ce9e9e44e1fa23cd591e44c19a23cede1e, 0x42e5f213ed179f42c9aa13ee9e9f42e1fa13ecd81f42c5b213eede1f, 0x3ef5d1f42d59213ec199f42fdc213ef1d9f42d98a13ebda1f42f9ca1, 0x3af5d1d48cd8243ac5b1d48fdc243af1d9d48d17a43ac9a9d48f9ca4, 0x4cf5d2640d98a04cbda2640fdc204cf1da640d59204cc19a640f9ca0, 0x3cf5d1e44d17a23cc9a9e44fdc223cf1d9e44cd8223cc5b1e44f9ca2, 0x44e1fa23cd591e44c19a23cede1e44e5f223cd989e44bda223ce9e9e, 0x42e1fa13ecd81f42c5b213eede1f42e5f213ed179f42c9aa13ee9e9f, 0x48e1fa43ad989d48bda243aede1d48e5f243ad591d48c19a43ae9e9d, 0x40e1fa04cd17a640c9aa04cede2640e5f204ccd82640c5b204ce9ea6, 0x4cf1da640d59204cc19a640f9ca04cf5d2640d98a04cbda2640fdc20, 0x3cf1d9e44cd8223cc5b1e44f9ca23cf5d1e44d17a23cc9a9e44fdc22, 0x3ef1d9f42d98a13ebda1f42f9ca13ef5d1f42d59213ec199f42fdc21, 0x3af1d9d48d17a43ac9a9d48f9ca43af5d1d48cd8243ac5b1d48fdc24]⟩,
  ⟨3, [0, 16, 2, 16, 4, 16, 6, 16, 16, 1, 16, 3, 16, 5, 16, 7], 0x3c0b01c03081a0480a00, #[0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨3, [0, 16, 2, 16, 16, 5, 16, 7, 16, 1, 16, 3, 4, 16, 6, 16], 0x81a041c0303c0b080a00, #[0x6460cc731019192ac199c6654e30625cd472f0189a2cbda1b6858daf, 0x6060cb330cd8192ac621c8654e315e5cd342ed179a2cca21b8658db2, 0x6260cc631058992abda1c6854e2f645cd462f0591a2cc199b6658db0, 0x5e60cb430d17992aca29c8454e32605cd332ecd81a2cc629b8458db1, 0x6470ac2391591534c19976668bb0626cb42371589632bda186864c2f, 0x6070ab338cd81534c60178e68bb15e6cb3436d179632ca0188e64c32, 0x6270ac3391189534bda176868baf646cb43371191632c19986664c30, 0x5e70ab438d179534ca0978c68bb2606cb3336cd81632c60988c64c31, 0x645cd462f0591a2cc199b6658db06260cc631058992abda1c6854e2f, 0x605cd332ecd81a2cc629b8458db15e60cb430d17992aca29c8454e32, 0x625cd472f0189a2cbda1b6858daf6460cc731019192ac199c6654e30, 0x5e5cd342ed179a2cca21b8658db26060cb330cd8192ac621c8654e31, 0x646cb43371191632c19986664c306270ac3391189534bda176868baf, 0x606cb3336cd81632c60988c64c315e70ab438d179534ca0978c68bb2, 0x626cb42371589632bda186864c2f6470ac2391591534c19976668bb0, 0x5e6cb3436d179632ca0188e64c326070ab338cd81534c60178e68bb1]⟩,
  ⟨3, [0, 16, 16, 3, 4, 16, 16, 7, 16, 1, 2, 16, 16, 5, 6, 16], 0x818b0808303c2041c200, #[0x7e287b81efdc0a8e2480d20360097c2c7391cf9c8b8e44a0c2832011, 0x13106901a404c316f1d8e78385bb231061418508c314f5d0f7a3c53a, 0x7e2c7381cfdc0b8c44a0c28320917c287b91ef9c8a8c2480d2036089, 0x231461418508c214f1d8f783c53b13146901a404c216f5d0e7a385ba, 0x76287bc1eede0a842480d2036289742c73d1ce9e8b8444a0c2832291, 0x13006901a404c716e5f0e72385be230061418508c714e1f8f703c53f, 0x762c73c1cede0b8644a0c283221174287bd1ee9e8a862480d2036209, 0x230461418508c614e5f0f723c53e13046901a404c616e1f8e70385bf, 0x7c287b91ef9c8a8c2480d20360897e2c7381cfdc0b8c44a0c2832091, 0x13146901a404c216f5d0e7a385ba231461418508c214f1d8f783c53b, 0x7c2c7391cf9c8b8e44a0c28320117e287b81efdc0a8e2480d2036009, 0x231061418508c314f5d0f7a3c53a13106901a404c316f1d8e78385bb, 0x74287bd1ee9e8a862480d2036209762c73c1cede0b8644a0c2832211, 0x13046901a404c616e1f8e70385bf230461418508c614e5f0f723c53e, 0x742c73d1ce9e8b8444a0c283229176287bc1eede0a842480d2036289, 0x230061418508c714e1f8f703c53f13006901a404c716e5f0e72385be]⟩,
  ⟨3, [0, 16, 16, 3, 16, 5, 6, 16, 16, 1, 2, 16, 4, 16, 16, 7], 0x3c20480830818b01c200, #[0x30287991e60c8a262480d20349892e2c71a1c5cd0b2858d8c2c30a1b, 0x124c6901a404931654e0e2a3859c2e5061a185cd141458d8f2c3c51b, 0x302c7191c60c8b2854e0c2a30a1c2e2879a1e5cd0a262480d2034989, 0x30506191860c941454e0f2a3c51c124c6901a404931658d8e2c3859b, 0x38287951e70a8a262480d2034989362c7161c6cb0b2864c0c3230a18, 0x124c6901a404931668b8e34385973650616186cb141464c0f323c518, 0x382c7151c70a8b2868b8c3430a1736287961e6cb0a262480d2034989, 0x38506151870a941468b8f343c517124c6901a404931664c0e3238598, 0x2e2879a1e5cd0a262480d2034989302c7191c60c8b2854e0c2a30a1c, 0x124c6901a404931658d8e2c3859b30506191860c941454e0f2a3c51c, 0x2e2c71a1c5cd0b2858d8c2c30a1b30287991e60c8a262480d2034989, 0x2e5061a185cd141458d8f2c3c51b124c6901a404931654e0e2a3859c, 0x36287961e6cb0a262480d2034989382c7151c70a8b2868b8c3430a17, 0x124c6901a404931664c0e323859838506151870a941468b8f343c517, 0x362c7161c6cb0b2864c0c3230a1838287951e70a8a262480d2034989, 0x3650616186cb141464c0f323c518124c6901a404931668b8e3438597]⟩,
  ⟨3, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 4, 5, 6, 7], 0x398a4188208421084210, #[0x32287981e64c0a242480d2034909342c7171c68b8b226cb0c3630896, 0x12486901a404921670a8e383859534446171868b91146cb0f363c516, 0x322c7181c64c0b2270a8c383089534287971e68b8a242480d2034909, 0x32446181864c111470a8f383c51512486901a40492166cb0e3638596, 0x2a2879c1e54e0a242480d20349092c2c71b1c58d8b2260c8c3030899, 0x12486901a40492165cd0e2e3859a2c4461b1858d911460c8f303c519, 0x2a2c71c1c54e0b225cd0c2e3089a2c2879b1e58d8a242480d2034909, 0x2a4461c1854e11145cd0f2e3c51a12486901a404921660c8e3038599, 0x34287971e68b8a242480d2034909322c7181c64c0b2270a8c3830895, 0x12486901a40492166cb0e363859632446181864c111470a8f383c515, 0x342c7171c68b8b226cb0c363089632287981e64c0a242480d2034909, 0x34446171868b91146cb0f363c51612486901a404921670a8e3838595, 0x2c2879b1e58d8a242480d20349092a2c71c1c54e0b225cd0c2e3089a, 0x12486901a404921660c8e30385992a4461c1854e11145cd0f2e3c51a, 0x2c2c71b1c58d8b2260c8c30308992a2879c1e54e0a242480d2034909, 0x2c4461b1858d911460c8f303c51912486901a40492165cd0e2e3859a]⟩,
  ⟨3, [16, 16, 16, 16, 4, 5, 6, 7, 0, 1, 2, 3, 16, 16, 16, 16], 0x8421018820398a484210, #[0x70287bf1ee1f8a8e2480d2036009722c73e1ce5f0b8e5088c2232014, 0x13106901a404c316ede0e76385bc29106111844a4314e9e8f743c53d, 0x702c73f1ce1f8b8c5088c223209472287be1ee5f0a8c2480d2036089, 0x29146111844a4214ede0f763c53c13146901a404c216e9e8e74385bd, 0x78287bb1ef1d8a842480d20362897a2c73a1cf5d0b845088c2232294, 0x13006901a404c716f9c8e7c385b929006111844a4714fdc0f7e3c538, 0x782c73b1cf1d8b865088c22322147a287ba1ef5d0a862480d2036209, 0x29046111844a4614f9c8f7c3c53913046901a404c616fdc0e7e385b8, 0x72287be1ee5f0a8c2480d2036089702c73f1ce1f8b8c5088c2232094, 0x13146901a404c216e9e8e74385bd29146111844a4214ede0f763c53c, 0x722c73e1ce5f0b8e5088c223201470287bf1ee1f8a8e2480d2036009, 0x29106111844a4314e9e8f743c53d13106901a404c316ede0e76385bc, 0x7a287ba1ef5d0a862480d2036209782c73b1cf1d8b865088c2232214, 0x13046901a404c616fdc0e7e385b829046111844a4614f9c8f7c3c539, 0x7a2c73a1cf5d0b845088c223229478287bb1ef1d8a842480d2036289, 0x29006111844a4714fdc0f7e3c53813006901a404c716f9c8e7c385b9]⟩,
  ⟨3, [16, 16, 2, 3, 16, 16, 6, 7, 0, 1, 16, 16, 4, 5, 16, 16], 0x840a48402039a1018a10, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨3, [16, 16, 2, 3, 4, 5, 16, 16, 0, 1, 16, 16, 16, 16, 6, 7], 0x39a1084020840a418a10, #[0x46e1fa33ad991d46c19a33aede1d46e5f233ad589d46bda233ae9e9d, 0x40e1fa04acd82540c5aa04aede2540e5f204ad17a540c9b204ae9ea5, 0x44e1fa23cd589e44bda223cede1e44e5f223cd991e44c19a23ce9e9e, 0x42e1fa13ed179f42c9b213eede1f42e5f213ecd81f42c5aa13ee9e9f, 0x3ef1d9f42d99213ec199f42f9ca13ef5d1f42d58a13ebda1f42fdc21, 0x3af1d9d46cd8233ac5a9d46f9ca33af5d1d46d17a33ac9b1d46fdc23, 0x4af1da540d58a04abda2540f9ca04af5d2540d99204ac19a540fdc20, 0x3cf1d9e44d17a23cc9b1e44f9ca23cf5d1e44cd8223cc5a9e44fdc22, 0x44e5f223cd991e44c19a23ce9e9e44e1fa23cd589e44bda223cede1e, 0x42e5f213ecd81f42c5aa13ee9e9f42e1fa13ed179f42c9b213eede1f, 0x46e5f233ad589d46bda233ae9e9d46e1fa33ad991d46c19a33aede1d, 0x40e5f204ad17a540c9b204ae9ea540e1fa04acd82540c5aa04aede25, 0x4af5d2540d99204ac19a540fdc204af1da540d58a04abda2540f9ca0, 0x3cf5d1e44cd8223cc5a9e44fdc223cf1d9e44d17a23cc9b1e44f9ca2, 0x3ef5d1f42d58a13ebda1f42fdc213ef1d9f42d99213ec199f42f9ca1, 0x3af5d1d46d17a33ac9b1d46fdc233af1d9d46cd8233ac5a9d46f9ca3]⟩,
  ⟨3, [16, 1, 16, 3, 16, 5, 16, 7, 0, 16, 2, 16, 4, 16, 6, 16], 0x81a0480a003c0b01c030, #[0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨3, [16, 1, 16, 3, 4, 16, 6, 16, 0, 16, 2, 16, 16, 5, 16, 7], 0x3c0b080a0081a041c030, #[0x645cd472f0191a2cc199b6658db06260cc731018992abda1c6854e2f, 0x605cd332ecd81a2cc621b8658db15e60cb430d17992aca21c8654e32, 0x625cd462f0589a2cbda1b6858daf6460cc631059192ac199c6654e30, 0x5e5cd342ed179a2cca29b8458db26060cb330cd8192ac629c8454e31, 0x646cb42371591632c19986664c306270ac2391589534bda176868baf, 0x606cb3336cd81632c60188e64c315e70ab438d179534ca0178e68bb2, 0x626cb43371189632bda186864c2f6470ac3391191534c19976668bb0, 0x5e6cb3436d179632ca0988c64c326070ab338cd81534c60978c68bb1, 0x6460cc631059192ac199c6654e30625cd462f0589a2cbda1b6858daf, 0x6060cb330cd8192ac629c8454e315e5cd342ed179a2cca29b8458db2, 0x6260cc731018992abda1c6854e2f645cd472f0191a2cc199b6658db0, 0x5e60cb430d17992aca21c8654e32605cd332ecd81a2cc621b8658db1, 0x6470ac3391191534c19976668bb0626cb43371189632bda186864c2f, 0x6070ab338cd81534c60978c68bb15e6cb3436d179632ca0988c64c32, 0x6270ac2391589534bda176868baf646cb42371591632c19986664c30, 0x5e70ab438d179534ca0178e68bb2606cb3336cd81632c60188e64c31]⟩,
  ⟨3, [16, 1, 2, 16, 16, 5, 6, 16, 0, 16, 16, 3, 4, 16, 16, 7], 0x3c2041c200818b080830, #[0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨3, [16, 1, 2, 16, 4, 16, 16, 7, 0, 16, 16, 3, 16, 5, 6, 16], 0x818b01c2003c20480830, #[0x2e2879a1e5cd0a282480d2034a09302c7191c60c8b2654e0c2a3099c, 0x12506901a404941658d8e2c3859b304c6191860c931454e0f2a3c51c, 0x2e2c71a1c5cd0b2658d8c2c3099b30287991e60c8a282480d2034a09, 0x2e4c61a185cd131458d8f2c3c51b12506901a404941654e0e2a3859c, 0x36287961e6cb0a282480d2034a09382c7151c70a8b2668b8c3430997, 0x12506901a404941664c0e3238598384c6151870a931468b8f343c517, 0x362c7161c6cb0b2664c0c323099838287951e70a8a282480d2034a09, 0x364c616186cb131464c0f323c51812506901a404941668b8e3438597, 0x30287991e60c8a282480d2034a092e2c71a1c5cd0b2658d8c2c3099b, 0x12506901a404941654e0e2a3859c2e4c61a185cd131458d8f2c3c51b, 0x302c7191c60c8b2654e0c2a3099c2e2879a1e5cd0a282480d2034a09, 0x304c6191860c931454e0f2a3c51c12506901a404941658d8e2c3859b, 0x38287951e70a8a282480d2034a09362c7161c6cb0b2664c0c3230998, 0x12506901a404941668b8e3438597364c616186cb131464c0f323c518, 0x382c7151c70a8b2668b8c343099736287961e6cb0a282480d2034a09, 0x384c6151870a931468b8f343c51712506901a404941664c0e3238598]⟩
]

private def chartsPart20 : List Chart_B6 := [
  ⟨3, [0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7, 16, 16, 16, 16], 0x84210398a48421018820, #[0x1e293a752a478a202489422508091c2d3a752a470b6030913244da0c, 0x1240a11284449016393a752a458e18c09922648634143d3a752a450f, 0x1c2d3a752a470b6030913244da0c1e293a752a478a20248942250809, 0x18c09922648634143d3a752a450f1240a11284449016393a752a458e, 0x1e297b458b078a202489422508091c2d83358b070b5c30913244da8c, 0x1240a11284449016399b058b058e18b89922648635143da2f58b050f, 0x1c2d83358b070b5c30913244da8c1e297b458b078a20248942250809, 0x18b89922648635143da2f58b050f1240a11284449016399b058b058e, 0x1e2942854a878a202489422508091c2d42854a870b5e30913244d98c, 0x1240a112844490163942854a858e18bc9922648633143d42854a850f, 0x1c2d42854a870b5e30913244d98c1e2942854a878a20248942250809, 0x18bc9922648633143d42854a850f1240a112844490163942854a858e, 0x1e2983356ac78a202489422508091c2d7b456ac70b5a30913244db0c, 0x1240a1128444901639a2f56ac58e18b49922648636143d9b056ac50f, 0x1c2d7b456ac70b5a30913244db0c1e2983356ac78a20248942250809, 0x18b49922648636143d9b056ac50f1240a1128444901639a2f56ac58e]⟩,
  ⟨3, [0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 4, 5, 6, 7], 0x398a4842108421018820, #[0x72287be1ee5f0a8e2480d2036009702c73f1ce1f8b8e4c90c2432013, 0x13106901a404c316e9e8e74385bd271061218489c314ede0f763c53c, 0x722c73e1ce5f0b8c4c90c243209370287bf1ee1f8a8c2480d2036089, 0x271461218489c214e9e8f743c53d13146901a404c216ede0e76385bc, 0x7a287ba1ef5d0a842480d2036289782c73b1cf1d8b844c90c2432293, 0x13006901a404c716fdc0e7e385b8270061218489c714f9c8f7c3c539, 0x7a2c73a1cf5d0b864c90c243221378287bb1ef1d8a862480d2036209, 0x270461218489c614fdc0f7e3c53813046901a404c616f9c8e7c385b9, 0x70287bf1ee1f8a8c2480d2036089722c73e1ce5f0b8c4c90c2432093, 0x13146901a404c216ede0e76385bc271461218489c214e9e8f743c53d, 0x702c73f1ce1f8b8e4c90c243201372287be1ee5f0a8e2480d2036009, 0x271061218489c314ede0f763c53c13106901a404c316e9e8e74385bd, 0x78287bb1ef1d8a862480d20362097a2c73a1cf5d0b864c90c2432213, 0x13046901a404c616f9c8e7c385b9270461218489c614fdc0f7e3c538, 0x782c73b1cf1d8b844c90c24322937a287ba1ef5d0a842480d2036289, 0x270061218489c714f9c8f7c3c53913006901a404c716fdc0e7e385b8]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 2, 3, 4, 5, 16, 16, 16, 16, 6, 7], 0x39a10840a418a1084020, #[0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 6, 7, 4, 5, 16, 16], 0x840a439a1018a1084020, #[0x7289f226a7591d5e89a227475e9d7089fa26c7589d60899a27675e1d, 0x7285f2166998266485aa17499ea67085fa168997a66285b217699e26, 0x7291f246c7989e60919a47479e9e7091fa46a7991e5e91a247679e1e, 0x7281f20687d79f6281b20747de9f7081fa0667d81f6481aa0767de1f, 0x68897a27a75d1d7e89c226275b1d66898227875d9d7c89ca26475a9d, 0x6a859217a99d267e85c215e99a266c858a17899da67c85ca160999a6, 0x66918247a79d1e7e91c246479a9e68917a47879d9e7c91ca46279b1e, 0x6c818a07a7dd1f7e81c20607d99f6a81920787dd9f7c81ca05e7da1f, 0x7089fa26c7589d60899a27675e1d7289f226a7591d5e89a227475e9d, 0x7085fa168997a66285b217699e267285f2166998266485aa17499ea6, 0x7091fa46a7991e5e91a247679e1e7291f246c7989e60919a47479e9e, 0x7081fa0667d81f6481aa0767de1f7281f20687d79f6281b20747de9f, 0x66898227875d9d7c89ca26475a9d68897a27a75d1d7e89c226275b1d, 0x6c858a17899da67c85ca160999a66a859217a99d267e85c215e99a26, 0x68917a47879d9e7c91ca46279b1e66918247a79d1e7e91c246479a9e, 0x6a81920787dd9f7c81ca05e7da1f6c818a07a7dd1f7e81c20607d99f]⟩,
  ⟨3, [0, 16, 2, 16, 16, 1, 16, 3, 4, 16, 6, 16, 16, 5, 16, 7], 0x3c0b081a041c03080a00, #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]⟩,
  ⟨3, [0, 16, 2, 16, 16, 1, 16, 3, 16, 5, 16, 7, 4, 16, 6, 16], 0x81a043c0b01c03080a00, #[0x2ec63992f019195e58e336858e3030ca39a310189a6054db46654daf, 0x2ebd9992ed18196458e448658e3130c1a1a30cd79a6254dc48654db2, 0x2eca3192f058996058e346658e2f30c631a310591a5e54db36854db0, 0x2ec1a192ecd7996258e458458e3230bd99a30d181a6454dc58454db1, 0x2ecd7992ec1a198458e326258e4530d181a30bd99a8454db16454dc5, 0x2f019192ec63996858e305e58e33310189a30ca39a6654daf6054db4, 0x2ed18192ebd9998658e316458e4430cd79a30c1a1a8654db26254dc4, 0x2f058992eca3196658e2f6058e34310591a30c631a6854db05e54db3, 0x2eca3192f058996058e346658e2f30c631a310591a5e54db36854db0, 0x2ec1a192ecd7996258e458458e3230bd99a30d181a6454dc58454db1, 0x2ec63992f019195e58e336858e3030ca39a310189a6054db46654daf, 0x2ebd9992ed18196458e448658e3130c1a1a30cd79a6254dc48654db2, 0x2ed18192ebd9998658e316458e4430cd79a30c1a1a8654db26254dc4, 0x2f058992eca3196658e2f6058e34310591a30c631a6854db05e54db3, 0x2ecd7992ec1a198458e326258e4530d181a30bd99a8454db16454dc5, 0x2f019192ec63996858e305e58e33310189a30ca39a6654daf6054db4]⟩,
  ⟨3, [0, 16, 16, 3, 16, 1, 2, 16, 4, 16, 16, 7, 16, 5, 6, 16], 0x818b03c204808301c200, #[0x2e293a32e7510a18248a32258609302d3a3307510b1a409232454690, 0x12313112e4448c165932742585b12035312304880d14553274254532, 0x2e2d3a42e7988b1a40924245869030293a4307990a18248a42254609, 0x20352922e4880d14592a7405851f1231291304448c16552a7405459f, 0x2e297a32e7510a18248a32258609302d823307510b1a409232454690, 0x12313112e4448c165933042585ae2035312304880d145532f425452e, 0x2e2d8242e7970b1a40924245869030297a4307970a18248a42254609, 0x20352922e4880d14592af405851f1231291304448c16552b0405459f, 0x2e294232e7510a18248a32258609302d423307510b1a409232454690, 0x12313112e4448c165932842585b22035312304880d14553284254531, 0x2e2d4242e7990b1a4092424586903029424307988a18248a42254609, 0x20352922e4880d14592a8405851f1231291304448c16552a8405459f, 0x2e298232e7510a18248a32258609302d7a3307510b1a409232454690, 0x12313112e4448c165932f42585ad2035312304880d1455330425452d, 0x2e2d7a42e7968b1a4092424586903029824307968a18248a42254609, 0x20352922e4880d14592b0405851f1231291304448c16552af405459f]⟩,
  ⟨3, [0, 16, 16, 3, 16, 1, 2, 16, 16, 5, 6, 16, 4, 16, 16, 7], 0x3c204818b0808301c200, #[0x2e28c8e2e38c8a262461c1858989302cd0f303cd0b28546901a40a1b, 0x124cc8c2e30493165879c1e5859c305080d2034d14145471b1c5451b, 0x2e2cc8f2e3cc8b28586901a40a1c3028d0e3038d0a262461b1854989, 0x2e5080d2034c94145871c1c5851c124cd0c3030493165479b1e5459b, 0x2e28c8e2e38c8a262461c1858989302cd0f303cd0b28546901a40a1b, 0x124cc8c2e30493165879c1e5859c305080d2034d14145471b1c5451b, 0x2e2cc8f2e3cc8b28586901a40a1c3028d0e3038d0a262461b1854989, 0x2e5080d2034c94145871c1c5851c124cd0c3030493165479b1e5459b, 0x2e28c8e2e38c8a262461c1858989302cd0f303cd0b28546901a40a1b, 0x124cc8c2e30493165879c1e5859c305080d2034d14145471b1c5451b, 0x2e2cc8f2e3cc8b28586901a40a1c3028d0e3038d0a262461b1854989, 0x2e5080d2034c94145871c1c5851c124cd0c3030493165479b1e5459b, 0x2e28c8e2e38c8a262461c1858989302cd0f303cd0b28546901a40a1b, 0x124cc8c2e30493165879c1e5859c305080d2034d14145471b1c5451b, 0x2e2cc8f2e3cc8b28586901a40a1c3028d0e3038d0a262461b1854989, 0x2e5080d2034c94145871c1c5851c124cd0c3030493165479b1e5459b]⟩,
  ⟨3, [16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7], 0x398a4842101882084210, #[0x1c293a754a870a5e24893224da091e2d3a754a878b2034914245080d, 0x12bc99126444b4163d3a754a858f1a40a12284869014393a754a850e, 0x1e2d3a754a878b2034914245080d1c293a754a870a5e24893224da09, 0x1a40a12284869014393a754a850e12bc99126444b4163d3a754a858f, 0x1c297b358b070a5a24893224db091e2d83458b078b2034914245080d, 0x12b499126444b6163da3058b058f1a40a12284869014399af58b050e, 0x1e2d83458b078b2034914245080d1c297b358b070a5a24893224db09, 0x1a40a12284869014399af58b050e12b499126444b6163da3058b058f, 0x1c2942852a470a6024893224d9891e2d42852a478b2034914245080d, 0x12c099126444b3163d42852a458f1a40a122848690143942852a450e, 0x1e2d42852a478b2034914245080d1c2942852a470a6024893224d989, 0x1a40a122848690143942852a450e12c099126444b3163d42852a458f, 0x1c2983456ac70a5c24893224da891e2d7b356ac78b2034914245080d, 0x12b899126444b5163d9af56ac58f1a40a1228486901439a3056ac50e, 0x1e2d7b356ac78b2034914245080d1c2983456ac70a5c24893224da89, 0x1a40a1228486901439a3056ac50e12b899126444b5163d9af56ac58f]⟩,
  ⟨3, [16, 16, 16, 16, 0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16], 0x84210398a41882084210, #[0x722873f1ce5f8a8c2488c2232009702c7be1ee1f0b8c5080d2036014, 0x131461118444c316e9e0f743c5bc29146901a40a4314ede8e763853d, 0x722c7bf1ee5f8b8e5080d2036094702873e1ce1f0a8e2488c2232089, 0x29106901a40a4214e9e0e743853c131061118444c216ede8f763c5bd, 0x782873a1cf1d0a842488c22322097a2c7bb1ef5d8b845080d2036214, 0x130061118444c616f9c0f7c3c5b829006901a40a4614fdc8e7e38539, 0x782c7ba1ef1d0b865080d20362947a2873b1cf5d8a862488c2232289, 0x29046901a40a4714f9c0e7c38538130461118444c716fdc8f7e3c5b9, 0x702873e1ce1f0a8e2488c2232089722c7bf1ee5f8b8e5080d2036094, 0x131061118444c216ede8f763c5bd29106901a40a4214e9e0e743853c, 0x702c7be1ee1f0b8c5080d2036014722873f1ce5f8a8c2488c2232009, 0x29146901a40a4314ede8e763853d131461118444c316e9e0f743c5bc, 0x7a2873b1cf5d8a862488c2232289782c7ba1ef1d0b865080d2036294, 0x130461118444c716fdc8f7e3c5b929046901a40a4714f9c0e7c38538, 0x7a2c7bb1ef5d8b845080d2036214782873a1cf1d0a842488c2232209, 0x29006901a40a4614fdc8e7e38539130061118444c616f9c0f7c3c5b8]⟩,
  ⟨3, [16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 6, 7, 4, 5, 16, 16], 0x840a439a108402018a10, #[0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨3, [16, 16, 2, 3, 0, 1, 16, 16, 4, 5, 16, 16, 16, 16, 6, 7], 0x39a10840a48402018a10, #[0x728dfa36a7591d5e8d9a37475e1d708df236c7589d608da237675e9d, 0x7281fa068958256481aa07495e257081f2066957a56281b207695ea5, 0x7289fa26c7989e6089a227479e1e7089f226a7991e5e899a27679e9e, 0x7285fa1667d79f6285b21747de1f7085f21687d81f6485aa1767de9f, 0x668d7a37875d1d7c8dc236275b1d688d8237a75d9d7e8dca36475a9d, 0x6a819207895d257c81c205e959a56c818a07a95da57e81ca06095a25, 0x68898227879d1e7c89c226479a9e66897a27a79d9e7e89ca26279b1e, 0x6c858a1787dd1f7c85c21607da1f6a859217a7dd9f7e85ca15e7d99f, 0x708df236c7589d608da237675e9d728dfa36a7591d5e8d9a37475e1d, 0x7081f2066957a56281b207695ea57281fa068958256481aa07495e25, 0x7089f226a7991e5e899a27679e9e7289fa26c7989e6089a227479e1e, 0x7085f21687d81f6485aa1767de9f7285fa1667d79f6285b21747de1f, 0x688d8237a75d9d7e8dca36475a9d668d7a37875d1d7c8dc236275b1d, 0x6c818a07a95da57e81ca06095a256a819207895d257c81c205e959a5, 0x66897a27a79d9e7e89ca26279b1e68898227879d1e7c89c226479a9e, 0x6a859217a7dd9f7e85ca15e7d99f6c858a1787dd1f7c85c21607da1f]⟩,
  ⟨3, [16, 1, 16, 3, 0, 16, 2, 16, 16, 5, 16, 7, 4, 16, 6, 16], 0x81a043c0b080a001c030, #[0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨3, [16, 1, 16, 3, 0, 16, 2, 16, 4, 16, 6, 16, 16, 5, 16, 7], 0x3c0b081a0480a001c030, #[0x2ec631a2f0191a5e58db46658db030ca31931018996054e336854e2f, 0x2ebda1a2ecd81a6458dc58658db130c199930d17996254e458654e32, 0x2eca39a2f0589a6058db36858daf30c639931059195e54e346654e30, 0x2ec199a2ed179a6258dc48458db230bda1930cd8196454e448454e31, 0x2ed179a2ec199a8458db26258dc430cd81930bda198454e316454e44, 0x2f0191a2ec631a6658db05e58db4310189930ca3196854e2f6054e33, 0x2ecd81a2ebda1a8658db16458dc530d179930c19998654e326254e45, 0x2f0589a2eca39a6858daf6058db3310591930c63996654e305e54e34, 0x2eca39a2f0589a6058db36858daf30c639931059195e54e346654e30, 0x2ec199a2ed179a6258dc48458db230bda1930cd8196454e448454e31, 0x2ec631a2f0191a5e58db46658db030ca31931018996054e336854e2f, 0x2ebda1a2ecd81a6458dc58658db130c199930d17996254e458654e32, 0x2ecd81a2ebda1a8658db16458dc530d179930c19998654e326254e45, 0x2f0589a2eca39a6858daf6058db3310591930c63996654e305e54e34, 0x2ed179a2ec199a8458db26258dc430cd81930bda198454e316454e44, 0x2f0191a2ec631a6658db05e58db4310189930ca3196854e2f6054e33]⟩,
  ⟨3, [16, 1, 2, 16, 0, 16, 16, 3, 16, 5, 6, 16, 4, 16, 16, 7], 0x3c204818b01c20080830, #[0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨3, [16, 1, 2, 16, 0, 16, 16, 3, 4, 16, 16, 7, 16, 5, 6, 16], 0x818b03c2041c20080830, #[0x2e28d0f2e3cd0a28246901a40a09302cc8e3038c8b265461c185499c, 0x125080d2034494165871b1c5859b304cc8c3030c93145479c1e5451c, 0x2e2cd0e2e38d0b265861b185899b3028c8f303cc8a28246901a40a09, 0x2e4cd0c2e30d13145879b1e5851b125080d2034494165471c1c5459c, 0x2e28d0f2e3cd0a28246901a40a09302cc8e3038c8b265461c185499c, 0x125080d2034494165871b1c5859b304cc8c3030c93145479c1e5451c, 0x2e2cd0e2e38d0b265861b185899b3028c8f303cc8a28246901a40a09, 0x2e4cd0c2e30d13145879b1e5851b125080d2034494165471c1c5459c, 0x2e28d0f2e3cd0a28246901a40a09302cc8e3038c8b265461c185499c, 0x125080d2034494165871b1c5859b304cc8c3030c93145479c1e5451c, 0x2e2cd0e2e38d0b265861b185899b3028c8f303cc8a28246901a40a09, 0x2e4cd0c2e30d13145879b1e5851b125080d2034494165471c1c5459c, 0x2e28d0f2e3cd0a28246901a40a09302cc8e3038c8b265461c185499c, 0x125080d2034494165871b1c5859b304cc8c3030c93145479c1e5451c, 0x2e2cd0e2e38d0b265861b185899b3028c8f303cc8a28246901a40a09, 0x2e4cd0c2e30d13145879b1e5851b125080d2034494165471c1c5459c]⟩,
  ⟨3, [0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7, 16, 16], 0x840e6840a48406284020, #[0x52a4d17345d3a752a4d9636593a752a4c9832613a752a4e1538553a7, 0x52a4b1b2c6d3a752a4c1930653a752a4a9c2a713a752a4b9a2e693a7, 0x52a4c9832613a752a4e1538553a752a4d17345d3a752a4d9636593a7, 0x52a4a9c2a713a752a4b9a2e693a752a4b1b2c6d3a752a4c1930653a7, 0x5cb8d17345deba5cb8d963659fb85cb8c983261e3b5cb8e153855f39, 0x5cb8b1b2c6dc3f5cb8c193065dbc5cb8a9c2a71cbe5cb8b9a2e69d3d, 0x5cb8c983261e3b5cb8e153855f395cb8d17345deba5cb8d963659fb8, 0x5cb8a9c2a71cbe5cb8b9a2e69d3d5cb8b1b2c6dc3f5cb8c193065dbc, 0x54a8d17345d42854a8d96365942854a8c98326142854a8e153855428, 0x54a8b1b2c6d42854a8c19306542854a8a9c2a7142854a8b9a2e69428, 0x54a8c98326142854a8e15385542854a8d17345d42854a8d963659428, 0x54a8a9c2a7142854a8b9a2e6942854a8b1b2c6d42854a8c193065428, 0x5ab4d17345de3b5ab4d963659f395ab4c983261eba5ab4e153855fb8, 0x5ab4b1b2c6dcbe5ab4c193065d3d5ab4a9c2a71c3f5ab4b9a2e69dbc, 0x5ab4c983261eba5ab4e153855fb85ab4d17345de3b5ab4d963659f39, 0x5ab4a9c2a71c3f5ab4b9a2e69dbc5ab4b1b2c6dcbe5ab4c193065d3d]⟩,
  ⟨3, [0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 4, 5, 16, 16, 6, 7], 0x39a10292108406284020, #[0x645cd4734ca01736cd8166658db06260cc732c601838d17956854e2f, 0x646cb422cca29b30cd8196664c306270ac22ac629c2ed179a6868baf, 0x6460cc632ca09838cd8156654e30625cd4634c609736d17966858daf, 0x6470ac32aca21c2ecd81a6668bb0626cb432cc621b30d17996864c2f, 0x605cd3334c199737118968658db15e60cb432bda1839119158654e32, 0x606cb332cc199b31018998e64c315e70ab42abda1c2f0191a8e68bb2, 0x6060cb332c199839158958454e315e5cd3434bda1737159168458db2, 0x6070ab32ac199c2f0589a8c68bb15e6cb342cbda1b31059198c64c32, 0x625cd4634c609736d17966858daf6460cc632ca09838cd8156654e30, 0x626cb432cc621b30d17996864c2f6470ac32aca21c2ecd81a6668bb0, 0x6260cc732c601838d17956854e2f645cd4734ca01736cd8166658db0, 0x6270ac22ac629c2ed179a6868baf646cb422cca29b30cd8196664c30, 0x5e5cd3434bda1737159168458db26060cb332c199839158958454e31, 0x5e6cb342cbda1b31059198c64c326070ab32ac199c2f0589a8c68bb1, 0x5e60cb432bda1839119158654e32605cd3334c199737118968658db1, 0x5e70ab42abda1c2f0191a8e68bb2606cb332cc199b31018998e64c31]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 2, 3, 4, 5, 16, 16, 16, 16, 6, 7], 0x39a10840a418a1084020, #[0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102, 0x4081020408102040810204081020408102040810204081020408102]⟩,
  ⟨3, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 4, 5, 6, 7, 16, 16], 0x840e62921018a1084020, #[0x7e89c226475a9d66898227a75d1d7c89ca26275b1d68897a27875d9d, 0x7699e266485aa166998267085fa17499ea66285b2168997a67285f21, 0x7c91ca46479a9e66918247879d9e7e91c246279b1e68917a47a79d1e, 0x747de9f6481aa0667d81f7281f20767de1f6281b20687d79f7081fa0, 0x60899a27475e9d7289f226c7589d5e89a227675e1d7089fa26a7591d, 0x60999a67e85c217a99d266c858a15e99a267c85ca17899da66a85921, 0x60919a47679e1e7091fa46c7989e5e91a247479e9e7291f246a7991e, 0x607d99f7c81ca0787dd9f6c818a05e7da1f7e81c207a7dd1f6a81920, 0x7c89ca26275b1d68897a27875d9d7e89c226475a9d66898227a75d1d, 0x7499ea66285b2168997a67285f217699e266485aa166998267085fa1, 0x7e91c246279b1e68917a47a79d1e7c91ca46479a9e66918247879d9e, 0x767de1f6281b20687d79f7081fa0747de9f6481aa0667d81f7281f20, 0x5e89a227675e1d7089fa26a7591d60899a27475e9d7289f226c7589d, 0x5e99a267c85ca17899da66a8592160999a67e85c217a99d266c858a1, 0x5e91a247479e9e7291f246a7991e60919a47679e1e7091fa46c7989e, 0x5e7da1f7e81c207a7dd1f6a81920607d99f7c81ca0787dd9f6c818a0]⟩
]

private def chartsPart21 : List Chart_B6 := [
  ⟨3, [0, 16, 16, 1, 2, 16, 16, 3, 4, 16, 16, 5, 6, 16, 16, 7], 0x3c2062c2041c2020c200, #[0x52a470a4e9c70a2848689284868952a478b4e9c78b2644633264462f, 0x52a470a4e9c70a2848689284868952a478b4e9c78b2644633264462f, 0x52a470a4e9c70a2848689284868952a478b4e9c78b2644633264462f, 0x52a470a4e9c70a2848689284868952a478b4e9c78b2644633264462f, 0x60d070a58b070a284868928486895ecc78b58b078b264462e2644636, 0x60d070a58b070a284868928486895ecc78b58b078b264462e2644636, 0x60d070a58b070a284868928486895ecc78b58b078b264462e2644636, 0x60d070a58b070a284868928486895ecc78b58b078b264462e2644636, 0x54a870a50a070a2848689284868954a878b50a078b26446342644630, 0x54a870a50a070a2848689284868954a878b50a078b26446342644630, 0x54a870a50a070a2848689284868954a878b50a078b26446342644630, 0x54a870a50a070a2848689284868954a878b50a078b26446342644630, 0x5ecc70a56ac70a2848689284868960d078b56ac78b264462d2644635, 0x5ecc70a56ac70a2848689284868960d078b56ac78b264462d2644635, 0x5ecc70a56ac70a2848689284868960d078b56ac78b264462d2644635, 0x5ecc70a56ac70a2848689284868960d078b56ac78b264462d2644635]⟩,
  ⟨3, [0, 16, 16, 1, 2, 16, 16, 3, 16, 5, 4, 16, 16, 7, 6, 16], 0x818f0810b01c2020c200, #[0x1cf9c0a1ce5f8a291c68929006891efdc8b1ee1f0b211c6112100611, 0x1ce9e0a1cf5d8a290868929146891eede8b1ef1d0b21086112114611, 0x1cfdc8a1ce1f0a291868929046891ef9c0b1ee5f8b21186112104611, 0x1cede8a1cf1d0a290c68929106891ee9e0b1ef5d8b210c6112110611, 0x1cf1d0a1cede8a2910689290c6891ef5d8b1ee9e0b2110611210c611, 0x1ce5f8a1cf9c0a2900689291c6891ee1f0b1efdc8b2100611211c611, 0x1cf5d8a1ce9e0a291468929086891ef1d0b1eede8b21146112108611, 0x1ce1f0a1cfdc8a290468929186891ee5f8b1ef9c0b21046112118611, 0x1cfdc8a1ce1f0a291868929046891ef9c0b1ee5f8b21186112104611, 0x1cede8a1cf1d0a290c68929106891ee9e0b1ef5d8b210c6112110611, 0x1cf9c0a1ce5f8a291c68929006891efdc8b1ee1f0b211c6112100611, 0x1ce9e0a1cf5d8a290868929146891eede8b1ef1d0b21086112114611, 0x1cf5d8a1ce9e0a291468929086891ef1d0b1eede8b21146112108611, 0x1ce1f0a1cfdc8a290468929186891ee5f8b1ef9c0b21046112118611, 0x1cf1d0a1cede8a2910689290c6891ef5d8b1ee9e0b2110611210c611, 0x1ce5f8a1cf9c0a2900689291c6891ee1f0b1efdc8b2100611211c611]⟩,
  ⟨3, [0, 16, 16, 1, 16, 3, 2, 16, 4, 16, 16, 5, 16, 7, 6, 16], 0x818f02c204808700c200, #[0x4e8cc0a307510a248c68924586894e8cb8b2e7510b228c6102254610, 0x4e98b0a2c8588a2498689245c6894e98a8b2a8590b22986102260610, 0x4e90b8a2e7988a249068924546894e90c0b307990b22906102258610, 0x4e94a8a2a80f8a249468924606894e94b0b2c80f8b2294610225c610, 0x608cc0a307510a248c68924586895e8cb8b2e7510b228c6102254610, 0x6098b0a2c8570a2498689245c6895e98a8b2a8570b22986102260610, 0x6090b8a2e7970a249068924546895e90c0b307970b22906102258610, 0x6094a8a2a80f8a249468924606895e94b0b2c80f8b2294610225c610, 0x508cc0a307510a248c6892458689508cb8b2e7510b228c6102254610, 0x5098b0a2c8590a2498689245c6895098a8b2a8588b22986102260610, 0x5090b8a2e7990a249068924546895090c0b307988b22906102258610, 0x5094a8a2a80f8a249468924606895094b0b2c80f8b2294610225c610, 0x5e8cc0a307510a248c6892458689608cb8b2e7510b228c6102254610, 0x5e98b0a2c8568a2498689245c6896098a8b2a8568b22986102260610, 0x5e90b8a2e7968a249068924546896090c0b307968b22906102258610, 0x5e94a8a2a80f8a249468924606896094b0b2c80f8b2294610225c610]⟩,
  ⟨3, [0, 16, 16, 1, 16, 3, 2, 16, 16, 5, 4, 16, 6, 16, 16, 7], 0x3c206810b0808700c200, #[0x3038d0a3438c0a287068928586892e3cc8b323cb8b2640615264061b, 0x3838b0a2c38e0a285c6892864689363ca8b2a3cd8b264061a2640618, 0x2e38c8a3238b8a286c6892854689303cd0b343cc0b2640616264061c, 0x3638a8a2a38d8a28606892868689383cb0b2c3ce0b26406192640617, 0x3038d0a3438c0a287068928586892e3cc8b323cb8b2640615264061b, 0x3838b0a2c38e0a285c6892864689363ca8b2a3cd8b264061a2640618, 0x2e38c8a3238b8a286c6892854689303cd0b343cc0b2640616264061c, 0x3638a8a2a38d8a28606892868689383cb0b2c3ce0b26406192640617, 0x3038d0a3438c0a287068928586892e3cc8b323cb8b2640615264061b, 0x3838b0a2c38e0a285c6892864689363ca8b2a3cd8b264061a2640618, 0x2e38c8a3238b8a286c6892854689303cd0b343cc0b2640616264061c, 0x3638a8a2a38d8a28606892868689383cb0b2c3ce0b26406192640617, 0x3038d0a3438c0a287068928586892e3cc8b323cb8b2640615264061b, 0x3838b0a2c38e0a285c6892864689363ca8b2a3cd8b264061a2640618, 0x2e38c8a3238b8a286c6892854689303cd0b343cc0b2640616264061c, 0x3638a8a2a38d8a28606892868689383cb0b2c3ce0b26406192640617]⟩,
  ⟨3, [16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7], 0x39a102921018a1008210, #[0x52a4d18346142852a4e16385942852a4c97325d42852a4d953655428, 0x52a4b1c2c7142852a4b992e6542852a4a9b2a6d42852a4c1a3069428, 0x52a4c97325d42852a4d95365542852a4d18346142852a4e163859428, 0x52a4a9b2a6d42852a4c1a306942852a4b1c2c7142852a4b992e65428, 0x5ab4d183461ebb5ab4e163859f385ab4c97325de3a5ab4d953655fb9, 0x5ab4b1c2c71c3e5ab4b992e65d3c5ab4a9b2a6dcbf5ab4c1a3069dbd, 0x5ab4c97325de3a5ab4d953655fb95ab4d183461ebb5ab4e163859f38, 0x5ab4a9b2a6dcbf5ab4c1a3069dbd5ab4b1c2c71c3e5ab4b992e65d3c, 0x54a8d1834613a754a8e1638593a754a8c97325d3a754a8d9536553a7, 0x54a8b1c2c713a754a8b992e653a754a8a9b2a6d3a754a8c1a30693a7, 0x54a8c97325d3a754a8d9536553a754a8d1834613a754a8e1638593a7, 0x54a8a9b2a6d3a754a8c1a30693a754a8b1c2c713a754a8b992e653a7, 0x5cb8d183461e3a5cb8e163859fb95cb8c97325debb5cb8d953655f38, 0x5cb8b1c2c71cbf5cb8b992e65dbd5cb8a9b2a6dc3e5cb8c1a3069d3c, 0x5cb8c97325debb5cb8d953655f385cb8d183461e3a5cb8e163859fb9, 0x5cb8a9b2a6dc3e5cb8c1a3069d3c5cb8b1c2c71cbf5cb8b992e65dbd]⟩,
  ⟨3, [16, 16, 0, 1, 16, 16, 2, 3, 4, 5, 16, 16, 6, 7, 16, 16], 0x840e6840a418a1008210, #[0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387, 0xe1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩,
  ⟨3, [16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7, 16, 16], 0x840e6292108406208210, #[0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183, 0x60c183060c183060c183060c183060c183060c183060c183060c183]⟩,
  ⟨3, [16, 16, 0, 1, 2, 3, 16, 16, 4, 5, 16, 16, 16, 16, 6, 7], 0x39a10840a48406208210, #[0x7c8dc236275b1d688d8237a75d9d7e8dca36475a9d668d7a37875d1d, 0x747de1f6285b21687d81f7085f21767de9f6485aa1667d79f7285fa1, 0x7e89ca26279b1e68898227879d1e7c89c226479a9e66897a27a79d9e, 0x7695ea56281b2068958257281fa07495e256481aa066957a57081f20, 0x608da237675e9d728dfa36a7591d5e8d9a37475e1d708df236c7589d, 0x607da1f7c85c217a7dd9f6a859215e7d99f7e85ca1787dd1f6c858a1, 0x6089a227479e1e7089f226a7991e5e899a27679e9e7289fa26c7989e, 0x6095a257e81ca07895d256a819205e959a57c81c207a95da56c818a0, 0x7e8dca36475a9d668d7a37875d1d7c8dc236275b1d688d8237a75d9d, 0x767de9f6485aa1667d79f7285fa1747de1f6285b21687d81f7085f21, 0x7c89c226479a9e66897a27a79d9e7e89ca26279b1e68898227879d1e, 0x7495e256481aa066957a57081f207695ea56281b2068958257281fa0, 0x5e8d9a37475e1d708df236c7589d608da237675e9d728dfa36a7591d, 0x5e7d99f7e85ca1787dd1f6c858a1607da1f7c85c217a7dd9f6a85921, 0x5e899a27679e9e7289fa26c7989e6089a227479e1e7089f226a7991e, 0x5e959a57c81c207a95da56c818a06095a257e81ca07895d256a81920]⟩,
  ⟨3, [16, 1, 0, 16, 16, 3, 2, 16, 16, 5, 4, 16, 16, 7, 6, 16], 0x818f0810b08087080030, #[0x52a478a50a078a2844689284468952a470b50a070b2648634264862f, 0x52a478a50a078a2844689284468952a470b50a070b2648634264862f, 0x52a478a50a078a2844689284468952a470b50a070b2648634264862f, 0x52a478a50a078a2844689284468952a470b50a070b2648634264862f, 0x60cc78a58b078a284468928446895ed070b58b070b264862d2648635, 0x60cc78a58b078a284468928446895ed070b58b070b264862d2648635, 0x60cc78a58b078a284468928446895ed070b58b070b264862d2648635, 0x60cc78a58b078a284468928446895ed070b58b070b264862d2648635, 0x54a878a4e9c78a2844689284468954a870b4e9c70b26486332648630, 0x54a878a4e9c78a2844689284468954a870b4e9c70b26486332648630, 0x54a878a4e9c78a2844689284468954a870b4e9c70b26486332648630, 0x54a878a4e9c78a2844689284468954a870b4e9c70b26486332648630, 0x5ed078a56ac78a2844689284468960cc70b56ac70b264862e2648636, 0x5ed078a56ac78a2844689284468960cc70b56ac70b264862e2648636, 0x5ed078a56ac78a2844689284468960cc70b56ac70b264862e2648636, 0x5ed078a56ac78a2844689284468960cc70b56ac70b264862e2648636]⟩,
  ⟨3, [16, 1, 0, 16, 16, 3, 2, 16, 4, 16, 16, 5, 6, 16, 16, 7], 0x3c2062c2048087080030, #[0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨3, [16, 1, 0, 16, 2, 16, 16, 3, 16, 5, 4, 16, 6, 16, 16, 7], 0x3c206810b01c20280030, #[0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨3, [16, 1, 0, 16, 2, 16, 16, 3, 4, 16, 16, 5, 16, 7, 6, 16], 0x818f02c2041c20280030, #[0x2e3cd0a343cb8a284068928406893038c8b3238c0b2670615265461c, 0x363cb0a2c3cd8a284068928406893838a8b2a38e0b265c61a2668617, 0x303cc8a323cc0a284068928406892e38d0b3438b8b266c616265861b, 0x383ca8a2a3ce0a284068928406893638b0b2c38d8b26606192664618, 0x2e3cd0a343cb8a284068928406893038c8b3238c0b2670615265461c, 0x363cb0a2c3cd8a284068928406893838a8b2a38e0b265c61a2668617, 0x303cc8a323cc0a284068928406892e38d0b3438b8b266c616265861b, 0x383ca8a2a3ce0a284068928406893638b0b2c38d8b26606192664618, 0x2e3cd0a343cb8a284068928406893038c8b3238c0b2670615265461c, 0x363cb0a2c3cd8a284068928406893838a8b2a38e0b265c61a2668617, 0x303cc8a323cc0a284068928406892e38d0b3438b8b266c616265861b, 0x383ca8a2a3ce0a284068928406893638b0b2c38d8b26606192664618, 0x2e3cd0a343cb8a284068928406893038c8b3238c0b2670615265461c, 0x363cb0a2c3cd8a284068928406893838a8b2a38e0b265c61a2668617, 0x303cc8a323cc0a284068928406892e38d0b3438b8b266c616265861b, 0x383ca8a2a3ce0a284068928406893638b0b2c38d8b26606192664618]⟩,
  ⟨3, [0, 16, 1, 16, 2, 16, 3, 16, 4, 16, 5, 16, 6, 16, 7, 16], 0x81e068160480e0280600, #[0x427d3294c9d09f44794a44e9111e41152a94a9d04382754a34e8e39d, 0x3c89229489cf228a814a54e961a03b051a9469cec73e854a64e98fa1, 0x41152a94a9d04382754a34e8e39d427d3294c9d09f44794a44e9111e, 0x3b051a9469cec73e854a64e98fa13c89229489cf228a814a54e961a0, 0x427d3474d0509f447a124889111e40b92c64b0102c5c761a38a8d61d, 0x3c892424910f225c8232580956203ab91c34714eac3e863a68298fa1, 0x40b92c64b0102c5c761a38a8d61d427d3474d0509f447a124889111e, 0x3ab91c34714eac3e863a68298fa13c892424910f225c823258095620, 0x427d32a4ca109f4479524509111e41112aa4aa10428075523508e31d, 0x3c8922a48a0f22888152550961203b011aa46a0ec63e855265098fa1, 0x41112aa4aa10428075523508e31d427d32a4ca109f4479524509111e, 0x3b011aa46a0ec63e855265098fa13c8922a48a0f2288815255096120, 0x427d3464d0109f447a1a48a9111e40b52c74b0502b5a76123888d59d, 0x3c892434914f225a823a582955a03ab51c24710eab3e863268098fa1, 0x40b52c74b0502b5a76123888d59d427d3464d0109f447a1a48a9111e, 0x3ab51c24710eab3e863268098fa13c892434914f225a823a582955a0]⟩,
  ⟨3, [0, 16, 1, 16, 2, 16, 3, 16, 16, 4, 16, 5, 16, 6, 16, 7], 0x3c0d02c09080e0280600, #[0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285, 0xa142850a142850a142850a142850a142850a142850a142850a14285]⟩,
  ⟨3, [0, 16, 1, 16, 16, 2, 16, 3, 4, 16, 5, 16, 16, 6, 16, 7], 0x3c0d0816041c05080600, #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]⟩,
  ⟨3, [0, 16, 1, 16, 16, 2, 16, 3, 16, 4, 16, 5, 6, 16, 7, 16], 0x81e062c0901c05080600, #[0x86558953714db1665581536ccdb084559153710db2685579536d0daf, 0x8e6989a3104c31666981a30ccc308c6991a3100c32686979a30d0c2f, 0x84598963910e31665981638cce3086599163914e32685979638d0e2f, 0x8c658992f00bb166658192eccbb08e659192f04bb268657992ed0baf, 0x605599536c0db3645611536c8dc45e55a1536bcdb4625619536c4dc5, 0x606999a30c0c33646a31a30c8c405e69a1a30bcc34626a39a30c4c41, 0x605999638c0e33645a19638c8e455e59a1638bce34625a11638c4e44, 0x60659992ec0bb364663992ec8bc15e65a192ebcbb462663192ec4bc0, 0x84559153710db2685579536d0daf86558953714db1665581536ccdb0, 0x8c6991a3100c32686979a30d0c2f8e6989a3104c31666981a30ccc30, 0x86599163914e32685979638d0e2f84598963910e31665981638cce30, 0x8e659192f04bb268657992ed0baf8c658992f00bb166658192eccbb0, 0x5e55a1536bcdb4625619536c4dc5605599536c0db3645611536c8dc4, 0x5e69a1a30bcc34626a39a30c4c41606999a30c0c33646a31a30c8c40, 0x5e59a1638bce34625a11638c4e44605999638c0e33645a19638c8e45, 0x5e65a192ebcbb462663192ec4bc060659992ec0bb364663992ec8bc1]⟩,
  ⟨3, [0, 16, 16, 1, 2, 16, 16, 3, 4, 16, 16, 5, 6, 16, 16, 7], 0x3c2062c2041c2020c200, #[0x52a470a4e9c70a2848689284868952a478b4e9c78b2644633264462f, 0x52a470a4e9c70a2848689284868952a478b4e9c78b2644633264462f, 0x52a470a4e9c70a2848689284868952a478b4e9c78b2644633264462f, 0x52a470a4e9c70a2848689284868952a478b4e9c78b2644633264462f, 0x60d070a58b070a284868928486895ecc78b58b078b264462e2644636, 0x60d070a58b070a284868928486895ecc78b58b078b264462e2644636, 0x60d070a58b070a284868928486895ecc78b58b078b264462e2644636, 0x60d070a58b070a284868928486895ecc78b58b078b264462e2644636, 0x54a870a50a070a2848689284868954a878b50a078b26446342644630, 0x54a870a50a070a2848689284868954a878b50a078b26446342644630, 0x54a870a50a070a2848689284868954a878b50a078b26446342644630, 0x54a870a50a070a2848689284868954a878b50a078b26446342644630, 0x5ecc70a56ac70a2848689284868960d078b56ac78b264462d2644635, 0x5ecc70a56ac70a2848689284868960d078b56ac78b264462d2644635, 0x5ecc70a56ac70a2848689284868960d078b56ac78b264462d2644635, 0x5ecc70a56ac70a2848689284868960d078b56ac78b264462d2644635]⟩,
  ⟨3, [0, 16, 16, 1, 2, 16, 16, 3, 16, 4, 5, 16, 16, 6, 7, 16], 0x81cd0814901c2020c200, #[0x7a2873d742873a291c68929006897a2c7bd742c7ba21186112104611, 0x70287387e2873f29086892914689702c7b87e2c7bf210c6112110611, 0x782873c762873b29186892904689782c7bc762c7bb211c6112100611, 0x72287397c2873e290c6892910689722c7b97c2c7be21086112114611, 0x7c2873e72287392910689290c6897c2c7be722c7b921146112108611, 0x742873a7a2873d2900689291c689742c7ba7a2c7bd21046112118611, 0x7e2873f7028738291468929086897e2c7bf702c7b82110611210c611, 0x762873b782873c29046892918689762c7bb782c7bc2100611211c611, 0x782873c762873b29186892904689782c7bc762c7bb211c6112100611, 0x72287397c2873e290c6892910689722c7b97c2c7be21086112114611, 0x7a2873d742873a291c68929006897a2c7bd742c7ba21186112104611, 0x70287387e2873f29086892914689702c7b87e2c7bf210c6112110611, 0x7e2873f7028738291468929086897e2c7bf702c7b82110611210c611, 0x762873b782873c29046892918689762c7bb782c7bc2100611211c611, 0x7c2873e72287392910689290c6897c2c7be722c7b921146112108611, 0x742873a7a2873d2900689291c689742c7ba7a2c7bd21046112118611]⟩,
  ⟨3, [0, 16, 16, 1, 16, 2, 3, 16, 4, 16, 16, 5, 16, 6, 7, 16], 0x81cd02c20480c500c200, #[0x42545154c9c51f2454689249068940545954a9c5b22254610228c610, 0x3c60518489c522246068924946893a60598469c5b222606102298610, 0x40585164a9c5312458689248c68942585964c9c59f22586102290610, 0x3a5c517469c531245c68924986893c5c597489c5a2225c6102294610, 0x42545154cc051f2454689249068940545954abc5ae2254610228c610, 0x3c6051848c0522246068924946893a6059846bc5ae22606102298610, 0x40585164ac052e2458689248c68942585964cbc59f22586102290610, 0x3a5c51746c052e245c68924986893c5c59748bc5a2225c6102294610, 0x42545154ca051f2454689249068940545954aa05b12254610228c610, 0x3c6051848a0522246068924946893a6059846a05b122606102298610, 0x40585164aa05322458689248c68942585964ca059f22586102290610, 0x3a5c51746a0532245c68924986893c5c59748a05a2225c6102294610, 0x42545154cbc51f2454689249068940545954ac05ad2254610228c610, 0x3c6051848bc522246068924946893a6059846c05ad22606102298610, 0x40585164abc52d2458689248c68942585964cc059f22586102290610, 0x3a5c51746bc52d245c68924986893c5c59748c05a2225c6102294610]⟩,
  ⟨3, [0, 16, 16, 1, 16, 2, 3, 16, 16, 4, 5, 16, 6, 16, 16, 7], 0x3c2068149080c500c200, #[0x1454715146c71b2854689286c6891654795166c79b2640615264061b, 0x146871a146071828686892860689166879a1660798264061a2640618, 0x1458716147071c285868928706891658796167079c2640616264061c, 0x1464719145c7172864689285c6891664799165c79726406192640617, 0x1454715146c71b2854689286c6891654795166c79b2640615264061b, 0x146871a146071828686892860689166879a1660798264061a2640618, 0x1458716147071c285868928706891658796167079c2640616264061c, 0x1464719145c7172864689285c6891664799165c79726406192640617, 0x1454715146c71b2854689286c6891654795166c79b2640615264061b, 0x146871a146071828686892860689166879a1660798264061a2640618, 0x1458716147071c285868928706891658796167079c2640616264061c, 0x1464719145c7172864689285c6891664799165c79726406192640617, 0x1454715146c71b2854689286c6891654795166c79b2640615264061b, 0x146871a146071828686892860689166879a1660798264061a2640618, 0x1458716147071c285868928706891658796167079c2640616264061c, 0x1464719145c7172864689285c6891664799165c79726406192640617]⟩
]

private def chartsPart22 : List Chart_B6 := [
  ⟨3, [16, 0, 16, 1, 16, 2, 16, 3, 16, 4, 16, 5, 16, 6, 16, 7], 0x3c0d02c0901c0500c010, #[0x427d32a4c9d09f44795244e9111e41112aa4a9d04380755234e8e39d, 0x3c8922a489cf2288815254e961a03b011aa469cec73e855264e98fa1, 0x41112aa4a9d04380755234e8e39d427d32a4c9d09f44795244e9111e, 0x3b011aa469cec73e855264e98fa13c8922a489cf2288815254e961a0, 0x427d3474d0109f447a1248a9111e40b52c64b0502b5a761a3888d59d, 0x3c892424914f225a8232582955a03ab51c34710eab3e863a68098fa1, 0x40b52c64b0502b5a761a3888d59d427d3474d0109f447a1248a9111e, 0x3ab51c34710eab3e863a68098fa13c892424914f225a8232582955a0, 0x427d3294ca109f44794a4509111e41152a94aa104282754a3508e31d, 0x3c8922948a0f228a814a550961203b051a946a0ec63e854a65098fa1, 0x41152a94aa104282754a3508e31d427d3294ca109f44794a4509111e, 0x3b051a946a0ec63e854a65098fa13c8922948a0f228a814a55096120, 0x427d3464d0509f447a1a4889111e40b92c74b0102c5c761238a8d61d, 0x3c892434910f225c823a580956203ab91c24714eac3e863268298fa1, 0x40b92c74b0102c5c761238a8d61d427d3464d0509f447a1a4889111e, 0x3ab91c24714eac3e863268298fa13c892434910f225c823a58095620]⟩,
  ⟨3, [16, 0, 16, 1, 16, 2, 16, 3, 4, 16, 5, 16, 6, 16, 7, 16], 0x81e06816041c0500c010, #[0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306, 0xc183060c183060c183060c183060c183060c183060c183060c18306]⟩,
  ⟨3, [16, 0, 16, 1, 2, 16, 3, 16, 16, 4, 16, 5, 6, 16, 7, 16], 0x81e062c09080e020c010, #[0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081, 0x2040810204081020408102040810204081020408102040810204081]⟩,
  ⟨3, [16, 0, 16, 1, 2, 16, 3, 16, 4, 16, 5, 16, 16, 6, 16, 7], 0x3c0d08160480e020c010, #[0x86558953910e31685581538d0e3084559153914e32665579538cce2f, 0x8e6989a2f00bb1686981a2ed0bb08c6991a2f04bb2666979a2eccbaf, 0x84598963714db1685981636d0db086599163710db2665979636ccdaf, 0x8c658993104c31686581930d0c308e659193100c32666579930ccc2f, 0x6055a1538c0e34645611538c8e455e5599538bce33625619538c4e44, 0x6069a1a2ec0bb4646a31a2ec8bc15e6999a2ebcbb3626a39a2ec4bc0, 0x6059a1636c0db4645a19636c8dc45e5999636bcdb3625a11636c4dc5, 0x6065a1930c0c34646639930c8c405e6599930bcc33626631930c4c41, 0x84559153914e32665579538cce2f86558953910e31685581538d0e30, 0x8c6991a2f04bb2666979a2eccbaf8e6989a2f00bb1686981a2ed0bb0, 0x86599163710db2665979636ccdaf84598963714db1685981636d0db0, 0x8e659193100c32666579930ccc2f8c658993104c31686581930d0c30, 0x5e5599538bce33625619538c4e446055a1538c0e34645611538c8e45, 0x5e6999a2ebcbb3626a39a2ec4bc06069a1a2ec0bb4646a31a2ec8bc1, 0x5e5999636bcdb3625a11636c4dc56059a1636c0db4645a19636c8dc4, 0x5e6599930bcc33626631930c4c416065a1930c0c34646639930c8c40]⟩,
  ⟨3, [16, 0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7, 16], 0x81cd08149080c5080410, #[0x54a870b4e9c70b2844689284468954a878a4e9c78a2648634264862f, 0x54a870b4e9c70b2844689284468954a878a4e9c78a2648634264862f, 0x54a870b4e9c70b2844689284468954a878a4e9c78a2648634264862f, 0x54a870b4e9c70b2844689284468954a878a4e9c78a2648634264862f, 0x60cc70b56ac70b284468928446895ed078a56ac78a264862d2648635, 0x60cc70b56ac70b284468928446895ed078a56ac78a264862d2648635, 0x60cc70b56ac70b284468928446895ed078a56ac78a264862d2648635, 0x60cc70b56ac70b284468928446895ed078a56ac78a264862d2648635, 0x52a470b50a070b2844689284468952a478a50a078a26486332648630, 0x52a470b50a070b2844689284468952a478a50a078a26486332648630, 0x52a470b50a070b2844689284468952a478a50a078a26486332648630, 0x52a470b50a070b2844689284468952a478a50a078a26486332648630, 0x5ed070b58b070b2844689284468960cc78a58b078a264862e2648636, 0x5ed070b58b070b2844689284468960cc78a58b078a264862e2648636, 0x5ed070b58b070b2844689284468960cc78a58b078a264862e2648636, 0x5ed070b58b070b2844689284468960cc78a58b078a264862e2648636]⟩,
  ⟨3, [16, 0, 1, 16, 16, 2, 3, 16, 4, 16, 16, 5, 6, 16, 16, 7], 0x3c2062c20480c5080410, #[0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408, 0x10204081020408102040810204081020408102040810204081020408]⟩,
  ⟨3, [16, 0, 1, 16, 2, 16, 16, 3, 16, 4, 5, 16, 6, 16, 16, 7], 0x3c206814901c20280410, #[0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204, 0x8102040810204081020408102040810204081020408102040810204]⟩,
  ⟨3, [16, 0, 1, 16, 2, 16, 16, 3, 4, 16, 16, 5, 16, 6, 7, 16], 0x81cd02c2041c20280410, #[0x1654715167071c284068928406891454795147079c2654615267061c, 0x166871a165c71728406892840689146879a145c797266861a265c617, 0x1658716166c71b284068928406891458796146c79b2658616266c61b, 0x16647191660718284068928406891464799146079826646192660618, 0x1654715167071c284068928406891454795147079c2654615267061c, 0x166871a165c71728406892840689146879a145c797266861a265c617, 0x1658716166c71b284068928406891458796146c79b2658616266c61b, 0x16647191660718284068928406891464799146079826646192660618, 0x1654715167071c284068928406891454795147079c2654615267061c, 0x166871a165c71728406892840689146879a145c797266861a265c617, 0x1658716166c71b284068928406891458796146c79b2658616266c61b, 0x16647191660718284068928406891464799146079826646192660618, 0x1654715167071c284068928406891454795147079c2654615267061c, 0x166871a165c71728406892840689146879a145c797266861a265c617, 0x1658716166c71b284068928406891458796146c79b2658616266c61b, 0x16647191660718284068928406891464799146079826646192660618]⟩
]

private def fullChart : Chart_B6 :=
  ⟨4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], 0x7b9ac5a928398a418820, #[0x6070a8c3831815249d393464c9232470a93384c9158ebda0c3a3201d, 0x82cd80c3a3231d2470a93384c91524a5493464c9236870a8c3831a15, 0x322c7181c64c0b4e9d3a7469d3a332fdc183a64c1d622c7471d0188b, 0x822c7321cca30b32e5f183a64c1d52a54a946a54a3322c7181c64c0b, 0x5e2480d2035789229d39446508a3226cb1436508968e2480d2036009, 0x822480d2036309226cb14365089622a549446508a3662480d2035989, 0x34287971e68b8a4e9d3a7469d3a334f9c973a68b9d64287c71f0190a, 0x82287b11ec630a34e1f973a68b9d52a54a946a54a334287971e68b8a, 0x1470a8f383c5154a9d3a54e9d3a74070aa038f1d9514ca20f863c532, 0x150988f623c5454070aa038e9e954aa54a552a54a91470a8f383c515, 0x32c06181864c304a489a5269d39232489982664c12411062018d17c3, 0x410862018c19c532489982664c124a489a526a549232d06181864c34, 0x166cb0e36385964a9d3a54e9d3a7406cb2036f5d1616c620e86385b1, 0x170990e64385c5406cb2036ede164aa54a552a54a9166cb0e3638596, 0x12bc6901a404af4a44a25289d3913444a172868b9113106901a404c3, 0x13086901a404c53444a172868b914a44a2528a549112cc6901a404b3, 0x5e2480d2035789229d39448508a42270a943850895442480d2036089, 0x442480d20363892270a94385089522a549448508a4662480d2035989, 0x32287981e64c0a4e9d3a7489d3a432fdc183c64c1e44287a21f0590a, 0x44287a21ec638a32e5f183c64c1e52a54a948a54a432287981e64c0a, 0x606cb0c3631816249d393484c924246cb13364c91644bda0c3c3209e, 0x44cd80c3c3239e246cb13364c91624a5493484c924686cb0c3631a16, 0x342c7171c68b8b4e9d3a7489d3a434f9c973c68b9e442c7221d0588b, 0x442c7221cca38b34e1f973c68b9e52a54a948a54a4342c7171c68b8b, 0x1670a8e38385954c9d3a64e9d3a74270aa138f1d9516c628e3e3859f, 0x170d90e3e3859f4270aa138e9e954ca54a652a54a91670a8e3838595, 0x12bc6901a404af4c44a26289d3913244a182864c1113146901a4049f, 0x130c6901a4049f3244a182864c114c44a2628a549112cc6901a404b3, 0x146cb0f363c5164c9d3a64e9d3a7426cb2136f5d1614ca28f3e3c51f, 0x150d88f3e3c51f426cb2136ede164ca54a652a54a9146cb0f363c516, 0x34c06171868bb04c489a6269d39234489972668b92431462118d179f, 0x430c62118c199f34489972668b924c489a626a549234d06171868bb4, 0x605cd0c2e3181a249d3934c4c926245cd132e4c91a3ebda0c42322a1, 0x3ecd80c42321a1245cd132e4c91a24a54934c4c926685cd0c2e31a1a, 0x2a2c71c1c54e0b4e9d3a74c9d3a62aede1c4254e213e2c71f1d1588b, 0x3e2c71f1cca18b2af5d1c4254e2152a54a94ca54a62a2c71c1c54e0b, 0x5e2480d2035789229d3944c508a62260c9430508993e2480d2036289, 0x3e2480d20361892260c94305089922a54944c508a6662480d2035989, 0x2c2879b1e58d8a4e9d3a74c9d3a62ce9e9b4258da13e2879f1f1590a, 0x3e2879f1ec618a2cf1d9b4258da152a54a94ca54a62c2879b1e58d8a, 0x145cd0f2e3c51a469d3a34e9d3a73a5cd1d2ee5f1a14ca00f8e3c532, 0x151988f623c5413a5cd1d2efdc1a46a54a352a54a9145cd0f2e3c51a, 0x2ac061c1854e3046489a3269d3922a4899c2654e123b0061d18d17c7, 0x3b1861d18c19c12a4899c2654e1246489a326a54922ad061c1854e34, 0x1660c8e3038599469d3a34e9d3a73a60c9d30e1f9916c600e8e385b1, 0x171990e64385c13a60c9d30f9c9946a54a352a54a91660c8e3038599, 0x12bc6901a404af4644a23289d3912c44a1b2858d9113006901a404c7, 0x13186901a404c12c44a1b2858d914644a2328a549112cc6901a404b3, 0x5e2480d2035789229d3944a508a5225cd142e5089a862480d2036209, 0x8a2480d2036109225cd142e5089a22a54944a508a5662480d2035989, 0x2a2879c1e54e0a4e9d3a74a9d3a52aede1c4054e2064287c31f1190a, 0x8a287b11ec610a2af5d1c4054e2052a54a94aa54a52a2879c1e54e0a, 0x6060c8c3031819249d3934a4c9252460c93304c91986bda0c4032220, 0x8acd80c40321202460c93304c91924a54934a4c9256860c8c3031a19, 0x2c2c71b1c58d8b4e9d3a74a9d3a52ce9e9b4058da0622c7431d1188b, 0x8a2c7321cca10b2cf1d9b4058da052a54a94aa54a52c2c71b1c58d8b, 0x165cd0e2e3859a489d3a44e9d3a73c5cd1e2ee5f1a16c608e44385a2, 0x171d90e44385a23c5cd1e2efdc1a48a54a452a54a9165cd0e2e3859a, 0x12bc6901a404af4844a24289d3912a44a1c2854e1113046901a404a2, 0x131c6901a404a22a44a1c2854e114844a2428a549112cc6901a404b3, 0x1460c8f303c519489d3a44e9d3a73c60c9e30e1f9914ca08f443c522, 0x151d88f443c5223c60c9e30f9c9948a54a452a54a91460c8f303c519, 0x2cc061b1858db048489a4269d3922c4899b2658d923d0461e18d17a2, 0x3d1c61e18c19a22c4899b2658d9248489a426a54922cd061b1858db4, 0x606cb0c3631816249d393484c924246cb13364c91644bda0c3c3209e, 0x44cd80c3c3239e246cb13364c91624a5493484c924686cb0c3631a16, 0x342c7171c68b8b4e9d3a7489d3a434f9c973c68b9e442c7221d0588b, 0x442c7221cca38b34e1f973c68b9e52a54a948a54a4342c7171c68b8b, 0x5e2480d2035789229d39448508a42270a943850895442480d2036089, 0x442480d20363892270a94385089522a549448508a4662480d2035989, 0x32287981e64c0a4e9d3a7489d3a432fdc183c64c1e44287a21f0590a, 0x44287a21ec638a32e5f183c64c1e52a54a948a54a432287981e64c0a, 0x146cb0f363c5164c9d3a64e9d3a7426cb2136f5d1614ca28f3e3c51f, 0x150d88f3e3c51f426cb2136ede164ca54a652a54a9146cb0f363c516, 0x34c06171868bb04c489a6269d39234489972668b92431462118d179f, 0x430c62118c199f34489972668b924c489a626a549234d06171868bb4, 0x1670a8e38385954c9d3a64e9d3a74270aa138f1d9516c628e3e3859f, 0x170d90e3e3859f4270aa138e9e954ca54a652a54a91670a8e3838595, 0x12bc6901a404af4c44a26289d3913244a182864c1113146901a4049f, 0x130c6901a4049f3244a182864c114c44a2628a549112cc6901a404b3, 0x5e2480d2035789229d39446508a3226cb1436508968e2480d2036009, 0x822480d2036309226cb14365089622a549446508a3662480d2035989, 0x34287971e68b8a4e9d3a7469d3a334f9c973a68b9d64287c71f0190a, 0x82287b11ec630a34e1f973a68b9d52a54a946a54a334287971e68b8a, 0x6070a8c3831815249d393464c9232470a93384c9158ebda0c3a3201d, 0x82cd80c3a3231d2470a93384c91524a5493464c9236870a8c3831a15, 0x322c7181c64c0b4e9d3a7469d3a332fdc183a64c1d622c7471d0188b, 0x822c7321cca30b32e5f183a64c1d52a54a946a54a3322c7181c64c0b, 0x166cb0e36385964a9d3a54e9d3a7406cb2036f5d1616c620e86385b1, 0x170990e64385c5406cb2036ede164aa54a552a54a9166cb0e3638596, 0x12bc6901a404af4a44a25289d3913444a172868b9113106901a404c3, 0x13086901a404c53444a172868b914a44a2528a549112cc6901a404b3, 0x1470a8f383c5154a9d3a54e9d3a74070aa038f1d9514ca20f863c532, 0x150988f623c5454070aa038e9e954aa54a552a54a91470a8f383c515, 0x32c06181864c304a489a5269d39232489982664c12411062018d17c3, 0x410862018c19c532489982664c124a489a526a549232d06181864c34, 0x6060c8c3031819249d3934a4c9252460c93304c91986bda0c4032220, 0x8acd80c40321202460c93304c91924a54934a4c9256860c8c3031a19, 0x2c2c71b1c58d8b4e9d3a74a9d3a52ce9e9b4058da0622c7431d1188b, 0x8a2c7321cca10b2cf1d9b4058da052a54a94aa54a52c2c71b1c58d8b, 0x5e2480d2035789229d3944a508a5225cd142e5089a862480d2036209, 0x8a2480d2036109225cd142e5089a22a54944a508a5662480d2035989, 0x2a2879c1e54e0a4e9d3a74a9d3a52aede1c4054e2064287c31f1190a, 0x8a287b11ec610a2af5d1c4054e2052a54a94aa54a52a2879c1e54e0a, 0x1460c8f303c519489d3a44e9d3a73c60c9e30e1f9914ca08f443c522, 0x151d88f443c5223c60c9e30f9c9948a54a452a54a91460c8f303c519, 0x2cc061b1858db048489a4269d3922c4899b2658d923d0461e18d17a2, 0x3d1c61e18c19a22c4899b2658d9248489a426a54922cd061b1858db4, 0x165cd0e2e3859a489d3a44e9d3a73c5cd1e2ee5f1a16c608e44385a2, 0x171d90e44385a23c5cd1e2efdc1a48a54a452a54a9165cd0e2e3859a, 0x12bc6901a404af4844a24289d3912a44a1c2854e1113046901a404a2, 0x131c6901a404a22a44a1c2854e114844a2428a549112cc6901a404b3, 0x5e2480d2035789229d3944c508a62260c9430508993e2480d2036289, 0x3e2480d20361892260c94305089922a54944c508a6662480d2035989, 0x2c2879b1e58d8a4e9d3a74c9d3a62ce9e9b4258da13e2879f1f1590a, 0x3e2879f1ec618a2cf1d9b4258da152a54a94ca54a62c2879b1e58d8a, 0x605cd0c2e3181a249d3934c4c926245cd132e4c91a3ebda0c42322a1, 0x3ecd80c42321a1245cd132e4c91a24a54934c4c926685cd0c2e31a1a, 0x2a2c71c1c54e0b4e9d3a74c9d3a62aede1c4254e213e2c71f1d1588b, 0x3e2c71f1cca18b2af5d1c4254e2152a54a94ca54a62a2c71c1c54e0b, 0x1660c8e3038599469d3a34e9d3a73a60c9d30e1f9916c600e8e385b1, 0x171990e64385c13a60c9d30f9c9946a54a352a54a91660c8e3038599, 0x12bc6901a404af4644a23289d3912c44a1b2858d9113006901a404c7, 0x13186901a404c12c44a1b2858d914644a2328a549112cc6901a404b3, 0x145cd0f2e3c51a469d3a34e9d3a73a5cd1d2ee5f1a14ca00f8e3c532, 0x151988f623c5413a5cd1d2efdc1a46a54a352a54a9145cd0f2e3c51a, 0x2ac061c1854e3046489a3269d3922a4899c2654e123b0061d18d17c7, 0x3b1861d18c19c12a4899c2654e1246489a326a54922ad061c1854e34, 0x8a70a8c383211524c6293464c9232470a93384c9156af9c8c3a31a9d, 0x5cb970c3a3171d2470a93384c915250d913464c9238670a8c3832215, 0x322c7181c64c0b60f1db346cd82332b16183a64c1d782c73b1cf1d8b, 0x5c2c72e1cb970b32cd8183a64c1d68e9eaf46bda23322c7181c64c0b, 0x8a2480d203610922ca29446508a3226cb1436508966c2480d2035b09, 0x5c2480d2035709226cb143650896230d89446508a3862480d2036209, 0x34287971e68b8a5ef5d3446d17a334b16173a68b9d7a287ba1ef5d0a, 0x5c287ae1eb970a34d17973a68b9d66ede3046c19a334287971e68b8a, 0x1470a8f383c5154abda2568f9caf4070aa038b161514f9c8f7c3c539, 0x14b970f5c3c52e4070aa038bda154acd82560e1fb31470a8f383c515, 0x331c6181864c404a489a5270189232489982664c1240d462018f1db5, 0x40b862018b972e32489982664c124a489a526ca31233046181864c46, 0x166cb0e36385964ac19a566fdc30406cb2036b161616fdc0e7e385b8, 0x16b970e5c385ae406cb2036c19964ad17a55ee5f34166cb0e3638596, 0x131c6901a404c04a44a2529019113444a172868b9112d86901a404b6, 0x12b86901a404ae3444a172868b914a44a2528c631113046901a404c6, 0x882480d203618922ca21448508a42270a943850895442480d2035b09, 0x442480d20357092270a943850895230989448508a4842480d2036289, 0x32287981e64c0a5ef1db448d17a432b16183c64c1e44287a21ef1d8a, 0x44287a21eb970a32d17983c64c1e66e9eb048c19a432287981e64c0a, 0x886cb0c363219624c6213484c924246cb13364c91644fdc0c3c31a9e, 0x44b970c3c3171e246cb13364c9162509913484c924846cb0c3632296, 0x342c7171c68b8b60f5d3348cd82434b16173c68b9e442c7221cf5d0b, 0x442c7221cb970b34cd8173c68b9e68ede2f48bda24342c7171c68b8b, 0x1670a8e38385954cc19a666f9cb04270aa138b161516f9c8e3e3859f, 0x16b970e3e3859f4270aa138c19954cd17a65ee1fb41670a8e3838595, 0x13186901a404c14c44a2629059113244a182864c1112d86901a4049f, 0x12b86901a4049f3244a182864c114c44a2628c639113006901a404c7, 0x146cb0f363c5164cbda2668fdc2f426cb2136b161614fdc0f3e3c51f, 0x14b970f3e3c51f426cb2136bda164ccd82660e5f33146cb0f363c516, 0x35186171868bc14c489a6270589234489972668b9242d462118f5d1f, 0x42b862118b971f34489972668b924c489a626ca39235006171868bc7, 0x825cd0c2e3231a24c60934c4c926245cd132e4c91a3ee9e8c4231aa1, 0x3eb970c4231721245cd132e4c91a251d9134c4c9268e5cd0c2e3201a, 0x2a2c71c1c54e0b60e5f334ccd8262ab161c4254e213e2c71f1ce5f0b, 0x3e2c71f1cb970b2acd81c4254e2168fdc2f4cbda262a2c71c1c54e0b, 0x822480d203630922ca0944c508a62260c9430508993e2480d2035b09, 0x3e2480d20357092260c943050899231d8944c508a68e2480d2036009, 0x2c2879b1e58d8a5ee1fb44cd17a62cb161b4258da13e2879f1ee1f8a, 0x3e2879f1eb970a2cd179b4258da166f9cb04cc19a62c2879b1e58d8a, 0x145cd0f2e3c51a46bda2368e9eaf3a5cd1d2eb161a14e9e8f743c53d, 0x14b970f5c3c52e3a5cd1d2ebda1a46cd82360f1db3145cd0f2e3c51a, 0x2b0861c1854e4546489a327158922a4899c2654e123ad461d18e5f35, 0x3ab861d18b972e2a4899c2654e1246489a326ca1922b1061c1854e43, 0x1660c8e303859946c19a366ede303a60c9d30b161916ede0e76385bc, 0x16b970e5c385ae3a60c9d30c199946d17a35ef5d341660c8e3038599, 0x13086901a404c54644a2329159112c44a1b2858d9112d86901a404b6, 0x12b86901a404ae2c44a1b2858d914644a2328c619113106901a404c3, 0x802480d203638922ca0144a508a5225cd142e5089a6c2480d2035b09, 0x5c2480d2035709225cd142e5089a23198944a508a58c2480d2036089, 0x2a2879c1e54e0a5ee5f344ad17a52ab161c4054e2072287be1ee5f0a, 0x5c287ae1eb970a2ad179c4054e2066fdc304ac19a52a2879c1e54e0a, 0x8060c8c303239924c60134a4c9252460c93304c9196aede0c4031aa0, 0x5cb970c40317202460c93304c91925199134a4c9258c60c8c3032099, 0x2c2c71b1c58d8b60e1fb34acd8252cb161b4058da0702c73f1ce1f8b, 0x5c2c72e1cb970b2ccd81b4058da068f9caf4abda252c2c71b1c58d8b, 0x165cd0e2e3859a48c19a466e9eb03c5cd1e2eb161a16e9e8e44385a2, 0x16b970e44385a23c5cd1e2ec199a48d17a45ef1db4165cd0e2e3859a, 0x130c6901a404c44844a2429119112a44a1c2854e1112d86901a404a2, 0x12b86901a404a22a44a1c2854e114844a2428c611113146901a404c2, 0x1460c8f303c51948bda2468ede2f3c60c9e30b161914ede0f443c522, 0x14b970f443c5223c60c9e30bda1948cd82460f5d331460c8f303c519, 0x2d0c61b1858dc448489a427118922c4899b2658d923cd461e18e1fa2, 0x3cb861e18b97222c4899b2658d9248489a426ca1122d1461b1858dc2, 0x886cb0c363219624c6213484c924246cb13364c91644fdc0c3c31a9e, 0x44b970c3c3171e246cb13364c9162509913484c924846cb0c3632296, 0x342c7171c68b8b60f5d3348cd82434b16173c68b9e442c7221cf5d0b, 0x442c7221cb970b34cd8173c68b9e68ede2f48bda24342c7171c68b8b, 0x882480d203618922ca21448508a42270a943850895442480d2035b09, 0x442480d20357092270a943850895230989448508a4842480d2036289, 0x32287981e64c0a5ef1db448d17a432b16183c64c1e44287a21ef1d8a, 0x44287a21eb970a32d17983c64c1e66e9eb048c19a432287981e64c0a, 0x146cb0f363c5164cbda2668fdc2f426cb2136b161614fdc0f3e3c51f, 0x14b970f3e3c51f426cb2136bda164ccd82660e5f33146cb0f363c516, 0x35186171868bc14c489a6270589234489972668b9242d462118f5d1f, 0x42b862118b971f34489972668b924c489a626ca39235006171868bc7, 0x1670a8e38385954cc19a666f9cb04270aa138b161516f9c8e3e3859f, 0x16b970e3e3859f4270aa138c19954cd17a65ee1fb41670a8e3838595, 0x13186901a404c14c44a2629059113244a182864c1112d86901a4049f, 0x12b86901a4049f3244a182864c114c44a2628c639113006901a404c7, 0x8a2480d203610922ca29446508a3226cb1436508966c2480d2035b09, 0x5c2480d2035709226cb143650896230d89446508a3862480d2036209, 0x34287971e68b8a5ef5d3446d17a334b16173a68b9d7a287ba1ef5d0a, 0x5c287ae1eb970a34d17973a68b9d66ede3046c19a334287971e68b8a, 0x8a70a8c383211524c6293464c9232470a93384c9156af9c8c3a31a9d, 0x5cb970c3a3171d2470a93384c915250d913464c9238670a8c3832215, 0x322c7181c64c0b60f1db346cd82332b16183a64c1d782c73b1cf1d8b, 0x5c2c72e1cb970b32cd8183a64c1d68e9eaf46bda23322c7181c64c0b, 0x166cb0e36385964ac19a566fdc30406cb2036b161616fdc0e7e385b8, 0x16b970e5c385ae406cb2036c19964ad17a55ee5f34166cb0e3638596, 0x131c6901a404c04a44a2529019113444a172868b9112d86901a404b6, 0x12b86901a404ae3444a172868b914a44a2528c631113046901a404c6, 0x1470a8f383c5154abda2568f9caf4070aa038b161514f9c8f7c3c539, 0x14b970f5c3c52e4070aa038bda154acd82560e1fb31470a8f383c515, 0x331c6181864c404a489a5270189232489982664c1240d462018f1db5, 0x40b862018b972e32489982664c124a489a526ca31233046181864c46, 0x8060c8c303239924c60134a4c9252460c93304c9196aede0c4031aa0, 0x5cb970c40317202460c93304c91925199134a4c9258c60c8c3032099, 0x2c2c71b1c58d8b60e1fb34acd8252cb161b4058da0702c73f1ce1f8b, 0x5c2c72e1cb970b2ccd81b4058da068f9caf4abda252c2c71b1c58d8b, 0x802480d203638922ca0144a508a5225cd142e5089a6c2480d2035b09, 0x5c2480d2035709225cd142e5089a23198944a508a58c2480d2036089, 0x2a2879c1e54e0a5ee5f344ad17a52ab161c4054e2072287be1ee5f0a, 0x5c287ae1eb970a2ad179c4054e2066fdc304ac19a52a2879c1e54e0a, 0x1460c8f303c51948bda2468ede2f3c60c9e30b161914ede0f443c522, 0x14b970f443c5223c60c9e30bda1948cd82460f5d331460c8f303c519, 0x2d0c61b1858dc448489a427118922c4899b2658d923cd461e18e1fa2, 0x3cb861e18b97222c4899b2658d9248489a426ca1122d1461b1858dc2, 0x165cd0e2e3859a48c19a466e9eb03c5cd1e2eb161a16e9e8e44385a2, 0x16b970e44385a23c5cd1e2ec199a48d17a45ef1db4165cd0e2e3859a, 0x130c6901a404c44844a2429119112a44a1c2854e1112d86901a404a2, 0x12b86901a404a22a44a1c2854e114844a2428c611113146901a404c2, 0x822480d203630922ca0944c508a62260c9430508993e2480d2035b09, 0x3e2480d20357092260c943050899231d8944c508a68e2480d2036009, 0x2c2879b1e58d8a5ee1fb44cd17a62cb161b4258da13e2879f1ee1f8a, 0x3e2879f1eb970a2cd179b4258da166f9cb04cc19a62c2879b1e58d8a, 0x825cd0c2e3231a24c60934c4c926245cd132e4c91a3ee9e8c4231aa1, 0x3eb970c4231721245cd132e4c91a251d9134c4c9268e5cd0c2e3201a, 0x2a2c71c1c54e0b60e5f334ccd8262ab161c4254e213e2c71f1ce5f0b, 0x3e2c71f1cb970b2acd81c4254e2168fdc2f4cbda262a2c71c1c54e0b, 0x1660c8e303859946c19a366ede303a60c9d30b161916ede0e76385bc, 0x16b970e5c385ae3a60c9d30c199946d17a35ef5d341660c8e3038599, 0x13086901a404c54644a2329159112c44a1b2858d9112d86901a404b6, 0x12b86901a404ae2c44a1b2858d914644a2328c619113106901a404c3, 0x145cd0f2e3c51a46bda2368e9eaf3a5cd1d2eb161a14e9e8f743c53d, 0x14b970f5c3c52e3a5cd1d2ebda1a46cd82360f1db3145cd0f2e3c51a, 0x2b0861c1854e4546489a327158922a4899c2654e123ad461d18e5f35, 0x3ab861d18b972e2a4899c2654e1246489a326ca1922b1061c1854e43, 0x5e70a8c383179524a1413464c9232470a93384c9158cc198c3a3209d, 0x80d178c3a3239d2470a93384c91524a9513464c9236670a8c3831995, 0x322c7181c64c0b50a142846a142332f9c983a64c1d642c7461d0590b, 0x802c7311cc638b32e1f983a64c1d54a952a46a9523322c7181c64c0b, 0x602480d203580922a141446508a3226cb1436508968c2480d2036089, 0x802480d2036389226cb14365089622a951446508a3682480d2035a09, 0x34287971e68b8a50a142846a142334fdc173a68b9d62287c61f0588a, 0x80287b21eca38a34e5f173a68b9d54a952a46a952334287971e68b8a, 0x1470a8f383c5154aa142550a14284070aa038f5d1514c628f843c531, 0x150d90f643c5444070aa038ede154aa952554a952a1470a8f383c515, 0x32bc6181864c2f4a489a526a141232489982664c12411462018cd842, 0x410c62018bda4432489982664c124a489a526a951232cc6181864c33, 0x166cb0e36385964aa142550a1428406cb2036f1d9616ca28e84385b2, 0x170d88e62385c4406cb2036e9e964aa952554a952a166cb0e3638596, 0x12c06901a404b04a44a2528a14113444a172868b9113146901a404c2, 0x130c6901a404c43444a172868b914a44a2528a951112d06901a404b4, 0x602480d203580922a141448508a42270a943850895442480d2036009, 0x442480d20363092270a94385089522a951448508a4682480d2035a09, 0x32287981e64c0a50a142848a142432f9c983c64c1e44287a21f0188a, 0x44287a21eca30a32e1f983c64c1e54a952a48a952432287981e64c0a, 0x5e6cb0c363179624a1413484c924246cb13364c91644c198c3c3201e, 0x44d178c3c3231e246cb13364c91624a9513484c924666cb0c3631996, 0x342c7171c68b8b50a142848a142434fdc173c68b9e442c7221d0190b, 0x442c7221cc630b34e5f173c68b9e54a952a48a9524342c7171c68b8b, 0x1670a8e38385954ca142650a14284270aa138f5d1516ca20e3e3859f, 0x170988e3e3859f4270aa138ede154ca952654a952a1670a8e3838595, 0x12c06901a404b04c44a2628a14113244a182864c1113106901a4049f, 0x13086901a4049f3244a182864c114c44a2628a951112d06901a404b4, 0x146cb0f363c5164ca142650a1428426cb2136f1d9614c620f3e3c51f, 0x150990f3e3c51f426cb2136e9e964ca952654a952a146cb0f363c516, 0x34bc6171868baf4c489a626a141234489972668b92431062118cd81f, 0x430862118bda1f34489972668b924c489a626a951234cc6171868bb3, 0x5e5cd0c2e3179a24a14134c4c926245cd132e4c91a3ec198c4232221, 0x3ed178c4232121245cd132e4c91a24a95134c4c926665cd0c2e3199a, 0x2a2c71c1c54e0b50a14284ca14262ae9e9c4254e213e2c71f1d1190b, 0x3e2c71f1cc610b2af1d9c4254e2154a952a4ca95262a2c71c1c54e0b, 0x602480d203580922a14144c508a62260c9430508993e2480d2036209, 0x3e2480d20361092260c94305089922a95144c508a6682480d2035a09, 0x2c2879b1e58d8a50a14284ca14262cede1b4258da13e2879f1f1188a, 0x3e2879f1eca10a2cf5d1b4258da154a952a4ca95262c2879b1e58d8a, 0x145cd0f2e3c51a46a142350a14283a5cd1d2ee1f9a14c608f8c3c531, 0x151d90f643c5403a5cd1d2ef9c9a46a952354a952a145cd0f2e3c51a, 0x2abc61c1854e2f46489a326a14122a4899c2654e123b0461d18cd846, 0x3b1c61d18bda402a4899c2654e1246489a326a95122acc61c1854e33, 0x1660c8e303859946a142350a14283a60c9d30e5f1916ca08e8c385b2, 0x171d88e62385c03a60c9d30fdc1946a952354a952a1660c8e3038599, 0x12c06901a404b04644a2328a14112c44a1b2858d9113046901a404c6, 0x131c6901a404c02c44a1b2858d914644a2328a951112d06901a404b4, 0x602480d203580922a14144a508a5225cd142e5089a842480d2036289, 0x882480d2036189225cd142e5089a22a95144a508a5682480d2035a09, 0x2a2879c1e54e0a50a14284aa14252ae9e9c4054e2062287c21f1588a, 0x88287b21eca18a2af1d9c4054e2054a952a4aa95252a2879c1e54e0a, 0x5e60c8c303179924a14134a4c9252460c93304c91984c198c40322a0, 0x88d178c40321a02460c93304c91924a95134a4c9256660c8c3031999, 0x2c2c71b1c58d8b50a14284aa14252cede1b4058da0642c7421d1590b, 0x882c7311cc618b2cf5d1b4058da054a952a4aa95252c2c71b1c58d8b, 0x165cd0e2e3859a48a142450a14283c5cd1e2ee1f9a16ca00e44385a2, 0x171988e44385a23c5cd1e2ef9c9a48a952454a952a165cd0e2e3859a, 0x12c06901a404b04844a2428a14112a44a1c2854e1113006901a404a2, 0x13186901a404a22a44a1c2854e114844a2428a951112d06901a404b4, 0x1460c8f303c51948a142450a14283c60c9e30e5f1914c600f443c522, 0x151990f443c5223c60c9e30fdc1948a952454a952a1460c8f303c519, 0x2cbc61b1858daf48489a426a14122c4899b2658d923d0061e18cd822, 0x3d1861e18bda222c4899b2658d9248489a426a95122ccc61b1858db3, 0x5e6cb0c363179624a1413484c924246cb13364c91644c198c3c3201e, 0x44d178c3c3231e246cb13364c91624a9513484c924666cb0c3631996, 0x342c7171c68b8b50a142848a142434fdc173c68b9e442c7221d0190b, 0x442c7221cc630b34e5f173c68b9e54a952a48a9524342c7171c68b8b, 0x602480d203580922a141448508a42270a943850895442480d2036009, 0x442480d20363092270a94385089522a951448508a4682480d2035a09, 0x32287981e64c0a50a142848a142432f9c983c64c1e44287a21f0188a, 0x44287a21eca30a32e1f983c64c1e54a952a48a952432287981e64c0a, 0x146cb0f363c5164ca142650a1428426cb2136f1d9614c620f3e3c51f, 0x150990f3e3c51f426cb2136e9e964ca952654a952a146cb0f363c516, 0x34bc6171868baf4c489a626a141234489972668b92431062118cd81f, 0x430862118bda1f34489972668b924c489a626a951234cc6171868bb3, 0x1670a8e38385954ca142650a14284270aa138f5d1516ca20e3e3859f, 0x170988e3e3859f4270aa138ede154ca952654a952a1670a8e3838595, 0x12c06901a404b04c44a2628a14113244a182864c1113106901a4049f, 0x13086901a4049f3244a182864c114c44a2628a951112d06901a404b4, 0x602480d203580922a141446508a3226cb1436508968c2480d2036089, 0x802480d2036389226cb14365089622a951446508a3682480d2035a09, 0x34287971e68b8a50a142846a142334fdc173a68b9d62287c61f0588a, 0x80287b21eca38a34e5f173a68b9d54a952a46a952334287971e68b8a, 0x5e70a8c383179524a1413464c9232470a93384c9158cc198c3a3209d, 0x80d178c3a3239d2470a93384c91524a9513464c9236670a8c3831995, 0x322c7181c64c0b50a142846a142332f9c983a64c1d642c7461d0590b, 0x802c7311cc638b32e1f983a64c1d54a952a46a9523322c7181c64c0b, 0x166cb0e36385964aa142550a1428406cb2036f1d9616ca28e84385b2, 0x170d88e62385c4406cb2036e9e964aa952554a952a166cb0e3638596, 0x12c06901a404b04a44a2528a14113444a172868b9113146901a404c2, 0x130c6901a404c43444a172868b914a44a2528a951112d06901a404b4, 0x1470a8f383c5154aa142550a14284070aa038f5d1514c628f843c531, 0x150d90f643c5444070aa038ede154aa952554a952a1470a8f383c515, 0x32bc6181864c2f4a489a526a141232489982664c12411462018cd842, 0x410c62018bda4432489982664c124a489a526a951232cc6181864c33, 0x5e60c8c303179924a14134a4c9252460c93304c91984c198c40322a0, 0x88d178c40321a02460c93304c91924a95134a4c9256660c8c3031999, 0x2c2c71b1c58d8b50a14284aa14252cede1b4058da0642c7421d1590b, 0x882c7311cc618b2cf5d1b4058da054a952a4aa95252c2c71b1c58d8b, 0x602480d203580922a14144a508a5225cd142e5089a842480d2036289, 0x882480d2036189225cd142e5089a22a95144a508a5682480d2035a09, 0x2a2879c1e54e0a50a14284aa14252ae9e9c4054e2062287c21f1588a, 0x88287b21eca18a2af1d9c4054e2054a952a4aa95252a2879c1e54e0a, 0x1460c8f303c51948a142450a14283c60c9e30e5f1914c600f443c522, 0x151990f443c5223c60c9e30fdc1948a952454a952a1460c8f303c519, 0x2cbc61b1858daf48489a426a14122c4899b2658d923d0061e18cd822, 0x3d1861e18bda222c4899b2658d9248489a426a95122ccc61b1858db3, 0x165cd0e2e3859a48a142450a14283c5cd1e2ee1f9a16ca00e44385a2, 0x171988e44385a23c5cd1e2ef9c9a48a952454a952a165cd0e2e3859a, 0x12c06901a404b04844a2428a14112a44a1c2854e1113006901a404a2, 0x13186901a404a22a44a1c2854e114844a2428a951112d06901a404b4, 0x602480d203580922a14144c508a62260c9430508993e2480d2036209, 0x3e2480d20361092260c94305089922a95144c508a6682480d2035a09, 0x2c2879b1e58d8a50a14284ca14262cede1b4258da13e2879f1f1188a, 0x3e2879f1eca10a2cf5d1b4258da154a952a4ca95262c2879b1e58d8a, 0x5e5cd0c2e3179a24a14134c4c926245cd132e4c91a3ec198c4232221, 0x3ed178c4232121245cd132e4c91a24a95134c4c926665cd0c2e3199a, 0x2a2c71c1c54e0b50a14284ca14262ae9e9c4254e213e2c71f1d1190b, 0x3e2c71f1cc610b2af1d9c4254e2154a952a4ca95262a2c71c1c54e0b, 0x1660c8e303859946a142350a14283a60c9d30e5f1916ca08e8c385b2, 0x171d88e62385c03a60c9d30fdc1946a952354a952a1660c8e3038599, 0x12c06901a404b04644a2328a14112c44a1b2858d9113046901a404c6, 0x131c6901a404c02c44a1b2858d914644a2328a951112d06901a404b4, 0x145cd0f2e3c51a46a142350a14283a5cd1d2ee1f9a14c608f8c3c531, 0x151d90f643c5403a5cd1d2ef9c9a46a952354a952a145cd0f2e3c51a, 0x2abc61c1854e2f46489a326a14122a4899c2654e123b0461d18cd846, 0x3b1c61d18bda402a4899c2654e1246489a326a95122acc61c1854e33, 0x8870a8c383219524ca213464c9232470a93384c9156cfdc0c3a31b1d, 0x5ab568c3a3169d2470a93384c9152509893464c9238470a8c3832295, 0x322c7181c64c0b5ef5d3446d17a332ad5983a64c1d7a2c73a1cf5d0b, 0x5a2c72d1cb568b32d17983a64c1d66ede3046c19a3322c7181c64c0b, 0x882480d203618922c621446508a3226cb1436508966a2480d2035a89, 0x5a2480d2035689226cb143650896230991446508a3842480d2036289, 0x34287971e68b8a60f1db346cd82334ad5973a68b9d78287bb1ef1d8a, 0x5a287ad1eb568a34cd8173a68b9d68e9eaf46bda2334287971e68b8a, 0x1470a8f383c5154ac19a566fdc304070aa038ad59514fdc0f7e3c538, 0x14b568f5a3c52d4070aa038c19954ad17a55ee5f341470a8f383c515, 0x33186181864c414a489a5270591232489982664c1240d862018f5d36, 0x40b462018b56ad32489982664c124a489a526c639233006181864c47, 0x166cb0e36385964abda2568f9caf406cb2036ad59616f9c8e7c385b9, 0x16b568e5a385ad406cb2036bda164acd82560e1fb3166cb0e3638596, 0x13186901a404c14a44a2529058913444a172868b9112d46901a404b5, 0x12b46901a404ad3444a172868b914a44a2528ca39113006901a404c7, 0x8a2480d203610922c629448508a42270a943850895442480d2035a89, 0x442480d20356892270a943850895230d91448508a4862480d2036209, 0x32287981e64c0a60f5d3348cd82432ad5983c64c1e44287a21ef5d0a, 0x44287a21eb568a32cd8183c64c1e68ede2f48bda2432287981e64c0a, 0x8a6cb0c363211624ca293484c924246cb13364c91644f9c8c3c31b1e, 0x44b568c3c3169e246cb13364c916250d893484c924866cb0c3632216, 0x342c7171c68b8b5ef1db448d17a434ad5973c68b9e442c7221cf1d8b, 0x442c7221cb568b34d17973c68b9e66e9eb048c19a4342c7171c68b8b, 0x1670a8e38385954cbda2668fdc2f4270aa138ad59516fdc0e3e3859f, 0x16b568e3e3859f4270aa138bda154ccd82660e5f331670a8e3838595, 0x131c6901a404c04c44a2629018913244a182864c1112d46901a4049f, 0x12b46901a4049f3244a182864c114c44a2628ca31113046901a404c6, 0x146cb0f363c5164cc19a666f9cb0426cb2136ad59614f9c8f3e3c51f, 0x14b568f3e3c51f426cb2136c19964cd17a65ee1fb4146cb0f363c516, 0x351c6171868bc04c489a6270191234489972668b9242d862118f1d9f, 0x42b462118b569f34489972668b924c489a626c631235046171868bc6, 0x805cd0c2e3239a24ca0134c4c926245cd132e4c91a3eede0c4231b21, 0x3eb568c42316a1245cd132e4c91a25198934c4c9268c5cd0c2e3209a, 0x2a2c71c1c54e0b5ee1fb44cd17a62aad59c4254e213e2c71f1ce1f8b, 0x3e2c71f1cb568b2ad179c4254e2166f9cb04cc19a62a2c71c1c54e0b, 0x802480d203638922c60144c508a62260c9430508993e2480d2035a89, 0x3e2480d20356892260c94305089923199144c508a68c2480d2036089, 0x2c2879b1e58d8a60e5f334ccd8262cad59b4258da13e2879f1ee5f0a, 0x3e2879f1eb568a2ccd81b4258da168fdc2f4cbda262c2879b1e58d8a, 0x145cd0f2e3c51a46c19a366ede303a5cd1d2ead59a14ede0f763c53c, 0x14b568f5a3c52d3a5cd1d2ec199a46d17a35ef5d34145cd0f2e3c51a, 0x2b0c61c1854e4446489a327119122a4899c2654e123ad861d18e1fb6, 0x3ab461d18b56ad2a4899c2654e1246489a326c61122b1461c1854e42, 0x1660c8e303859946bda2368e9eaf3a60c9d30ad59916e9e8e74385bd, 0x16b568e5a385ad3a60c9d30bda1946cd82360f1db31660c8e3038599, 0x130c6901a404c44644a2329118912c44a1b2858d9112d46901a404b5, 0x12b46901a404ad2c44a1b2858d914644a2328ca11113146901a404c2, 0x822480d203630922c60944a508a5225cd142e5089a6a2480d2035a89, 0x5a2480d2035689225cd142e5089a231d9144a508a58e2480d2036009, 0x2a2879c1e54e0a60e1fb34acd8252aad59c4054e2070287bf1ee1f8a, 0x5a287ad1eb568a2acd81c4054e2068f9caf4abda252a2879c1e54e0a, 0x8260c8c303231924ca0934a4c9252460c93304c9196ce9e8c4031b20, 0x5ab568c40316a02460c93304c919251d8934a4c9258e60c8c3032019, 0x2c2c71b1c58d8b5ee5f344ad17a52cad59b4058da0722c73e1ce5f0b, 0x5a2c72d1cb568b2cd179b4058da066fdc304ac19a52c2c71b1c58d8b, 0x165cd0e2e3859a48bda2468ede2f3c5cd1e2ead59a16ede0e44385a2, 0x16b568e44385a23c5cd1e2ebda1a48cd82460f5d33165cd0e2e3859a, 0x13086901a404c54844a2429158912a44a1c2854e1112d46901a404a2, 0x12b46901a404a22a44a1c2854e114844a2428ca19113106901a404c3, 0x1460c8f303c51948c19a466e9eb03c60c9e30ad59914e9e8f443c522, 0x14b568f443c5223c60c9e30c199948d17a45ef1db41460c8f303c519, 0x2d0861b1858dc548489a427159122c4899b2658d923cd861e18e5f22, 0x3cb461e18b56a22c4899b2658d9248489a426c61922d1061b1858dc3, 0x8a6cb0c363211624ca293484c924246cb13364c91644f9c8c3c31b1e, 0x44b568c3c3169e246cb13364c916250d893484c924866cb0c3632216, 0x342c7171c68b8b5ef1db448d17a434ad5973c68b9e442c7221cf1d8b, 0x442c7221cb568b34d17973c68b9e66e9eb048c19a4342c7171c68b8b, 0x8a2480d203610922c629448508a42270a943850895442480d2035a89, 0x442480d20356892270a943850895230d91448508a4862480d2036209, 0x32287981e64c0a60f5d3348cd82432ad5983c64c1e44287a21ef5d0a, 0x44287a21eb568a32cd8183c64c1e68ede2f48bda2432287981e64c0a, 0x146cb0f363c5164cc19a666f9cb0426cb2136ad59614f9c8f3e3c51f, 0x14b568f3e3c51f426cb2136c19964cd17a65ee1fb4146cb0f363c516, 0x351c6171868bc04c489a6270191234489972668b9242d862118f1d9f, 0x42b462118b569f34489972668b924c489a626c631235046171868bc6, 0x1670a8e38385954cbda2668fdc2f4270aa138ad59516fdc0e3e3859f, 0x16b568e3e3859f4270aa138bda154ccd82660e5f331670a8e3838595, 0x131c6901a404c04c44a2629018913244a182864c1112d46901a4049f, 0x12b46901a4049f3244a182864c114c44a2628ca31113046901a404c6, 0x882480d203618922c621446508a3226cb1436508966a2480d2035a89, 0x5a2480d2035689226cb143650896230991446508a3842480d2036289, 0x34287971e68b8a60f1db346cd82334ad5973a68b9d78287bb1ef1d8a, 0x5a287ad1eb568a34cd8173a68b9d68e9eaf46bda2334287971e68b8a, 0x8870a8c383219524ca213464c9232470a93384c9156cfdc0c3a31b1d, 0x5ab568c3a3169d2470a93384c9152509893464c9238470a8c3832295, 0x322c7181c64c0b5ef5d3446d17a332ad5983a64c1d7a2c73a1cf5d0b, 0x5a2c72d1cb568b32d17983a64c1d66ede3046c19a3322c7181c64c0b, 0x166cb0e36385964abda2568f9caf406cb2036ad59616f9c8e7c385b9, 0x16b568e5a385ad406cb2036bda164acd82560e1fb3166cb0e3638596, 0x13186901a404c14a44a2529058913444a172868b9112d46901a404b5, 0x12b46901a404ad3444a172868b914a44a2528ca39113006901a404c7, 0x1470a8f383c5154ac19a566fdc304070aa038ad59514fdc0f7e3c538, 0x14b568f5a3c52d4070aa038c19954ad17a55ee5f341470a8f383c515, 0x33186181864c414a489a5270591232489982664c1240d862018f5d36, 0x40b462018b56ad32489982664c124a489a526c639233006181864c47, 0x8260c8c303231924ca0934a4c9252460c93304c9196ce9e8c4031b20, 0x5ab568c40316a02460c93304c919251d8934a4c9258e60c8c3032019, 0x2c2c71b1c58d8b5ee5f344ad17a52cad59b4058da0722c73e1ce5f0b, 0x5a2c72d1cb568b2cd179b4058da066fdc304ac19a52c2c71b1c58d8b, 0x822480d203630922c60944a508a5225cd142e5089a6a2480d2035a89, 0x5a2480d2035689225cd142e5089a231d9144a508a58e2480d2036009, 0x2a2879c1e54e0a60e1fb34acd8252aad59c4054e2070287bf1ee1f8a, 0x5a287ad1eb568a2acd81c4054e2068f9caf4abda252a2879c1e54e0a, 0x1460c8f303c51948c19a466e9eb03c60c9e30ad59914e9e8f443c522, 0x14b568f443c5223c60c9e30c199948d17a45ef1db41460c8f303c519, 0x2d0861b1858dc548489a427159122c4899b2658d923cd861e18e5f22, 0x3cb461e18b56a22c4899b2658d9248489a426c61922d1061b1858dc3, 0x165cd0e2e3859a48bda2468ede2f3c5cd1e2ead59a16ede0e44385a2, 0x16b568e44385a23c5cd1e2ebda1a48cd82460f5d33165cd0e2e3859a, 0x13086901a404c54844a2429158912a44a1c2854e1112d46901a404a2, 0x12b46901a404a22a44a1c2854e114844a2428ca19113106901a404c3, 0x802480d203638922c60144c508a62260c9430508993e2480d2035a89, 0x3e2480d20356892260c94305089923199144c508a68c2480d2036089, 0x2c2879b1e58d8a60e5f334ccd8262cad59b4258da13e2879f1ee5f0a, 0x3e2879f1eb568a2ccd81b4258da168fdc2f4cbda262c2879b1e58d8a, 0x805cd0c2e3239a24ca0134c4c926245cd132e4c91a3eede0c4231b21, 0x3eb568c42316a1245cd132e4c91a25198934c4c9268c5cd0c2e3209a, 0x2a2c71c1c54e0b5ee1fb44cd17a62aad59c4254e213e2c71f1ce1f8b, 0x3e2c71f1cb568b2ad179c4254e2166f9cb04cc19a62a2c71c1c54e0b, 0x1660c8e303859946bda2368e9eaf3a60c9d30ad59916e9e8e74385bd, 0x16b568e5a385ad3a60c9d30bda1946cd82360f1db31660c8e3038599, 0x130c6901a404c44644a2329118912c44a1b2858d9112d46901a404b5, 0x12b46901a404ad2c44a1b2858d914644a2328ca11113146901a404c2, 0x145cd0f2e3c51a46c19a366ede303a5cd1d2ead59a14ede0f763c53c, 0x14b568f5a3c52d3a5cd1d2ec199a46d17a35ef5d34145cd0f2e3c51a, 0x2b0c61c1854e4446489a327119122a4899c2654e123ad861d18e1fb6, 0x3ab461d18b56ad2a4899c2654e1246489a326c61122b1461c1854e42]⟩

private def fullChartList : List Chart_B6 := [fullChart]

private def charts : List Chart_B6 := chartsPart0 ++ chartsPart1 ++ chartsPart2 ++ chartsPart3 ++ chartsPart4 ++ chartsPart5 ++ chartsPart6 ++ chartsPart7 ++ chartsPart8 ++ chartsPart9 ++ chartsPart10 ++ chartsPart11 ++ chartsPart12 ++ chartsPart13 ++ chartsPart14 ++ chartsPart15 ++ chartsPart16 ++ chartsPart17 ++ chartsPart18 ++ chartsPart19 ++ chartsPart20 ++ chartsPart21 ++ chartsPart22 ++ fullChartList
-- END GENERATED measurements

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

private def shiftPhase (m : Measurement_B6) (i : Fin 16) : ℕ :=
  m.phase.val + 2 * parity (m.mask.val &&& i.val)

private def fixedCheck (m : Measurement_B6) (ds : Array ℕ) : Bool :=
  (List.finRange 16).all fun i =>
    ds[i.val]! == rotateDigit (shiftPhase m i) ds[(shifted m.shift i).val]!

private theorem fixedCheck_sound {m : Measurement_B6} {ds : Array ℕ} {u : Ket F 4}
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

private def Chart_B6.index (row : Chart_B6) (linear cross : ℕ) : ℕ :=
  let offset := linear * crossCount row.dim + cross
  (row.witnesses[offset / 32]! >>> (7 * (offset % 32))) % 128

private def measurementArray : Array Measurement_B6 := measurements.toArray

private def pauliStep (index point : ℕ) : ℕ :=
  (packedPaulis >>> (96 * index + 6 * point)) % 64

private def fastFixedCheck (index : ℕ) (ds : ℕ → ℕ) : Bool :=
  (List.range 16).all fun i =>
    let step := pauliStep index i
    ds i == rotateDigit (step / 16) (ds (step % 16))

private theorem pauliStep_correct (index : Fin 72) (i : Fin 16) :
    let m := measurementArray[index.val]!
    pauliStep index.val i.val % 16 = (shifted m.shift i).val ∧
    pauliStep index.val i.val / 16 = shiftPhase m i % 4 := by
  revert index i
  decide +kernel

private theorem rotateDigit_mod (phase d : ℕ) :
    rotateDigit (phase % 4) d = rotateDigit phase d := by
  simp only [rotateDigit]
  split
  · rfl
  · rw [Nat.add_mod_mod]

private theorem fastFixedCheck_sound {index : ℕ} {ds : Array ℕ} {digits : ℕ → ℕ}
    (hi : index < 72) (h : fastFixedCheck index digits = true)
    (hsample : ∀ i : Fin 16, digits i.val = ds[i.val]!) :
    fixedCheck measurementArray[index]! ds = true := by
  apply List.all_eq_true.mpr
  intro i _
  have hh := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have hs := pauliStep_correct ⟨index, hi⟩ i
  change (digits i.val == rotateDigit _
    (digits (pauliStep index i.val % 16))) = true at hh
  rw [hs.1, hs.2, rotateDigit_mod, hsample i, hsample (shifted _ _)] at hh
  exact hh

private def Chart_B6.coordinate (row : Chart_B6) (i : ℕ) : ℕ :=
  (row.coordWord >>> (5 * i)) % 32

private def Chart_B6.checkCoordinates (row : Chart_B6) : Bool :=
  (List.range 16).all fun i => row.coordinate i == row.coords[i]!

private def Chart_B6.checkAt (row : Chart_B6) (linear cross : ℕ) : Bool :=
  let idx := row.index linear cross
  idx < 72 &&
    fastFixedCheck idx (fun i => fastAmplitude row.dim linear cross (row.coordinate i))

private def Chart_B6.checkRange (row : Chart_B6) (start count : ℕ) : Bool :=
  (List.range' start count).all fun l =>
    (List.range (crossCount row.dim)).all (row.checkAt l)

private theorem checkAt_sound {row : Chart_B6} {l c : ℕ} {u : Ket F 4}
    (hdim : row.dim < 5) (hl : l < 4 ^ row.dim) (hcross : c < crossCount row.dim)
    (hcoords : row.checkCoordinates = true) (hc : row.checkAt l c = true)
    (he : sample u = (row.coords.map (amplitude row.dim l c)).map decode) :
    ∃ m ∈ measurements, O2M2.pauliLinear 256 m.cut.label.1 m.cut.label.2 u = u := by
  dsimp only [Chart_B6.checkAt] at hc
  obtain ⟨hi, hf⟩ := Bool.and_eq_true_iff.mp hc
  have hindex : row.index l c < 72 := of_decide_eq_true hi
  have hi : row.index l c < measurementArray.size := hindex
  let ds := row.coords.map (amplitude row.dim l c)
  have hs : ds.length = 16 := by
    have hlen : (sample u).length = 16 := List.length_ofFn
    rw [he, List.length_map] at hlen
    exact hlen
  have hcoordLen : row.coords.length = 16 := by simpa [ds] using hs
  have hdigit (i : Fin 16) :
      fastAmplitude row.dim l c (row.coordinate i.val) = ds.toArray[i.val]! := by
    have hi' : i.val < row.coords.length := by rw [hcoordLen]; exact i.isLt
    have hs' : i.val < ds.toArray.size := by simp [hs]
    rw [fastAmplitude_eq hdim hl hcross, getElem!_pos ds.toArray i.val hs']
    have hcoord := beq_iff_eq.mp
      (List.all_eq_true.mp hcoords i.val (List.mem_range.mpr i.isLt))
    rw [hcoord, getElem!_pos row.coords i.val hi']
    simp [ds]
  refine ⟨measurementArray[row.index l c]!, ?_,
    fixedCheck_sound (fastFixedCheck_sound hindex hf hdigit) ?_ ?_⟩
  · rw [getElem!_pos measurementArray (row.index l c) hi]
    exact List.getElem_mem (l := measurements) (show row.index l c < measurements.length from hi)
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

private theorem allMeasurementsGood : measurements.all goodMeasurement = true := by
  decide +kernel

private theorem allShapesChecked : allChartShapes = true := by
  decide +kernel

/-- The three-qubit words in increasing order, packed into 24-bit fields. -/
-- BEGIN GENERATED atlas
private def packedAtlas : ℕ := 0x9246c99246599242d99242499226d99226499222c992225991b90991b89991b51991b4899199199198899195099194999190009146d99146499142c99142599126c99126599122d991224990b91990b88990b50990b4999099099098999095199094899090009006409002409000199000098e38d18e38618e34e18e34518e18e18e18518e14d18e14618e10008dc7118dc6a18dc3218dc2918da7218da6918da3118da2a18d38e18d38518d34d18d34618d18d18d18618d14e18d14518d10008cc7218cc6918cc3118cc2a18ca7118ca6a18ca3218ca2918c08408c04408c00218c00118a46d98a46498a42c98a42598a26c98a26598a22d98a224989b91989b88989b50989b4998999098998998995198994898990008946c98946598942d98942498926d98926498922c989225988b90988b89988b51988b4898899198898898895098894998890008806408802408800198800098638e18638518634d18634618618d18618618614e186145186100085c72185c69185c31185c2a185a71185a6a185a32185a2918538d18538618534e18534518518e18518518514d185146185100084c71184c6a184c32184c29184a72184a69184a31184a2a18408408404408400218400118400008206088202088200c18200418188088184088181018180818106088102088100c18100418088088084088081018080818080008046018042018040c88040588040488038018034018031088030888030608030508026018022018020c88020588020488018018014018011188011088010e08010d08010988010888010608010508010008002008000408000088000017237117236a17233217232917217217216917213117212a172100071c8d171c86171c4e171c45171a8e171a85171a4d171a4617137217136917133117132a17117117116a171132171129171100070c8e170c85170c4d170c46170a8d170a86170a4e170a4517008407004407000217000116e49096e48996e45196e44896e29196e28896e25096e24996db6c96db6596db2d96db2496d96d96d96496d92c96d92596d90006d49196d48896d45096d44996d29096d28996d25196d24896cb6d96cb6496cb2c96cb2596c96c96c96596c92d96c92496c90006c06406c02406c00196c00096a37216a36916a33116a32a16a17116a16a16a13216a12916a100069c8e169c85169c4d169c46169a8d169a86169a4e169a4516937116936a16933216932916917216916916913116912a169100068c8d168c86168c4e168c45168a8e168a85168a4d168a46168084068044068002168001166491966488966450966449966290966289966251966248965b6d965b64965b2c965b2596596c96596596592d965924965900065490965489965451965448965291965288965250965249964b6c964b65964b2d964b2496496d96496496492c96492596490006406406402406400196400096400006208086204086201016200816186086182086180c16180416108086104086101016100816086086082086080c16080416080006048016044016041086040886040606040506036016032016030c86030586030486028016024016021086020886020606020506016016012016011206011106010d86010c86010a06010906010586010486010006002006000406000086000015246d95246495242c95242595226c95226595222d952224951b91951b88951b50951b4995199095198995195195194895190005146c95146595142d95142495126d95126495122c951225950b90950b89950b51950b4895099195098895095095094995090005006405002405000195000094e38e14e38514e34d14e34614e18d14e18614e14e14e14514e10004dc7214dc6914dc3114dc2a14da7114da6a14da3214da2914d38d14d38614d34e14d34514d18e14d18514d14d14d14614d10004cc7114cc6a14cc3214cc2914ca7214ca6914ca3114ca2a14c08404c04404c00214c00114a46c94a46594a42d94a42494a26d94a26494a22c94a225949b90949b89949b51949b4894999194998894995094994994990004946d94946494942c94942594926c94926594922d949224948b91948b88948b50948b4994899094898994895194894894890004806404802404800194800094638d14638614634e14634514618e14618514614d146146146100045c71145c6a145c32145c29145a72145a69145a31145a2a14538e14538514534d14534614518d14518614514e145145145100044c72144c69144c31144c2a144a71144a6a144a32144a2914408404404404400214400114400004206084202084200c14200414188084184084181014180814106084102084100c14100414088084084084081014080814080004046014042014040c84040584040484038014034014031084030884030604030504026014022014020c84020584020484018014014014011184011084010e04010d04010984010884010604010504010004002004000404000084000013237213236913233113232a13217113216a132132132129132100031c8e131c85131c4d131c46131a8d131a86131a4e131a4513137113136a13133213132913117213116913113113112a131100030c8d130c86130c4e130c45130a8e130a85130a4d130a4613008403004403000213000112e49192e48892e45092e44992e29092e28992e25192e24892db6d92db6492db2c92db2592d96c92d96592d92d92d92492d90002d49092d48992d45192d44892d29192d28892d25092d24992cb6c92cb6592cb2d92cb2492c96d92c96492c92c92c92592c90002c06402c02402c00192c00092a37112a36a12a33212a32912a17212a16912a13112a12a12a100029c8d129c86129c4e129c45129a8e129a85129a4d129a4612937212936912933112932a12917112916a129132129129129100028c8e128c85128c4d128c46128a8d128a86128a4e128a45128084028044028002128001126490926489926451926448926291926288926250926249925b6c925b65925b2d925b2492596d92596492592c925925925900025491925488925450925449925290925289925251925248924b6d924b64924b2c924b2592496c92496592492d92492492490002406402402402400192400092400002208082204082201012200812186082182082180c12180412108082104082101012100812086082082082080c12080412080002048012044012041082040882040602040502036012032012030c82030582030482028012024012021082020882020602020502016012012012011202011102010d82010c82010a02010902010582010482010002002002000402000082000012000001206011202011200c81200581200481188011184011181081180881180601180501106011102011100c81100581100481088011084011081081080881080601080501080001046081042081040c11040411038081034081031011030811026081022081020c11020411018181018081016201016101014181014081012201012101011011010811010001002001000401000081000010e08010e04010e01080e00880e00600e00500d86010d82010d80c80d80580d80480d08010d04010d01080d00880d00600d00500c86010c82010c80c80c80580c80480c80000c48080c44080c41010c40810c36080c32080c30c10c30410c28080c24080c21010c20810c18200c18100c16180c16080c14200c14100c12180c12080c10c10c10410c10000c02000c00400c00080c00010a06010a02010a00c80a00580a00480988010984010981080980880980600980500906010902010900c80900580900480888010884010881080880880880600880500880000846080842080840c10840410838080834080831010830810826080822080820c10820410818180818080816200816100814180814080812200812100811010810810810000802000800400800080800010608010604010601080600880600600600500600000586010582010580c80580580580480580000508010504010501080500880500600500500500000486010482010480c80480580480480480000448080444080441010440810436080432080430c10430410428080424080421010420810418200418100416180416080414200414100412180412080410c10410410410000408000406000404000402000400400400200400180400100400080400010400000246400242400240190240090238400234400230210230110226400222400220190220090218c00218400217000216800214c002144002130002128002102102101102100002020002004002000802000101c84001c44001c02101c01101b64001b24001b01901b00901a84001a44001a02101a0110199000198800196c00196400195000194800192c00192400190190190090190000182000180400180080180010146400142400140190140090138400134400130210130110126400122400120190120090118c00118400117000116800114c001144001130001128001102101101101100001020001004001000801000100c84000c44000c02100c01100b64000b24000b01900b00900a84000a44000a02100a0110099000098800096c00096400095000094800092c00092400090190090090090000088000086000084000082000081000080c00080800080400080080080010080000042000040400040080040010032000030400030080030010022000020400020080020010018000016000014000012000011000010c00010800010400010200010180010100010080010010010000009190009090008e10008d10008990008890008610008510008400008080008010007210007110006d90006c90006a10006910006590006490006400006080006010005190005090004e10004d10004990004890004610004510004400004080004010003210003110002d90002c90002a10002910002590002490002400002080002010002000001080001010000c80000c1000088000081000060000058000050000048000041000040000021000019000011000009000008000001
-- END GENERATED atlas

private def atlasWord (i : ℕ) : ℕ := (packedAtlas >>> (24 * i)) % 16777216

private def findCode (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, low, _ => low
  | fuel + 1, low, high =>
    let mid := (low + high) / 2
    if atlasWord mid < w then findCode w fuel (mid + 1) high
    else findCode w fuel low mid

private def atlasIndex (w : ℕ) : ℕ := findCode w 11 0 1221

-- BEGIN GENERATED fibers
private def fiberData0 : List ℕ := [
  0x2ebc3f02eb0cb02eb06d02b781802a739e023f2500238c130238a7102389b9021918c017e040013f01a01328c8010b33000f935300dc4bb00d51ed00d0caa00c94500096c40003949600299840011abb0005ba3,
  0x5b126905ae92a059eaf2058e41b0588bc3055a951051a244047e0b4047e0610469393044d0c3044d0a00449acc04348660419053041904703d987f03d8b7303b1b020368b150356bcf03424210328477030b454,
  0x8a1903085daf60839c39080d85b08003f007d32db07bda0407b72ab07a3b86074a37206fc21006c90c506ae93906abb6206a6ac0069a3830673aa00660aa4063b3df06399df0632b5105e4c4a05c308a05bd268,
  0xa721aa0a630ae0a540a50a49c5b0a2c26209f594209f58e909e84a009c03e409ae3880960cac095bbca09389ca090c21d090023608e596608e593208df3c708dc88008c3b3c08c39b408af98f08af93708a1926,
  0xc1d3c80be49930be495e0bdca9f0baba470ba23260b708b70b574610b4e80e0b49abc0b41a8a0b2a91c0b1a82f0aea32f0ad2bf80ad14b30abc1e20ab29280a9c9760a9c91e0a829330a7baaf0a724180a72279,
  0xd7bc1f0d7a46a0d7894a0d661c30d62b6e0d2fc110d2fa720d2f9bb0d169870d168f40d0bb320d053090ce38590cd3b1e0ca30cd0c9043b0c8336b0c7c0220c6d8bc0c6d8af0c6b3670c51afa0c269450c1ec78,
  0xf573810f5682c0f4b3e50f4b2090f4b07b0f2d4010f2d34f0f2aca30f228ef0e908350e6422e0e5dbd90e510a70e510830e394000e264950e1d8000e14a960e06c030e06b4d0dff87c0dcf2fc0d8abea0d86067,
  0x1351033131d33112f216412cba76121c1a31202b9111ec2ef11afb00118640711861ae11692921148a89113ea3e110408e10c28341092b1c107eab01074293100ba9a10072e90fde06b0fa9aeb0f7108f0f69161,
  0x16179d41601bb715fa25f15f081315e5be115d0a0d15aeae4158a1fe15794be1550983153dcbf151bc10151bb44151ba7314f8c5f14f71be14f40a814f408714dcb2e14d229e146525913ef99c1375c7a1357335,
  0x17c6c8e17c42f51784b791779c81177196b176f2b5173882117129e6170781616f74b216e4afb16c90b116c480d16c480b16c094316c092116a29b316891f316723411672274165f43616290c916288701627be8,
  0x1a97c1e1a824301a7424b1a53bd51a523381a521b61a233331a1aa5419ee0a219ee07519bcc7019659fb19593d3191541518ea4b918d418018d1baf18898ca1889869181e9c11819c1618199a617e3c2a17e396c,
  0x1d0903e1ce923b1ce73011cb3bee1c92bac1c641411c4d8a31c4d8951c4046b1c269061c1ebc41c16cc21c09abf1c048451bebc731b9b1f21ae80c11ad68b31ad685d1ac00c61ac00891ab503c1aa115b1aa1127,
  0x1facb121fa510d1f6ca4e1f6b1d61f5183d1f490511f0e19a1f0e12c1eff3211eb8ae81eb88931eb12a11e9d3561e8f2b71e45bd01e3db9f1e320371e0e23a1dffada1dfb8aa1de98881dc02521d8f36f1d89214,
  0x2216ab821e530721c4b6321ae8bb21ae891219215821920fd217c375217522c215e2d9210998b21098f520fc45e20c526420bf0ea20adc31209dabd20868ac2086868204c90c2042cad2011bd820073d41fb697c,
  0x261681025d5b8025a3acb258bca425574b7251bcc124efc7924bd8be2411a3d240b02323fd17a23fd11d23e845223d240b23d233e2384b292362c0a234aa5c233d43422829822282912224a25e2234b5d2222a4f,
  0x292ab6a29272aa2862b2c284f49f2847aad2805ca62803c8527fb26727e92d727d8a1927ab2f427aa97727aa95327118842701bbc2701a2827019a126ba1bf268e100267c34b267a2152659c2826573c2264b35c,
  0x2b878fe2b799fc2b7244f2b5d2ca2b584992b163982b08bfa2b0703a2ae6aec2ad5af82acd19f2ac74042ac734c2ac72802ac129c2a908382a16877299fa9b2989c9d298925729782e0295a3f92959a58292f0eb,
  0x2e1346f2de7a312dc0b282db6ab32d8297e2d829442d7f1e02d591e52d50b222d4f35a2d43a372d419c22d16ae72cc53aa2ca30a92c94a412c510652c349d52c2eb9d2c11c252bd9b6c2bbf2cd2bb34222b87957,
  0x313d3cd313346830e8a033089a0a308813130880f63071bc13071a6b3071a2f306c31630681343017a5b2fad0502fad04c2f411dc2ee9aa62ee089a2eb01db2e731652e692462e690742e5d9492e4521a2e26bd2,
  0x3465b71343892d341a3de340ec8b3409ac933f2389338c25d338030332c346232a7108329936532689f732671a43266b85322ba0f322200c321f057321f046320abd131da9bd31bd2d2318d4693162098316205e,
  0x366727c360ba2335fcaa335ee8ee35c83683597323358f487356b099356b06235681da355530a351fa07351818535180dc35178ba3511be03508bf534f34ae34f10c734f108534de9c5349f218348ca77346c008,
  0x38e1b2738a6b9038a106f38784493868b7a38502c13835b243829cb437de2a537c640837c627f37c61af37b399037b393637ad4563797a6a3788b6d376d17237122013703bb036b81d13698c3236900d2366b4a5,
  0x3b73a633b3a1e13b333ad3b188063b104443af10a13acca703acc9ba3acc95a3ac69cb3a8c21f3a4a0ad3a35be73a1414d39f39e339ef40e39d129d39b8a6639a144c394c196394c102393328e3902cbc38ed017,
  0x3d848e33d212223d0c3523d0982b3d00bf43cf0c193ce44723ccd9e93c920e63c868603c619633c618f03c5a37b3c4f2f13c4e98a3c4e9673bf94293bf3c663be8b1f3be8ad13be890b3be88d63b9c9093b9c8d1,
  0x3ff931d3ff7c5c3fad0053fa7afd3f91c7d3f63a113f5d43a3f529293f2cc7e3f219113f172c83f0e9c63ee837d3ee5c243ee4c9e3e7cbdd3e641d23e25b743e18c513dd7a0c3dd0c373dabb1a3d9790e3d899f5,
  0x41fa3eb41efc2c41e499941d8aa841baa6e41ba9bc41913c04188a3f4179b40415f9a2414aaee413f124413f1054121a4a40fcc5340f52e140d689640c3c83408c01c407b3784066bcb40633a7402b9cf401a255,
  0x44f280744d482d443d278443d1ab44364b1440a056440a04243e93fe43d9b6443cc0c043c5443439a1ef43983594396bba43834204356c1d43568da435617d43561484339998430d42642f9849421f0bd421f072,
  0x473691f4726c574720a134699b4746999a9468e194468e1044663463465a2904654a8d465497846548e5462530445e301545c331945b48d845b1b5b45b09eb4592aed455110a454db87454c9c44527a0544fabab,
  0x4a909224a8341c4a7b0244a5ac584a5889b4a2c88c4a2c86e4a0d8a649fd02a49d181449ca4b549c99ec49b4826499cbd6497216049052c448d9a2a483fb8d4828aa9481a1ea480fbf347cfb08478ba2147708cc,
  0x4d00b494d009a54cca3694cc0bbe4cbb4af4c9fc144c4c96a4c4acc44c2ab8e4c2aae24c0aa6c4bef0304be83584bd049b4ba421e4b809b24b7e1f04b4b1714b428394b038ce4aad12e4aa8b774aa21354a90947,
  0x4e74a2d4e57c0d4e57b3a4e57a844e5795f4e203a14e1f8584e1f84a4e1445a4daf8544daf84b4d8d3f24d7fa454d7f0ff4d6aa954d61ca84d5e26d4d57adc4d2f35e4d2c0294d2012f4d200f84d1ea514d1cb18,
  0x513cade512ab2a50de938508540250851b0508335550761d7505ba275056c41502739450242984fdba334fc313c4fb98784f7837e4f3d4474f1837f4eff96e4efcae34ea80fc4ea34744e76a434e7648d4e753cc,
  0x534f0b2534813f52e8a4252e504d52c40b952c407152c1bb6529ab96529599d528804f52880485273ab9526633f5212a1652110e25208336520222b51f349451f19dd51e3c4651c786451b69ff518b282518418d,
  0x54c6c1754c6a7a54c69a754919c8547e2c6547d493545cc555450120542dc3c542519e542509f54250945406011540600953de30553d1af053c1ad553be93a53a807e53a80635391bef53873a5535c882535c87a,
  0x5851bf6582f20e57eeb4357eea6f57953a25780a655741886574187957224a956fd97f56e3c8a56c5a7b569d3e95635a0b56239de561aa3455de9cc55d7bed559b175551d1f154edc9254eb18654eb0e054e728c,
  0x5a0987d5a0985f5a049e459a93ff598f2265984ba9596fb0d596f9cd596e11b596912359691015962915590f05558fa40558fa34e58fa27e58ea08b58d13c558cf0bf58cf0905871b70586e113586e0ec5862ab2,
  0x5cd94915cb74355ca011a5ca00dd5c522c55c1b4235c1b3e35c190f95bcca175bb047f5b8fbdb5b31c765b1394e5b112b15b003bb5addc0f5ad12d45ad00b55ac3bb35ac344d5aa40ab5aa406c5a848365a399e7,
  0x5fb939b5fa40e75f9ab9a5f942385f8b39c5f3938b5ef49405ed32915ebc1595e9aa975e70bb95e6449c5e564385e524825e4a13d5e4a0d55e399c95e31bec5e1e8025dbdb065d8fc335d3ca1c5d24b0e5d078b6,
  0x62703dc62582396204bfd619696f61968d4617d9d3616d14b616d11061499ee6122229611d28b611a032609c35760593ae60472a7604244e6038c97602f0c2602f0a4601f89d601795d60179255ff9aae5feb38c,
  0x64ed85c64dfb4564c0ac264bc3a064b828864a0b4864a09a8645d208642f995642f95c63d1c6763b2bb463ab1fd63a618963a60f7639099b639092b63872e563552d6635324c62a7a0662a294c62a29146299c98,
  0x674689c673c2946737b99673746c67353fc67303d76728c2f66f0a5366bac0666baa7d66ba9b1669acb6667581d666c8f2664623c6632b1365de37c656630c65631f86560bce6539ca16531c2e64f711964f70e1,
  0x69090de68f9bb268dc38268c981b68b6c2d689b0976898aff687b1f46843b46683703b680cb0f680cace67fb9b767ef30b67ea33767e718867e716967c7192679594f67958df6764b84675217467520e4674f21b,
  0x6c4a41a6c213616c13bc66bf831b6be21c76b6f9d86b5aa356ade4646ad1afe6ab98d76a742be6a3eb5f6a2c1ad6a27af96a0490f6a048ed69fe95069fe8db69f33fb69f04c369c09f66981cb86973ac7694798e,
  0x6f0a32d6eef8046ebf3976eb33346eac83f6e8d4456e8cc606e631526e554426de681f6dba2406db21796da34096d53c4b6d461076d3cb666cff8316ce8ba66cdc2e66cd81b86cc8be66ca5b396ca5a836c950f3,
  0x726db2572662d0724f117723043e720619771b59ac718d3da710528770dc0b870dc0b070bea02706b2c37001c276fa39556fa38fb6f9e3956f90c756f7d0206f5fa996f501706f4eaa26f27bbd6f1f4906f1a001,
  0x7508c2b74a8bb174a8812748a97b74682ea7464ca774641ce74530fa736ca56736c3e273492817336c8c73369817336916730c24872ed87372ec89e72ec87672e388d72e386a72da1f9727b48872781737278154,
  0x76d602776c7a6076b79d976aec867684412768434276842757650c3d762eb3b762e9b576171fa7610acf75eab1175e711875de0c475ca9c075c046e75bb82575acb10757593b75758d0757013e753c392753b28f,
  0x794f314794ec8f79489d078f82b478e623278ae892788d8817885ad8787abc9787a484787a480787a041784c22478313f777d735477cec9a77cabb577ca16d77ca0cf776447c773880377072b676f814676f80e8,
  0x7bbc0447bb125a7b574c07b540d97b1b02e7aedbf17ae8c897ad3c6d7aa00527aa00437a9da867a86b607a3cb8a7a3ba307a2b3bf7a250287a1a4b07a1738f7a1724d7a1705a79f622079e395679d9aac7957b20,
  0x7dbcadd7d911687d911307d573a47cf64ab7cf645d7cf60d37cd92617cd54ba7cbea007cb89a07c9832b7c6db507c401627c400f17c3b4717c20bb87c110197c00ca27bfbb177bdca497bbc2f77bbc2f37bbc04e,
  0x7ff8a257fd82d37fc62127fc181e7fbbba87f6e3767f6badf7f662ba7f1ac597eff1917ee71e87eb1c0c7eb1b3d7eb1a857e83c487e5a4bd7e4147b7e34c657df4b4a7de080f7de080a
]

private def fiberData1 : List ℕ := [
  0x16e8d4016dc17016db7d016da7a016d9a7014f1c3014116201410f10132c5600fb02500ef46500c504500a31cf009419b009412b0093442008c01c00779cc0046ba200289e600140b6000dc08000da7f000d9af,
  0x4b4ba80480c8c047d45304621ac044dc30044493d04448d5043811304380ec03c382303b6afc02fcaf802f2a9d02d4238029e4a80284bae025b0270251b3f024e0fc01f800401dfad301bab9e0171373016e96f,
  0x7b2a4d079432b0770a590767a64074fcab074fac5074f85a07484b306f903b069837806840e70649173064915406323a60554c6d054f17a054f11d0524b7604f024a04edc6e04e696104dd0ef04bc02e04bbab2,
  0x9d206e0972311096bade094d9f009252aa08f74b808e920708be47308ae10908ae0d1086da5c0848052084804308378f90817b9508151bf080e26a07fd94707fd92207e2bb507daa1107d49e307d136d07c8b99,
  0xcbc8fd0caaac00c524540c3c3530c223220be6b410be6a740bdeaa90b950560b950420b852450b60bf70b5f3920b19bff0ad3af20acb15d0acb1250ac09960ac09020aaa91c0a50b1a0a3d45f0a0fabd09d208c,
  0xfde0380fceb090fbd97b0fa230f0f8c80e0f88bb70f71bbe0f0f9260f0f9030f0c0060ed6b9a0eaa3370e688290e4ab280e4a3f10e2430c0e042820dda0920dd38030d63c250d4798e0d234810d03bfa0cbc958,
  0x123ea37123d2d811f91d511f1c0d11f1b3a11f1a8411f195f11eaad911da89911da86211b315011b30db11a98a211a98751133a341124c5810d3af710cc8fa10bbc9f10afb1e10ac1c210393f4100f8550ff6018,
  0x14d7acb14d00281481426145944614429ad13d33b613bfc4413a710c139f2d4139140a138285c134cb7e13281ce131fa43130fa23130a9d4130980c13073fc12a918c12801821280112126b2b41255c6f1251c8a,
  0x176ac6a1746b5517361521705b25170102a16f746416c21be16b247f16a528b16a487f169329e166d42916578a916554831635c681606cac160449c15d3aef15af99d158694615868e8157c993157c95e1500246,
  0x19829bd1955a2519543301939c9d1926bc618fb29618d9be318c4aa218bf37718bb42e188ebcc18671e51863c211862bf01850837184ab81182fa91180521b17ea8b417ea86117be1fe179d0c0179a455176bc09,
  0x1cbf1591c9f3ac1c8eafa1c8bc071c8b9ae1c7e3361c79ae91c6c35a1c1530b1bf13121ba11001b84aa31b462b71b0f2201ac34331aae3f81a892391a502131a1e25f1a1ac451a0329719f823219d108219d107a,
  0x1e692891e662411e4343e1e051171dfda3d1deb42a1dda8c51dd307e1dd30631dc3c971dbd3f61da9c191da3b1f1d8a8191d6d2d01d4d1dc1d301d21d291381d150c21d150a41cfbaea1cf78021ce48151cd6972,
  0x21581c4214eba5210708a20d9cbd20ce30220b43322084b56207624820540242045bc2202333b20231b5201a87320151ff1fb99cd1f9e26e1f9e1bc1f734131f732711f731b91f6784f1f678481ee7c4a1ea9333,
  0x249a119249a0e1246cae3246a3e42462a9824569e7245334824531a82435175240739f2403ab523f8aeb23e6a8623e001423d831d23bc40023ab8c822b3a8c22963932252b902236a012204c5721b31a021ae067,
  0x262c4c026203ec261fc9125f140625f127d25f11b125e826625d8a7825d89ab25bc4b425ba16425a5cbe252e8c7252e885251880824fd32624fd16824fd13024fa99424fa90424d6cb624d297424d28e424acc66,
  0x297687d297685f295617829560e5295309b2945a50293337128ee31328ea1e828e49ca28ba89728b5443284fa33282a9e427f182227e9abc27cab502749438272504927091d9270303126f688f2668b392668a83,
  0x2dd24142dc8be62db92cc2da73a42d0f8ab2d0f86c2ce52052cd10e22c951182c193e82bf5b5d2b8225b2b7f2ac2b29a762b198bd2b198722b101872b100f42aef0862aef0792ad7a0f2aad42b2a230ad29b78ba,
  0x30f89cb30da3f930d4a2e3091ca53062850306284c2fdf4882fd2bc02fcbb5c2faa8402f95ac92f82a002f7b18f2f7b1372f794942f66b172f162ee2ed6ca62e91cb22e28a902e21c9b2e1b1552e1b0fb2ddeb08,
  0x34448ea33c421533b333c33b31b433872da3372af4335728f3355c89330382632ff32032b882b32b026c329a94a327e24e3229b6b31fa0d231f72ed31ec07c31c14b531be1f8319e8f2319541f314e93e3130ba7,
  0x369a03a36952bb3682a92366d9f4364318b36430f5363d18a363d16735e4a0335cfc6235c10b5358d48b358818935880f73566999353138934f135e34caa1434a5c1234a5b4234a5a75346acb034512b13445ba3,
  0x392dbe9391b347391b1a93900abe38df3cf38bb3613880854388084b385c26038522dd384e0a7384e0833842b05381447937ec19c37a50ce379043f3775baa37621de37534ad373fafb372da2f36fe38636ee492,
  0x3b562c73b320a13b012693af84483af013b3af00d03ace0113ace0093a6f2fe3a414343a27cb93a17a0c3a061c839f3a5439ed93c39db90839bbbdc39a8b4039a5851397d963397d8f0397b99139722e5396f263,
  0x3d7fc933d611fb3ca48123c888073c823d43c7c1fa3c7145e3c64b2a3c502123c4bc8e3c1d89f3c1d8943c1d8013c17c0b3c17b3e3bf314f3bf30df3be3b683bc44a23ba68053b9e3453b86c493b7f3293b5f03e,
  0x3f668f33f590603f4745c3f2b22a3f1e2c23f1e0813f12bbc3f12bb83f128413eb42cd3eac1433eac1213e87c773e8748d3e7a80d3e7a80b3e742953e2510f3e250ed3e0731b3dd84613dca9853dca8dc3dbdbdb,
  0x41ca33841ca1b6419a9eb418c0c3418c0a04186b2d41682f641493014114304410c1fd40b4cc440b4a774090c324082240403a8b2402e9294010976401091e3fd2c403fd24a43fa708e3fa5b0d3f891653f843cd,
  0x43639bb4342452432b970432199f431722c43163e042d52d242bb13342aac0c42aab3d42aaa85429e986429e8e042820bc42820af4258c014258b4f4253a17421d03d421b4b7421b2fd4200a4c41fe1c741e7016,
  0x45641c6454fa28454a01b453f45b452094e4516b5b4512af04506b2744c639444b9c864488b8a442aa5144128bf441289043ddac443d7cc343d52d543b4a8d43a93d9438632c437206b436e3834363c114363a72,
  0x478baa447851f94776cbf476e16d476e0cf474d2e7471bb7946f8b4346f8a6f46f0a6d46bc8e64696b964694210467cc16467c9a6466a3bf4641bc3461e91f460e983460103545dc02d45c023645be1f3459cc84,
  0x49c89ed49c117949bc15749bc0fe49b4bab4997bd149749664974932496841d493e37c4914a1f48e5b7f48bbaa148939924885935485eac3483693f481c12f481c0f8480341c480244147df89347c630047b8221,
  0x4ca39d64c9eb854c93c3d4c83c1e4c6097c4c333ea4c19adf4c053244b9e8b14b9a90e4b66a194b403724b2c8394b2020d4af2a5e4ae91c04acaa574ac72304ac53184aa28c64aa28894a9747b4a7d4674a52c82,
  0x4f3b0cc4f2a4c24f224504f0497d4f049484ec20de4e90c6c4e813d24e7cb7b4e372244e198844da5bba4d8ca184d89a5d4d729dd4d63a524d550a54d544274d3f44e4d398364cf94054cf934e4cf927e4cd73b4,
  0x51b53eb51aa8b951aa871515b1e05127b5850ffc0250ff9b050d836c50cb9da50b509e50b50765072858507284a506946950598aa50449b7503732150371db500fbed4febc0f4fc2c954f9c89c4f4abe24f3d267,
  0x5499b34547ea0a54772f1546a1ec545738d54291b2540c81f540bae454038ff53f798153f791653b702f53b4b1553a5bad5373a045347a9f531ebfe52c343752b33df52760a6524b352520b4745207c2f51d00ae,
  0x573a2ca5728423571ec10571eb44571ea73571e44b571910656f7bd556ccbce56a6866569cb63568ea70568e9ba568e95a561723b55eea9955c63d755bb0b755af44d557c2e0551812d5500bde54d84ae54cbbd3,
  0x59f22a8599788859781f6595790a59423355915813590f9a358d317f58cfb6058cdb9c58c6145584eb59584d0ca584d06957dd96057d1abf57c1caf57c1ad157c187b57b420257a29345793b745770a1c5768998,
  0x5bd112a5bb8c995bb22c15b8019a5b8012c5b743ee5b6f4045b6f34c5b6f2805b6a4725b3d19e5b394715b153af5af6b0e5ae59d05ae4b645acb88d5acb86a5ab2c985a6db665a1c3c45a0503259f99a259f6281,
  0x5e5d1a55e553b35e17a1e5e02c5a5ddf1155dda34a5dc134b5da5b515d833065d8137a5d663f25d3d27b5cff4205cd4a065cc58be5c662e25c4eac65c44a1a5c271955c2715c5c2047c5c133c95bd19235bd1901,
  0x60c388b60b60ee60b231c60a6b8c608295b60829276072bc5605b380604302c601ecbc6006c155fda0eb5fce2a05fa03d05f6623c5f5f3b05f09bcb5eec2945ee216a5e8c2ab5e768d75e6f04d5e612b65e5d349,
  0x6366b6f634e96e6326af963059a462efc2462c7bfd62bf03c628e222628c8e36272b87625ec7662562d7623ba2661a5459619e09d6184128617c229617296b614026560f594260f58e960f416c60e08c960ddbf5,
  0x65dc86865c723a65a598465893f365812c8655fa316557209651649e64d73b164d705964c70d9649c07864679d16445a87643ba5363e9adb63e714163d620e63ab08063a811a63a80dd6377a2763779f26377436,
  0x68372b068302ae67d9bd86799c39677ebca6768b7567550c1671742267080da66e9aa566c295166c127c66bfb0366954a3667c4286664c476656431665513166550f666513b26624c6b66149c965fe9f765dc8ac,
  0x6b3c8576b3c8466acc8966acc00f6acc00a6ab4b236a6ca8e6a204906a01ca769e42ad69af0006998140695743a6904c876904af36904a6b68f843568d41d868b0ca168ab319689f31468922b8685f81a684f01d,
  0x6e360a36e360956dff3bb6df81246df81056dca49a6dc91f56da98a86da98876d452b96d1b9e96d19adc6cff24b6cac1806c9bc3b6c878986c8785e6c0cb2f6bac9d36bac86f6b7f47e6b703886b66a426b542ce,
  0x702a8d37029268701c3166ff2c0e6fcc0346fbe0306fa12556f8243c6f38aa76f383316f2bba16f2736e6f143c16f143bd6f1404e6f140446f082086ed991b6ecf9ee6ec89e16ec1b656ea02626e7ea5a6e4b874,
  0x71f2cc171f08cb71f086d719c81071739397148a88711386570e3af570d4acf70c519070c5136709b3d6709a95670700c4705a480705a2ec705a1a17051ca9704890d7035c707034864703338b702abdd702ab8f,
  0x741f29373c3b0773592af73579ea73543e57354397735410b73540d6732ab69732aa8a732a9fc732822b73082e672fc1df72dba6172c503f72bc44c72772e1726fa3e72684857259149725518d7214c4f720ec78,
  0x765046376443987637354763711176353a0761481e75ce2ff75c1b6775bc0bb75bc0917596ca0756d2d6754648f75061b874fec1a74fe8b374fe85d74fd22d74f83c874c407074ba32e744f244742b2357428249,
  0x7880877785214b7852110783ac757814c2c77ffa9b77ba41877ba27977ba1aa77b0b5f7794c037794b4d777141b776a247775c47d7757c6076e4a1d76ba03376810cd7676a567672be7766f384765a9e27652b8e,
  0x7ac41537a9ab9b7a734517a4d47a7a2d92e7a09a4f7a0390779dd3b979d21b379d038279b298879b29697990cb17972496796fa0b795ec2d795ebda795ea16790e1c1790baa678eb3e178d42ba7899b467883b9d,
  0x7e379207e243707ddb4aa7dd2b627d9b9f17d8f0207d5b93a7d0aba97d0205b7caaab37ca729a7c978177c798d87c5c1717c448217c2a1977bd409a7bbf3ef7b54b107b4d3577b4d17e7b4d1447ae6b0a7ac4177,
  0x7fcb2e87fa936a7f8514d7f5c9ef7f414bb7f1da3f7eeacba7ee894c7ee89147edd29c7ed22587ec69d77eb80537eb80477eb71c57e8ec5d7e6ab917e588b87e588b07e493c77e3e3fb
]

private def fiberData2 : List ℕ := [
  0x2a68f80292c7c028631e0284324026db2b025628c02492b9024624f022c3de021f278021f1ab01f919a01f912c01652330149a2d00fd8e700f3b4300f3a6f00ee3df00cc439002b1d2002aa860026907000582d,
  0x5513fc054b992054193a052e8b5051ab93049f851046d8b8046d8b0045093f043e942043e8e9043b36c042fb6304139800405b6603df34703df1a90357455033c3a10315bc6031405502f132902c507f02a692f,
  0x7930220777bd5071e35f06fa94b06fa91006e125806b13b90682a920661c6a0649213062f2140622966062293205c12ad05b712405b710505b68ae05a9c9905909180589486058590905858d10582266057fbb0,
  0xa741ce0a5749c0a0f98f0a0f9370a0aa9409fb4bf09d9c7609ae008099e0fa096ea180930495092920c0928b6a09142fe08aebd708949680894930084c42808262300809cc307ef1a407d325c07ae91707a6bac,
  0xd598420cb12b70c76a4a0c714bc0c3e2b10c3abaf0c0682b0bf748e0bf64b40bdc0580bdc04a0bdb83f0bc39410b6c0e60b41b790b30abb0b283200b0dba80b09beb0ae01f70ade3600aca1310aca0f60ab1aa4,
  0xf2532d0ef9b350eb83590ea21700e783540e47aa30e431470e431220e2bc710e2318a0e231670e1c8300e0b0570e0b0460e0092a0dfb9f10de74820de547d0ddc3110db7b580d9c3e70d83c200d73ae10d59856,
  0x10bb9c3107610e1049ac5102b1cb100315910019f30ffbcba0ff58d70fe99e20fe63a40fc9a700fc99ba0fc995a0fb1bc90f8a83a0f7fc8c0f79acf0f6ba600f5ab1a0f569430f569210f3e1f00f3ab3c0f3a9b4,
  0x13c13f213a5a89135a341135a2741355c7f132c00f132c00a1327a5d12ed81812e1b6d125604f1256048124f94d12159e0120d8331200b4b12004b511c61e111b5bcb118a1fc116d316111e46e110445f10ff35c,
  0x164f9a8163e2a01611853161184715f409915f406215f144615e18b115c0c701596800158d123158d10115772de1574c5915713e115651d0155f9c91529b3314df49a14c2c0f14b0297149832a1471c1f13e0460,
  0x18e31d7188c13d188c0d5187489e1874876182ac8f1824ca918013bf17f803e17e735b17ca3bb1778a39177091a17708dd1720ca4170f8e316cbc1616cb9a6169e915169d26a16913f1167144c16572f8164fb48,
  0x1bdfc2f1bc24c01badacc1ba683c1b972951b769c01b690361b4fc251b21be51b21a091b2187b1aee9761aee91e1a6e3a51a3f89b1a2221f1a1f4a61a0648319b33c81991c61196fb0019563e2193a825190da54,
  0x1e629cc1e3c9871e3c8f41e2b0d91e18c061e18a7d1e189b11d91c091d728ea1d634ab1d6345d1d630d31d5ea8f1d543811d4f9821d4f9121d0e8241d03ad21ca42771c9bc511c8782c1c763321c3a3121c1d487,
  0x20802c2203416220340f120338b7201736e200f032200eac81fd725a1fa62bf1f9c9fd1f944bb1f8d90f1f8d8ed1f78b0a1f71b941f6e29c1f66a551f2c26d1f2a2d31eed3271ed53641ec4c2e1ebaba31eb2ac9,
  0x229b0b9229b071225b402225b1b0224f9dc224b9d62240ad5223b005222f442220d94c220d91421e4b6f21c646f21b8385217eada213d8a12112299210e38a20c199720bc94020b80d22098ca7208a957208a8fe,
  0x261ac07261a9ae25fda2525f537025792b325158cc2496411249627224961bb2495c042495b4c2495a8023b22a223a9ad9239c88a237898b23788f5236b38b23553752318246231807422ecc2722e7b9222c9bb3,
  0x27a23762794497279086527684b927440bb2744091272e2ca272943b26ef84d26c38de26bbc4926b92db2697220268dc672679bab266398526638dc2652898265285e265226126442e32642c8a261e177261e153,
  0x2996984298ebb1298e812296a31f296a2d1296a10b296a0d629491e72940ab4290c29628ee10628e707c28e68cd28dac3728ad18328a5873288891928888e12875ae0285c9c1285c939283837e282183427e3308,
  0x2cb3c9f2cb3ae62c470772c3d2cd2c32b522c1b4792c163092bcb4332bc805b2bc00e22bba2902b913be2b8016f2b800d42b791d52b1725f2b068bd2b068722acdc192a919282a37c5829d7a6c29b21d129acb91,
  0x2eb7aa92e9b89c2e948882e8e3ad2e7d9f92e71b0e2e68bf42e5fbe32e3dc902e1645b2e1106b2df52432d84a412d7d0922d620ab2d6206c2d593892d499892d498f72d3e2ee2d2d8502d2d84c2cf3caa2cef3e6,
  0x31bcaf5310836530f90c43078432305b390304ba0b304a8a630493a63037b21303195d3031925301a4a82fd11882fd11692fc3aab2fb116b2f864742f6292e2f50a5e2ef39722ef32f92ec84052ec834e2ec827e,
  0x3447195344715c3427a3c3425b4934259a533ae351339035e338f236333d22e332b1c433050cb330506d32f4bd632a9b2e32a72ba329b900328244a323f97b321b47831f230431e7cbd31e2a6831c817431c80e4,
  0x3633b13361127c360fb1b35fc05435fc04b35f3afb35f347335c89dd35bbbc235a78273593ba0359102e357d0173561b3835619b635511cd350502a34ea48134e2bb534ba02834b6cad349b264347640a344f039,
  0x38afc1238afb4238afa75388f8c3388f8a0386c0c83848c1438228213818256380e29a3805a8d380597838058e537d13c537ba28e37a64a237a54c237933f6379248d3713371370cc4b36edb4a3669bce364d89a,
  0x3b14c173b14a7a3b149a73b12c3d3aebb0c3ae023a3ad40f93ad1b9e3ad03723abf21a3aa3aaa3a9c86f3a7b0353a4da2639ef97e39ef94439e33cc39bc16339bc0f0398781039039de38fa32c38dd35738cdc85,
  0x3d5dc623d10c3e3d042ff3d0117a3d0111d3cefaed3cd33c33cb80c23cb80a43cb30593bf82d83bef3833bdd4ac3bd52483bb98c73bb98853ba08663b9ea153b6e0ee3b54be83b522b03b4cc6d3b404313b331ed,
  0x3f7905f3f03a0f3ef34643edfa273ecac7e3ea34153e954103e953443e952733e78c9e3e5c91f3e5620e3e4e3253e468063e403733e1fcaf3e0aa473e050b23de80523de80433dc89453dc04033dc034d3d638d8,
  0x424e0c141fbaf241df3ae419221e417c00c41663c44162a29413c235413bc414133c404130070412e8a5410549440f114e40b1c57409ba59408cace406ba2c40579a2402399f401da9840083963fe70ba3f7907d,
  0x442b276441d956441a355441442143f7a5043c6b844387ac7437594643758e84371829433a438431da9d430e99942fe1b342ca3a942b14a042a89ea429e196429e102429d374428a493428821d427c9b7425793c,
  0x474333f47382d746c23784692a814669003464c9b2463720146108ad460949845fb93545fac4745f9c1845f9a7945f99aa45ca32f45c146b4552c9b45440014524ae4451f2f144ef4b844d490844c395144c00b6,
  0x4a86a004a793364a60afa4a420c64a420894a39a654a0dba74a0c3dc49e61e849c81c6497eb984961453493f21c48fb28748e295048e28db48263e04819a314819350480ea5147bb46647a03fb4796ca3477f9fe,
  0x4dba9d84d6839d4d52ae24d4eb7a4d33c2d4cce8454ca72084c8fc244c8eca54c8aadf4c6528a4c080eb4bddc524ba103d4b7ac454b723314b37a044b2ca3f4af51fb4adf37c4aac1ad4aaa08d4aaa06a4a942ac,
  0x50dea6350a315850a30fd509ba53507b40b507b33e5073149506d1ef504e2404ff4b024fcc08f4fbf37f4fb69a04fb43774f522a14f453b84ef4a934ecb2234ec9bb24eb62454ea5c1a4e59a194e4ba164e01b40,
  0x53f4ab653e893e53d5b1553b220253a2b375383c845383c805383841537e03b5301c5452f19ca52e839952deb145281334523981a51b524c519a3265184b0151598645149aaf513545c512a1da50f41e350e7ba2,
  0x565db06565c8385622bdd55f897955a81e65584bcf557aad6556d3c055201ac550f3ec550e16055084be54e43db54de22a54ddbfa54cd21b54c83ee545e26754513ca5445c2654349bd542ea8b541949653fa880,
  0x595f1ec594daec59399bf5906a5b58f54b258e32bc5867307583dbe4583cb6b5802a3257e9c0e57e0aea57681f8575fb5d572bb17571730b57050bc57050af56e829e56ce2b2568b964567d39c566cab55665234,
  0x5b808315b7b8235b7594a5b5d1be5b55a575b2dc355b0f1f25ae73195ade9915ac4a215a9d8605a81a495a78c5a5a482a55a263975a01ae559ffc7259dd2f059d8af459d12f659c9bf359c2269599c981599c916,
  0x5de59035de01905de01365dd2bff5db937d5da33b45d762075d622c15d5247a5d438075d1f00d5d1f00b5d0d3d05cff0155cdba7b5cd1c485cb6a3e5c8a3f95c852385c678205c54c295c3f8495c1d2625bc6a05,
  0x606839560229ff5fb13d45f9d0135f984435f81a2b5f60c895f573875f4a42a5f268025f019c25ed4bd35e94a885e93ae85e938935e8cb0f5e6e3f55e5e8965e5d0b45e5d0615e419c55e0f8a95ded08e5de5926,
  0x63741c8636c4c4636497f633345062f1c7b62e920a62e740162e734f62d6004628a35a62723866247af76247af3624784e62478446228acb618640061790c9611f3bd60c6c1b60ad8ca60ad86960a59e9609c444,
  0x66a52a6665c4a166308a86630887662cac0661a413661a271661a1b965fb93365ed3686587c3a6566b036548c3c64d9be964ba95264ae3ed643cb8264399f464278a76427883641f4c16401cb063cd3cd63c3934,
  0x69a244e699d13869981296980a3b692d356692ac0d692ab3a692aa84692a95f68db88168c529f688fcae687c8ce684819867fa81e67eaa9167d2c6867bd96567b881d67869e46779c9d6736346672cb2266e1175,
  0x6c1f1206bb341c6bad0bf6bad0906b93b8e6b7cbbc6b7ca286b7c9a16b123396b122836ae7aeb6ad7b1d6ad4b696ab10aa6aaab8f6aaaa4d6aaa85a6aa087e6aa08636a84aef6a3f96c69d987869d582f69b7203,
  0x6e37b306e1e8376e0ca4e6df03d16deb4306ddc19e6ddc09f6ddc0946dc7aae6db50866db50796d7da426d760406d6791c6d4244f6d0324b6cec12d6cc52a86ca42176c9a10c6c9088b6c7310a6c4a3456c1f488,
  0x705c2fc70192c37014a126ff142c6febb9a6feb0b36feb05d6fd74656fc82a76f93b8d6f7b45e6f66c756f5a3da6f430ff6f2717d6f271486efecb66ed0c1d6ed08da6e6e9d46e67c776e5dc916e451946e45104,
  0x72d646c727417c72259eb720cab871fb8a371fb89571ee35371e825271e432371d4bf871c6abd71c619c71c315b71c312771972c47178a4471234567111a3d70fd05c70f91cf70f7cb770b4206707db9b706c3ef,
  0x758e019757e82675429d97525082752507a74e2bd974de3ea74d399b74d392b74cd90d744ca11742d40c742d33d742d28573e5a6e73e59bc737cc69735f9df7353b3b73539b573461a373379f6732b1e572fa422,
  0x781e0c0781a9fa780344d77f042b77de13b77de0d077d78a277d787577cd91177b991377b98ec7744bf07735a0d7712c3f76f2a2276e93f776bd8fc765b2247652867764496d76448cf762c01b75c9c3675c016e,
  0x7ac6bfd7a741db7a353b77a24c087a24a7f7a249af79fe31879c0c23799a816796a9c7795d193795d15e794739f791ab10790d18d7900c9278eb99d78e5b8078d8ad078d00f378a12827898961786e4b3783981c,
  0x7cdc3677cc211b7c91ad47c6201f7c41cb17c2c8117c2c8097c15ac67c0d3d87c0430d7be00be7bb03b67ba90ac7ba90687b7e98c7b7a3287b6fadc7b6a3c77b692e97b652377b2a80e7b042dd7aecae77ad3305,
  0x7e9fa9b7e9f8f27e7d1ee7e71baa7e6dc637e6c0847e670977e1616a7e1194f7e118df7e0ac1e7dff0c57de49717dc2b887dbe3617d4e3fe7d4189d7d1f1b87d1788c7d1786e7d019f57d008147cee8ef7ceb18e,
  0x7fcda107fb11737fb11547f669867f668e07f57b7b7f201557f200fb7f0a38c7f092be7f08b1c7ee848b7ee6afd7ecd9d37ec7bba7ec3bd27ebfbc17ebfa6b7ebfa2f7eafc347e9fb62
]

private def fiberData3 : List ℕ := [
  0x33843a030a858030a84a02a58160289b66027b2a0026e07c021314d020e1bf01d105001d104c01bbb51019a2240186bc5017ec360152995015295c010416000cc80c00c303800b5abd007837500732b10003caa,
  0x6438b506068a90601a4805fd9f005e40e205b80ac05b806805868e3056a161054c3770522b0004fa03404f89ad04b9ab204aa2d00488b27045e2430437aa90418ab60417b2603fe9be03ac033035fcbf033d3cc,
  0x9082750906bc908fca4608e713c08e3c3f08c1c2e08bbab708a8c2a08a7a3808891bd08260c9081029e07ef3e807e618407d82e6079a0c00774260073b971072898907288f706bb236069a0aa0693008069249f,
  0xa491b90a3b9760a3b91e0a37a160a129430a129210a0fbb409ff3b209f3ac209f388109ea8ae09dea2a09c915b09c912709bb82e099e0cb099e06d099c857099c8460979adf093c1b209100d809084120908342,
  0xd021f50cf7a290cdfc080cdfa7f0cdf9af0cce40b0cce33e0cb23c40c8b0260c5f3cf0be835d0be02910bcf9b80bc09560ba7cc40b464350ac2a690a9b23a0a8baed0a778060a4baef0a4b49a0a494130a49271,
  0x105c10210521fc10438bc10438af0fe4c700fce08b0fbe33f0f9920c0f72c2c0f594450f423860f200360f192090f182770efab8b0e8608c0e8606e0e5d44d0e58b800d9f2d30d64cb50d559730d559540d03864,
  0x13f69df1383b371373828135949113070ab130706c12fda4412e495012e48db1289c1f123508411f09e811eaba111d230c11c310711a996c119f82a117ea1f10cb80e10b5bc210a6b7c108f48b1074b6f105c196,
  0x160319815ec20b15d8b6115b63d1155a0a515273d3150287814e29c714d704d14c5b06149e088149cc751491170145a2ee1453a4214518cd144db7a142c981142c916141c1c91418b6e1412373140e8b21407c1c,
  0x17fc41e17eb4c217d1a1917be10817bd9ce17b2cac17a82d4178929c177c0fc177712017634251749a3d17382e417133a417113f016e93bb16e715716e70fe16aa97916a88771695045168425f167309b16632c4,
  0x1b8eb921b30a781b309ab1adc2e11acd29a1abe4581aafb461aaca251a10a8719f4b5319cbb6b19bc3fb19a5bab198991319898ec1973a5d196b90c189b3ec1899851188ec7a18864531859cb218489b71830b84,
  0x1d90c101d90b441d90a731d64b361d40c0c1d40b3d1d40a851d333391d332831d251681d251301d0e3961cd9a881cd237e1cc71d11cb094b1cb09101c909c61c72af11c528a81c528871c0ca3b1ba282b1ba01fa,
  0x211086620d032a209a09a208bba620652d620489641fd62fb1fc4bd61f522931f45a111f2a83f1f0f9d91ef63a01ef224d1ee72281e792de1e2ec061e2ea7d1e2e9b11e1c1261e1c1031dde1cb1dca4291dc6477,
  0x23a827023a81ba23a815a2399929234c234232e9dd2327bcd232612423261052302c3122da47222d714122ab31722a21c422903a32270a4921f9c2221e43fe21e2ae721e1b2321cb40421cb34c21cb28021860c5,
  0x268e473266109e26610762648b9a2642c78261088a260623e259148e257d26d25443a225332b4251e900251e0c124ef19a24ef12c24d0c8d249286b247bb54247b9112426ad9241bb8223e322123bc0bf23bc090,
  0x284f4c3284d951282a1d7281dc81280d03b280a3e427fc87027df88d27df86a27be03127b50802798aa6278e403278e34d278cc16278c9a6277c301275bbac271b2c826e9abb26dd2be26d7acb26aa1f42697c32,
  0x2c62a512c594bc2c32a8f2c201492c1c3aa2bf436c2bb63742ba48392b729f32b2bb652b2acb92aa9c502a8cb312a8922c2a6cae92a5acb72a3ea0d2a249d02a032982967c30293abff291b428287b4272877217,
  0x2edc33b2edc1b52eca4be2e8536a2e6db592e58b2e2e52beb2e13acc2de59992dd72082dcd3ae2db7a4e2dac40a2d88c662d568292d3f38e2d343942d1a3192d152ab2d0539e2cd828d2cd44c02c7da762c6f48f,
  0x30f10d630e49f830ba48830ae358309c928309449e3093340306f8d9300698e2ff812a2fd831c2fc68bd2fc68722fb024f2f711e42f6cb5b2f632032f2881e2f2737f2f1bc742f1731f2f0f3952f0d3d02f07312,
  0x330884932f2b2c32b63be32ac1f9329708e326a9723243ba9323f35c3237c96322144a3203b2231ea3c831be43731bd1c2319715531970fb318d259317092d312db1b3108188310816930f13e530f139730f110b,
  0x347db67347db47347d9a9347d94f347d8df347723734354a534254b8341ebfc340bb813405c1533fcafc33c4a0433a091933a08e1339a47b338ea02337824a3364099336406233558da3323b043321013330abb9,
  0x381e289381bc07381b9ae3805ae5379f82d3794b8a37451e936ecb0936e419736593df36079e035fb0e735e828e357ec2335499e63538a1835182ce350c0ce34da89834da85e34ad96334ad8f03494a5c348526a,
  0x3b2697a3b2691d3b19a633aee8b63ae58b73ace2993aa19ca3a784ad3a6b4203a6a0a73a6a0833a1b02339ec20539df10e399ab253989bb7397a2af395c947395c9223926bca391ca5438943b63849bde3833b4a,
  0x3e19c013e19b4f3dda3d23db12973d903e03d6d8203d2aa963d2382c3d1f0b43d1f0613ca13e93c5030a3c33c4c3c230113c230093c1a99e3c1a0d23bdea563bcbc5e3bc28653b93a413b478b33b4785d3b411d6,
  0x3fc614e3fbb2aa3fab3d53f98a453f8db523f50b1a3f500033f35b793f324a63f2e0b93f2e0713f139623f138f13f072dc3ef203c3ee94673ec20eb3eba9ea3eb7b893ea4ae33e9f2303e9b3f43e5b0733e55ab8,
  0x41d284041a6a8c41922db4174b9c41744094150c2d412b21a411818241181124100a8b40e507d40e505f40d4c8640cf94540a222340a0b63408916d40890cf4055345404e1f24033a8240289e24002b503fcba1b,
  0x4409af543bcc7143a3a67439eacf439baa4438940043783984376372434a9e14342b144341aca4338a3143378b843378b04315140428f0f9428ec6d4270239426f8224254bbf424ba86420d855420882541f4310,
  0x475914c47591144708a0146ffbda46c5385467d494463e15d463e125463bb57463b97e463b944461a0ef4617c0e461344b45dec9045cf2d245cb247457a83245669ef4524afe44c932944a0b69448caea447b19f,
  0x49c220a49bda1049b0933499e48c49930864993079498330e497244448fbca748eea4048e84af48e82d148e807b48b791a48b78dd486c8ca486c86948478534847847481602747c1ab0479703747758c74775885,
  0x4dc6b024dc32d54d88c9c4d38b0b4cec1f64c9a9394c5807e4c580634c0f17d4c0f1484bcf1654bc61d84b8998f4b899374b4b3ad4b4abce4b3b3484b3b1a84b2817c4aff23f4ae64b64ac332d4a6ea5b4a65c79,
  0x505124b504338c50402eb503db1850332e2502bc6f50203d950102b34fd50a14f6fc654f6f3834f534334f522144f2391c4f17b034ee78974ee11c04eaf0604ea72c34e933324e0535a4dfcbee4df89fe4dea8be,
  0x537f27b536f417536f27a536f1a753082da53029c5528916a52849835272bb052484245245a355243c575238c89520d258516c482516a3785143b88513a81a5115b0550ddc7f50c738750b18f3508f35f5088290,
  0x55a2afa55a1315559590f55958ed5585355554fb1e55334a3552548354ef02454db25a54da46a54c727c54b385b549843d547a1ec544e41b54441905444136543e9595428b4954289a553e882f53cc8b153b4a27,
  0x575f3a8574d07f570f44656f521556d631d56d5b5e56c13fd56beca156b483056aeaad56a7452568ac6856832f956773c7566f16f566f0d4564da5e564bb7b55e822d55d5c1d55cbc4755bdc4e55a417755a4153,
  0x5967191594d9de594281b5936be158eb00d58eb00b58e490d58cd13f58b29fd58ac88f58871fb58840075828b71581f0ba5805bed57fd9cf57fb43c57ed2f057e2b2457be4b0579018557900dc578332f5762ca4,
  0x5b8b45c5b61a0e5b554b35b26b2b5afabe25ada83a5ab84545aaa3765aa9a505a979ac5a8d30d5a80ac15a24abf5a0522059e4c9b59ce98759ce8f459c187459a1399599a411599a272599a1bb598b3915971a33,
  0x5cd0bcb5c9da955c883f35c87bd75c7c2135c7abc15c7abbd5c7a84e5c7a8445c4b4615c4ac765c43b3c5c439b45c313335c1a3ef5c1613d5c160d55c099065bdb9865bdb8e05bb998d5ba63f85ba4b8d5b9c308,
  0x5f1bb645f0bcc15f08c565f04bf25efccbb5eb222e5e970215de3aae5dd29a35dceb115dcd9425dcd8e95dae93a5d931345d9301c5d891745d890e45d3dc805d3daec5d3d9a15d2d8005cea98b5cea8f55ce0460,
  0x61db31661d5c9761a899c616395260f6c9360f3c1460e73dc60ba1a060a3add609837060809b3607bcba6072b20602689f602689460268015febacd5fe18545fe184b5faf2c05f9b22b5f563435f5626f5f31a1c,
  0x663091f661a1806618c4965c03e665a5262657b43b650c0c6650c08964f72ac6482be3647dafd646f23264492f7643e39363f7bf562b83c362ad18c62789a26249a926241c636233a4c62064bd62062a761e6c2f,
  0x67dec0d67deb3a67dea8467de95f67822266781bc6677dabc6775aa86740135672a99d67194a066df41a66d983e66d908266d907a66c4a6e66c49bc669c9d566910fa6688c0f6674c396671b5666320bb6632091,
  0x6a5b2f66a2e2ff6a1611569a63ea69782c9695c9c1693529d69308c369308a0692a05c69158a2691587569141e768ecbf968ac48a68a89cd6891a2268858056859390684cb9b680d0ad6805bf167e52e067e2492,
  0x6d2f9c36d2e4696d19c4f6d063a56cc2ad76c8fc216c84b386c849b66c73c556c24c2b6c2034b6c159f76bc6bd86b7e0ea6b279756b1cc596af1a126aedc026aed9b06aad2066a9445b6a7b2526a7945a6a6fba7,
  0x6f571786f570e56f4b98a6f4b9676f2e3b36f28a646f26c516f231666f231326f0e39f6f078356ed6a0f6ed12616ecca8a6eaf81f6e53b346e27b286dd7c646d72bbc6d72bb86d728416d6b4626d6a4416d61313,
  0x717cc4271671927162cb171608c271608a47124330710d3db70f61d370f606f70e6ab570e3a5370d3bba70b21ed70a3484707c9db70680a6703b80270148176fee4056fee34e6fee27e6fe90de6f9d21d6f782a1,
  0x7382b607371b6873631e5733916b72d80c872d0c3e72c7bd472c6b6d72949cc727c138727b443726f1dc7256aba7218092720f47e71fdc2671f301271efbaf71ee99371ee95e71b02007196265718237d717d2c7,
  0x762b8c47617af2760314676030e875d792f75d78f875b733575930527593043753a958753a8fd751fa1e750d1eb74d93c074a7cb474a545d74901c874549947454904741ea81740580473d692e73c501473a7ab9,
  0x787b1d2785c9e37827ae87823b0f77ed34177ed27477db1a477833dd778338f77830d3774bbe7773c2f87733010770a29b76f23b176f205976b54ae76afc40767b1ff76613fa763f80f763f80a763dc6c76322a2,
  0x7a35a2f7a02aa37a0006779bda6879b394a79b1c3479ab81979a7096797f485797e9d47972a94793a8a3793a89578fc8d778f589d78e3ca278d5a5778c61f178b38e678a83217899093787bc87787baf3787ba6b,
  0x7c4145f7c1e97f7c0ac987bc9c6b7bc43f67bb00157b9d2a57b9d19b7b9d12b7b7ea077b6c01d7b5d1da7b291177b280567b280427b119097b118d17b0839d7b082d87ad74a87a9491b7a8229f7a6d3077a410ff,
  0x7ef685a7ef62c67edfc7d7ecf9ee7ebf97b7ead16e7e9e3627e8c4487e1d46e7e0c4387dbd9187d928f27d2d0187d2913e7d1eaf47d14a667d113b57cf3c197c9ca557c8f9237c8f9017c7dc9d7c7083d7c49c7c,
  0x7ff123c7fd1c957fbf04f7fbf0487f8ea6c7f814997f6e9317f6e8f67f6509c7f5813b7f580d07f254187f252797f251aa7f22bf77f1510a7f0dca97f048ee7ef80cc7ef6cab7ef6ac5
]

private def fiberData4 : List ℕ := [
  0x28bc5b0278321024915702490fe021c8bd021c87201f9bd501efc6001e585001e584c01aec8c015e3ef01451ad0137899013786201064b000f7a4600f142100bc24400b500e00a531500453ab00250270009b52,
  0x4773b80471bee0471ba004718d304690170450c7d044a942044a8e9042f1110420b95041ecb203fd4c103cdb9c03c532203ad07b03921cd0371164032ac4f02f5c2f02e1ab702c731802a3b7d029f18f029f137,
  0x633874062000206050ce05f624705be01305bd306058b9cb0587a9b0565ad80527c3b050cb9e0509b3004d3a1104bd20104b83cb04ac3f604ac3a804ac10b04ac0d604aa9d9049fa0204969cc0481b71047926d,
  0x8ab46308a4029089b93d089b8d5089b02c088a1c00889bf00886a0c085720f0852a7b083037807fa99e07ac1b707a2bdb0785a95077d88b0759884073746a0725a6506ee3fe06cc33506bc99406bc9040644471,
  0xc118a90c064690bcb1fe0b6ba160b5c4330b584740b329990a8816c0a7cadc0a572610a30b740a248670a2447b0a141240a141050a120250a0523609ce39609bfa9d09a6bfc09844250954c5909289700914be2,
  0xef62170ecc0b30ecc05d0ec6aa90e5d42c0e53c8d0e351490e209f80e023630dfac4a0dd8c790dd48450dc58c00daa2410d5cb550d5aabd0d56afb0d13b510cf90de0cba1c80ca43bc0c88ad50c852f00c3595a,
  0x1267b451258026123882a12282ec121ca1311e70a711e7083118c4801182c5a11768c1111c9c110e806010c140210c11b010af1f310aa04010832f4106d44610481610fb8a290f9288f0f7e36b0f362a60efd266,
  0x158cc6b1587a211581bf5155231a14e5b9a14cf87e14cf863142e1f01426a081385259137d92d1343441133f03d1321b4913219a5131e07012ffb0212f74a712e1c0c12e1b3d12e1a8512d42f912a8bb91292455,
  0x186511f18349731834954182a49d18212b9181b40018132bb17fa29c17cd3fd17afcac175097a175091d1730b9f1726864170a1a316f981d16f430a16d838016d4a5f16adae016518b7164eb0f164522415dcc3c,
  0x19dd19c19b135c19b118219b111219a141b197dc3919673d819671e519633fa195b913195b8ec19469fc1925c181925a7919259aa18fd2d118f481618f010818d89ce18d736218a2243188fbb2188343a186cb17,
  0x1bb4b761b8c14d1b5980d1b5980b1b49b6f1b37bdd1b144041b1434c1b142801b0989e1b098761b03b141b024081b0227f1b021af1afc3161af12b61ae52691adf9cf1ad92c41a649e91a240d219ea0fc19e7138,
  0x1f72ae41f67cc31f5dc9e1f292931eee4a01ea60cc1e972af1e8d2f21e7f9ef1d641c21d4a0eb1d419881d419691d3690a1d30c511d000281cfc25d1cc188c1cc186e1c6c0c91c3fc891bf50221bdeab01bd7031,
  0x21a1475217023d216c9922157cbf214514e2119aa820f704920e1c8120d121d20ce82020af8c42080b36206431020503b52048a2b203583020082b81fdd4641fc881f1fc191a1fc18dd1f941781f940e51f7508e,
  0x24b2800249b126249b103248c2ae2467c0b2467b3e243307c2419c9a23d3bda23c60da23a33f1236bbd423619d6231e2c02303b0c229f3e02285443226dba5224b3292234c8a222fa9a2216ac821f8bd621e98d8,
  0x27151a72704c3d26e487826881342671bd92667353265d8c7265d885264d12f264d0f82621caf2603b0525f4cae25d43e625d0b4b25af85a255d24925500ee2543b5925240ae24fb2d924f0bd324ea02b24c7454,
  0x29d69c729a50f22982b6c2970151293e082293e07a291fb5e291e186291e0e028dcb2a28d88ad28c23e128824a4287036a27f214a27aa2dd27952b42775365275e0a2275e075274b1d5273944b2715417271527a,
  0x2bf2a8d2bce1f72ba93232b8b1bd2b692272b5b0bc2b5b0af2b538982b5385e2b51c7a2b35b092b303cf2b0745f2af03b32aea8bf2aea8902ae6af52ace33b2ace1b52a9d0152a973932a5f2ff2a52b192a4dafe,
  0x2def3ba2dd423f2dd29f92dc0acf2da53132d6faf62d6eac12d5b94b2d5b9102d428182d1c89b2d1835b2d01c052d01b4e2d01a7e2ce645c2cc04232cbbc382c5d2562c4bbdc2c38abc2c331662c331322c1fa5a,
  0x309ab3a309aa8430923e9307c80c306d83a302fa5830099d02fc12092f90a392f858212f813312f4fb2b2f2ab7c2f283702f0bb8c2eff0b82eff0b02ef59982ec14372eac97f2e8fca32e7aaeb2e772702e771ba,
  0x329f9a13239baa3232977323295332264b8321b955321b8fb31ef98a31ef96731d428e31a19d431513d13150288314d294313d12a313295f312a28f312811b311693c30fcc9330de43430af87f30acbfb309ac0d,
  0x33e7b1f33dec1e33da01133da00933a947c3398058339804a338d9eb3347b8233354be331d1a43315c20331313133130f632f680632ef2a032d529932bb35f32bb14332bb12132a526a32a3428329fc91329fafd,
  0x36dd84436ca83536b59fb36971d13694c123694b423694a75366c0c6366c089363eb57362fbc3360498c35769c535452c934fc39134fa28b34a6117349f84d3486c30343c3a33429a333420300340e21a3401248,
  0x39f824c39e747039ae93f39981a2398c21b38f932738b98d938881d8387c41d382d3c137ce00737ba4b437b5c1137b5a7237b59bb3784af8376c1b3375796237578f1373e145372c92e372697b36fc01c36dd84e,
  0x3cad0013ca2bf73c7997e3c799443c559f13c53ba43c4721c3c3f2043be31e03be102f3bc23d73bb5b813ba7c0f3b97aba3b31aac3b1c1b83b1b1203b058653afcc323ad8c993aa92da3a872a53a6ea503a0008a,
  0x3ecf1d73e9ebff3e8fb013e771193e770e13e2f3a93e09aa23df63733dafc243da2b7b3d9da203d903e73d7a0553d6b9473d6b9223d23b923ce6ca63ce14133ce12713ce11b93ce11653cb586f3cad0ca3cad069,
  0x4168c57411410f41140ed41080ea41023a240d5893406a2db40533834049a2340261de4015ab340072103ff0b253feb83b3fe6a263fbf9713fb3b543fad1593fabb9b3f801a03f7ecb33f79a2e3f1d2153ef51c4,
  0x436ac6743322fc432845d42ff0b242d1c5342c81d342c80a642bf27c429a9e2427b1804246476423d24b4237a9642224aa420028741fc8cb41fc86d41c7c9741bd0a341bd09541af31e418896341888f04186a3b,
  0x45f5a7745d613e45d38b945d3871458b997456a9f6455ec424552097454d4584533a2244d342d44c896e44ab16d44ab0cf4482c724444b0e443d28c43c918543c90dc43b283243b205443b204b43abb03438890c,
  0x481ccc2481a4a547f22f747caab547c41db477a3884710aea470babe46fe9da46fa3a646e13ad46d924e46b046846ae32c469848846822e34670066466eb5046659f54651a90463c13b463c0d046072bf45f7a18,
  0x4a4b1814a4b1164a424034a4234d4a07a6e4a079bc49e549849e530449e526b49e048f49bf82e49b5a5249b0023498c19f494909d4942b564914aef48b329848968a5488e803485ac06485aa7d485a9b148421ee,
  0x4d419604d25c524ce51ff4cdf37f4cc42894ca11094ca10d14c9dc6e4c6b4504bedcb14bcec454ba30be4b3a8394b259ea4b0d9834af13be4ae2a254ae0c614ac938e4abe0a14aa19744aa18e44a8fc354a5786b,
  0x4fc29fd4fa64474f89acd4f583c84edbcbc4edbad64edb8964ec51b24ebc8364e9a85b4e9843e4e9744d4e9323c4e50b9d4e4a0924e438e74e3a3774e28a424e2732e4df89964df89024deec964dc538a4d62473,
  0x51c838451be0b451be0615199af3518f485518e31d51512fa514a1be5142bed50f601250f52e850eb41950bc49b509d47f509b31b5098b58506f26c506cad7506b2b250453e8502bc775012b8f500118950010f7,
  0x540f90d540628253d34bb53b948e53a329f539346553914925379aa3534a94053464a25322c6252c789f52c789452c730752af2ad52719355248bc0523d20651f13ea51ef14c51ef11451d4cb951cc3f851cb019,
  0x563f2a155e4b3855e49b655e08bb55e089155db3c555d33e555c925b55bd82d55ab2055573886557387955723335560191554d3e3553e9df54fe99d54cf87354ac8ac54ac86854ac3ac546d8e6541615d5416125,
  0x593949c590fc7e58dcc9058ccb3958cca8358cc96a58caa63588f987588f8f458611d2582f2ce5813ac258138b6580d2d2580d00557bd1c357bc851573d9bf571aa30570e25156d6b5d56a01c956829dc567334a,
  0x5bba4c05bba2e25bba0b15b9d9ec5b889845b5a89c5b47a8a5b332125afb1e85ad4ac55ab2bb15aa830b5aa0c6f5aa02555a9b0d75a608375a1fbb659e633759e5a4559dd2cb59c71f459c13ae59792aa59728e3,
  0x5d38c665d3718d5d1abde5d163905d02b3c5d029b45cd18345cc597c5cc301a5cb62ee5cb29285cb22645cb04c45c91c835c842145c7015b5c701275c6c8145c0f4405c094165c091a65bfdc485bfac0a5bbe2b1,
  0x5f7aade5f6e2e95f624a15f401e45f15c865f123c75eaea975e882035e743205e5841c5e4e2d45e3301e5e1dc785e1d29e5e1a22d5dd3b0d5dc79955dc795c5dae0815d953605d8132d5d75b485d759a85d3ba86,
  0x62783b461ff3ec61e525e61d317561cbc946183a7861839ab61773bb6172bf961504ad60fa83860f6b12609b8ab609b86c60470c360470a060263af5fe14105fe13445fe12735fb1b475fb19a95f9d0f95f879fa,
  0x659ba816579976657991e652f80f652f80a650dbb7650885c64d58c264d58a4643eba1642d33264258aa63a3152639dbbd6388b7e6386c09637a088635e824635b38d631a150631a0db62df96f62df8d4629383f,
  0x67c542b67af09a679ca6767869ca677a24a672021f670594667058e866e020d66b19e166ad03e668d00466848e2667e449666e2d3666c9dd664699a664692c663525c661acab65fc24065ec43165e1c82659d372,
  0x6bc33646b600ba6b491066b2f8cd6ad94846aa5b876aa345e6a94aa769eab8569c744e69b9a0a698920e6924b61692291868d3bd068cd22868c999b68c992b68c4a54689824f685811568274a867d1cb767cfaab,
  0x6f480ef6f2d9e66f14bca6ed0a1e6ec8aca6e8d8416e822916e3eba76dda88d6dda86a6dc80806d3cc366d2bbc66d243c46cd118b6cd10f56cc2b7a6c4e0b56c222e66c073c26bf1aa46bf04296bd59ac6bcca92,
  0x72788a87278887726bc8b725a4a9722d20071b197271a31397149a62714394f71438df71403f47112237710dbe470d730870a5b3f704236d70423266feb3416feb2746fddbb06fdd8596fd02766f6dc446f59c3f,
  0x74b532474ab346745bb86744f9e37422941740587773ecb1c73bd41f739804f739804873494567333b5a73310c5732c129732590e7321b6672ef49572d723a72d44b572d103c72c281b72bc422729d260727e1c6,
  0x7820042781991c780934077df87d77df85f77dacbd77c215877c20fd7779c26772ca3577223757716beb76d1394766323476540107603c1475bfae575b613a75b5b2f75a5ac6752a9ed7524ae774d620b74c8c2a,
  0x7972a687970c27794a190794a13679310f378f010778ecb6e78de34378de26f78d43cd78d43c978d405278d404378ca4b678c8a1978b916878b913078b4231786faf17866adf785639878203d278203ce7820056,
  0x7b5eb687b2a4017b2a34f7ac73797ab79337ab1b997aa442e7a7f3287a6c0ff7a641f27a5db347a50c6c7a20ac379dd38b79ce00879cdc1579c1b6779b303379ad19379ad15e79a798e799a3f3799222c797dac7,
  0x7e220477def4877dec0c87d8d9797d7d17d7d7d1487d4922f7d35c0e7d2cc9f7cf61567ca22d07c890fa7c7e2537c139e77c131007be5b697be22577bb92cc7ba724d7ba244c7b95a2a7b778577b778467b7346d,
  0x7fcd2e17fca41a7fc93df7f80bf27f7ab117f7223e7f57cba7f499237f499017f2b2ed7f19bcc7f04a387f0496b7ef8b897ee92327e9e2077e983bf7e604077e601ae7e33b977e22053
]

private def fiberData5 : List ℕ := [
  0x1dc82501cd8c601cd88901ca10001c5b0a01c53ad01bf49201ba40801ba27f01ba1af01b029401aabee0174c4b0158b1f01181f4010821b010146c01000b200fa302007c0b5007927b0072a110044b57003a9bd,
  0x4c643304ba93e0497a230470c9504700b7043c96e03e6c6503d336a0377a9d03172d10308050030804c02ccbb802c029c02afc3d02a11ad028cb6e0237b3c02379b402322ea021d982021d912021220a01fc9ed,
  0x60d96b05dc19405dc10405d91be05d483c05cdc0305cdb4d05b60bf05b609005972440595200058788b05748530574847054a98d052635505141ff04ea47f04e1b1304e0c3f04df1d504db2d804d72ae04cdba2,
  0x91a11108f41f308cdada08c538908b211a08b20dd0884a93088439c080407c07f436107d1ab607ad003078a3c0075a9ee07288c40709bb0070744006bf8b606a810906a80d1063b0c2063b0a4063185b061489c,
  0xaf731d0af0b510ae23460ad40e20ac7c820ac135d0aa5ba90a7132f0a6e8260a6642c0a5ea550a42c1e09d645709c44c409bb87e09bb86309b242209a62600988a6c09712d909543780943865093e83209250f2,
  0xc923e80c628160c58a4b0c3cb160c291860c290e00c153b90bf0cb30bd03050bd03040bd00110bd00090b6f4bb0b584910b584900b580080b5336b0b32a150b209760b2091e0b1e9e30b101420b100e90afea33,
  0xef60ad0ede20f0ed4a700ed49ba0ebdacb0ea897e0ea89440e9aa370e861740e860e40e779e40e723a10e6997d0e699480e38a9e0e0214e0dea8b10ddf8a60daaa060d9a2e60d8fc250d4986f0ce7be60ca53d8,
  0x110b427110aa4010f637510e300610d40be10cac3b10a3ca810a390a10a3464108eb7a1074239104c3fe103d9df1025a5b10019c10ffbcb80fb3c120fb3b420fb3a750f923720f8b0140f678210f2289e0f22876,
  0x13e387d13e385f13aa8221382b7b1351c4712ba935128f266128e0b3128e05d12828ac1282868127bca0127128f126db331234ac912079ea11b8108119b977119b95311730a81173087116a40f116a0ef1127a43,
  0x1630b671620bf9161b12e1610450160abca15f42bd15e12ee157647a15701f1155002a1549c74153a36414f99dd14f331814bb99314bb95e14974af1494b5c14528271441992144115814410fd13ee4c313ecc6a,
  0x1929220190011518f132218d5b56188b005184600418149fc181214c181211417fe2a5179f16d179f0cf17643e71751c28174226a16b588616b587916ac049169dacd16962081686bfc166590b16658d616342a2,
  0x1d138c81cea42f1ce33911ccf1c21c918971c713c81bcd4241b449641b383aa1aec3711ac090d1abd8281ab10601a478fc1a1983719f90d819e243019d946b19d2466199ebe1197419c197414f19740df1967345,
  0x1f493101f088d91ec90341ea3c101ea3b441ea3a731e87c421e7b22e1e3c2421e3bc181e3ba791e3b9aa1e213691dc649b1db1c881dac4581d9147e1d8c3a01d5d3341d5a3921d3dbe31d37c1c1d1d00d1d1d00b,
  0x219da6121813f6215ba0b214fb5221452d220e7b2e20e08cb20e086d20bd28620a6c4f20a39ac2072bed200e0d31fffaf41fd78381fcf0c11fa81ec1f78b761f6f2fe1f6a0411f690b91f690711f5b28d1f4fb8a,
  0x2507411250727225071bb24e915224cd06624aaa4f23c00ff23650e6234abe42348cb1232117f2318bff22ce99e22ce8ca22ce86922bc1792279960226fc4d224035a2230b86221032921b397021b01eb21a02c5,
  0x27492cf272bbfa27069c326f582c26e01a426de13d26de0d526b524d268db682678c8426608ce2656a9f264a4b02649328262419825dc8a325dc89525c14452580cc1254b2022541b19253d924253d9052533ae9,
  0x2ab03ef2aa59752a7f1e82a7c8452a362df29cda992925470290881828fa23628bdaa928bcc59288a17c2888a52282fa78282f9ab2825139280320527cf9de27ba2c72784874277ca59277001d27562d32750b8b,
  0x2da31cf2d9804f2d980482cd49892cd48f72cca90e2cc990f2cc98ed2cadb932ca593b2ca58d02c788842c0ca2f2c0930b2be8ac12b7623e2b67bd02b5d3ab2b22a6b2aec2672ae80192acdbb42abbc8f2ab783e,
  0x306791f305b8a930441d33033c5d3012c752f9ec2d2f8fca42f8321e2f830592f79bd12f3fc782f3fb8f2f353502f25b262eafa492ea103a2e85c6e2e61c162e619a62e559ef2e3c10c2e023bb2dfc34b2dfb817,
  0x337fc01337fb4f3331bbc33073c3326543632540b832540b032454623220a2232163b532119d031acc97318b858318b84a318596c31631a13162b09312d2383113c5130fdb733099c8d307927c307015730700fe,
  0x359228b357eb063555bf73528928350c276350c12f350c0f834fb42034f218834f216934eb3d734b9a9134940b43494061348b9f8345a4a334552f33450051343b0cd343296f34328d43417bbe3391a82338019f,
  0x38614be3856b84385222d382139d381bb83380c03937c2bf137b695037b68db377081537642a437624983753949372e14b372e1103722c96370a07f370022b36c613136c60f6368d21f36252ff35e02b235c29bf,
  0x3ab7afa3a95ab13a831723a78abe3a459173a36b2d3a2db793a0d9953a0d95c39f509339eacac39e5ab539ddaf23972b0e3938417393827a39381a73931390391ec07391e9ae3918315390721938d62ce389c0c0,
  0x3d1c2953d009c53cf2b623cc02a73cb23253ca38203c8e4bd3c6c8fa3c6749e3c252b73c0f2463c0cbd43bff3e93bf389b3be31c63bcb9e23bc68aa3ba9c1b3b678363b58c933b510003b33a283b1109d3ad82aa,
  0x3f7647c3f6a0a13f4c0553f239993f1e9cc3ee22f53ea82af3e769413e764353e670c53e640813e410703e03afb3dfcbba3df595d3df59253dbab603db729b3d86a2c3d5583f3d4f0bb3d4f0913d434193d2b073,
  0x414fb3b414f9b54149a1341383144113c8540dba1a40a23af408898140889164059a1640513304028af7401fba4400308c400306e3fe02ad3fb045b3f949343f913fb3f8d3c73f8b4a73f811f53f7cac43f769fb,
  0x4366007434a088430004042fa42e42d339642d303142bf96642bf93242be321428c4b24286a12425f1d7425a3db425a210425a01e42599a0421a0f941fd43241dbc4341db19641db10241d6997416fa2941651da,
  0x46cc28a46c0a1846a02414697a074644c1d460528945ca29645a9a27453e4804505c7b44dfb8244a680f44a680a447fa57445f9d8444031e443c0e34430971442c25443ff29743ed477437fb8c4377bcd4369324,
  0x48d6a9248b043848a2461485d126485d1034853c554825406482527d48251b148022e8480198347f03eb47d111c47cb91847af3a747aca3d477c1d4477980c475c429474745a47341e6473313a47214a64709388,
  0x4bd72044bc7c9d4bbcbbd4bbb2584b564024b561b04b3a2534b2e4a54b07c314ae3b874ad795b4ad79274a844864a511fd4a3525d4a2f4444a27aeb4a15a344a053ec49dd4b649d3380495f04d48ee4a948e8b8e,
  0x4edb84e4edb8444ed9b9b4ecc2e04ebc9fa4ea70674e879d24e661c04e6028c4e4a3074e0205a4de80a54dd81c84dc54344da2c944d653de4d54c3a4cd688d4cd686a4cbe2dc4c5a25e4bf705c4bf33084bd7c2b,
  0x5056404505634c5056280504fa6e504f9bc504caab5037a77501fc09501ac0a50110775006a014fba99b4fba92b4fb23034fb20244f6e9194f6e8e14f5c4a14f581904f581364f493b74f418644f3b37c4efb830,
  0x522226d522223f51f715f51c4c8a51c119a51c112c51a0b4951a09a551979f9519235e5163c23514592051452cc5127c6f510914d508c35850862a3507630c5075c055075b4e5075a7e506518f50651375062cab,
  0x551e33e550b3315505473550126954bc2bb5497bb354883c1546da8e5447a4e5420c8e540113853fba3b53c892d533aa4752ee8c952db42a52d5287527abc55267cba5250cbf524d263522d2f0522d1d652223ce,
  0x57974c2576e48c5726afd56ef98456da18c56c09dc5692426566f162566f0f156629e756620bc56620af56401d1561b1f655d6b7455cc1405580b125554c60554e0ba554a3d555360c355360a0551fb00551e40b,
  0x5a1f3b65a1999d5a158965a0487859e843e59af93c59612e3592fafc5916b3f58f689f58f689458f28c758f288558ccc5258c739758bd0de58b8c48589a00158779cb58613cf57dd48757dc25057d3b5f57bda26,
  0x5c1d1b65bfd8eb5be5b855be0bc25bcb3fd5bbe02e5ba02e75b7ebc65b713d65b423655b3e23c5b3031c5b1e36c5aed1a35ad39515ac64995abe8575abe8465aadaca5a843235a479f75a3a0125a2244a5a20b27,
  0x5e561e55e4bc155df19635df18f05de9ac85de59c95ddc39f5db84ae5da7bf55da39805d8d0a75d8d0835d723d35d18ba65cf7bf25cdaaec5c88bb25c641075c42b1a5c379855c378dc5c3136d5c2fc0e5c1d338,
  0x612faed60fd3e560f422a60e389260ddabc60c41b7603598b60358f56034a1c6012906600baf86001b0d5fcac5e5f7e3f05f5cb815f453395f452835f451655f354135f352715f351b95f3516a5edfbd25e99ca2,
  0x626b4416268bac626212962343ea622b978622b8e56212c766205ac361f6caa61ec96861ec93061c346761b718e618593361801236180101617341f6150a0e6150082615007a6143bc96143b366143a3a613f24a,
  0x65249d9651545c650abdc64cb37d64bf0ab64bf06c64b0156648b29a6489aba647a08e645b9fe644ca5a64180cc640048b63f13df63d130163c520d639eae5637e2c66361400633a47d63129c762cf49f6273b37,
  0x677c1916716c0c6716b3d6716a85670aa3067092f966b044c66a2414669948166874b96673b4066523666646a0c65f106b65ec43965d444665b2b7f659f49c658039e6569a646550a1d654fb17654e2e1654c2f6,
  0x6b4c8d26b4abcc6b000da6af91616aed4376aac3d96a660566a660426a1dc686a192d469fbb4a69c3a8869b795569b78fb694e9ca68c0a48689eae4688b81f682602d68242216823c5467e9b9967e9a6867e9829,
  0x6e469b86e438a26e438756e122096e0b30f6dffb946dab2516d799e16d780526d780436d71add6d6fbf36d680ea6d3dbcb6d1c3f46cce9e96cc19736cc19546c9eaac6c3d2db6c0ec496bfcac26b9045f6b722b9,
  0x71191a270d1b7070d0b1170d0ad670d098770d08f470bd1c4706f91b705f010705901a70568d77054332703915970383bf700a0bd700a0726fe90f36f604b46f0fc4e6f079476f079226effb356ed5ad56ea1945,
  0x72ed89972ed86272c9835729132a72908337270b20725c9e072499f27238c6d7210a81720d01371f709871f705e71ec2a171e135b7189b777189a4c7182bf8717082f7169b9a71639f07157262712e353712001b,
  0x776e1b276c447176a8b8d7645b2c762aa2575f9a9075c84bc7592256758221475511db752a3a57523203750a43c7504aa0749e13f7453cb7744f8237438af1742194a73f637e734b25f734308f730fbb172f10ae,
  0x79923547973aef7964aa879603c4795934879591a8792495a791cc89791b3dd78dcc8378da1cd78aa2e27895cc07895c6378958ee78843987878ad0784bc72784692a7843a6577ff42177c101c7780ba3777208a,
  0x7b141467b140e87b09a987afd4697aecb6f7adeb1b7ac4cb57aba2247ab6ade7aaec797a902bf7a8b2357a87a457a5f40d7a5f33a7a5f2847a5a1ce7a3f49a79f83e279b739579b4aa679a609a799f2c07994ba8,
  0x7d05b437d05a6f7cf69137cf68ec7cf18547cf184b7ca0b597c9187b7c8d1b37c8bbe07c6f2b87c6918a7c691677c522b37c512d77c488027c22b477c229a97be282b7b7ec567b704537b5600e7b380807b23b2b,
  0x7ff93da7fec97b7f402b07f370e77ee91437ee91217ea9a317ea897a7ea891d7e8925c7e484ad7dd983d7dd93637d9db417d9da747d85bae7d7dc1a7d682b47d602177d3da327d2a03b
]

private def fiberData6 : List ℕ := [
  0x2551ff02188a6020a9cb01f9a3301dc24001ce37201aa80401a11c60199bd50161998015bb5301572f6014bb8f013b0b101392d800d0bb300c902400ac01b00a83f1009819e007caf8004cc01004cb4f001ba29,
  0x518c080518a7f05189af04fb12304fb10104cf13804b725a03efa2c03e2b8003bb97303bb95403b113303ac87e03ac86303abbfd037d454037024c036b957036b8fe035d8ab035d86c02ee05102ea87b027923d,
  0x7d043f07ccbdb07ccba007cc98707cc8f40770c050770b4e0770a7e07233ee0717947071792206962a506130ba0609c1c060098d05e84b605d0c3d05b890b05b88d6058a3bc0563cb7055e8cd055a1b8052cc8e,
  0xa5f80809f137c09f000c09dd06509c382109bec0f09bbad1098894609888e8097a053097a047095237108bc86608b11e9088faa0087e30908789e7082d0220821a24080a45c08038d307f783507dfa9407da354,
  0xbe8ba50be749e0bdec460bbe29b0bb92de0ba68a80ba68870ba62e30b593f80b50abc0b393490b391a50b2428b0aeec9b0ace4bf0aca38d0ac73220aba88d0aba86a0a9fba80a844a50a63ae10a5fbc90a5fbc8,
  0xe971670e8f18e0e1fa610e19ae20dd793f0db53150db1a910d1d9630d1d8f00d1cb3b0d1c9b50d0fa4d0d0c9e10ce33300cdcb190cd94740cb48990cb48620c7d14a0c7cbab0c2d9990c194640bfd94c0bfd914,
  0x11108fb110222b10f5c6510b04c410a9c8d104f1ad103629d0fcb2570fca8140fc821e0fb930a0f9ac2d0f929a10f764a70f6f4940f562fe0f412dd0f2e3ba0f1bc680f1832e0edfc120edfb420edfa750e9718a,
  0x13240c61324089131aa56130293512d409f12d409412b627012b61ba12b019112a22461296a6b1269c3a124b17d124b14812451c212351dd121c16111faa7b11f8b2611d1b2b11a51ca11630c1112138a1110955,
  0x16d23341658b92164bc02164b9b01642aed15e727615ae2e815a7c2b157fb1b156bb9a156b20c155f8c9150d1c914e396814e393014bea0d145604f1456048142e374142b18413c923e13b5357132f210132d08b,
  0x193f46d1920260190715d190712518a1c66187f36f1869a3f185aa7c184b32a1842299183c1e8182345b17fc0c817fb45817cc25b179baa8179646f177d4c0177d2d3177d029171d88a170bc4917020b3170205d,
  0x1cafc631c03aad1b860541b8604b1b15c221af99f41aea9d41abfc721a9a28d1a8ba891a802e61a5136c1a1926819f084e19f084419ed97619ed91e19ea2c719a699a19a692c199d20b1996b041943ad91942bcd,
  0x205095a201e36d201c9c01fb72f31fb62cd1fae8a51f1cb411f1ca741f1a42a1eeb3df1edd3a71eb995b1eb99271eb23271e6ec271e534aa1e3a01d1e2312e1d823501d7d4531d7cbe61ce94771cc19921cbc1cf,
  0x22232b522151002200aa421fc39021fb18021e821b21d4c4e21d300e21d20b52192c5021922c62191375215e96c214e2142146a44213a3c5213a02e211db1f20bc3ff209440c209433d2094285207f11c206e2f7,
  0x24a42be249fc2f247f19b247f12b246783f2444bd3241b4ad240fa3723f6afc23e30e223cd90f23cd8ed239da7723772412365c99234b497233547622e334a22a530622923f52259caf2259149222e3aa222613a,
  0x267eb232675b68265dc412640317263d409263b2122626483261b406261b27d261b1b126119ec260abb0260a81225fa22225e5c8725ac1a2259dc30255ab782535ba3251ec6a250cbe124e94ac24d430e24ae2e0,
  0x28128d127f331a27e538c27d391b27c0b3c27c09b4278e0152774b95276ac4827340a72734083272a221270794227078e926d510e26cd13b26cd0d026c34ae26c02c526b522526b3bfc26a831e269ab9626812ff,
  0x2a231a82a1d2ea2a131412a0b90729d12dc2996af0298743729678e72929418292927929291aa29282f2290949f28ee9ac28e490d288a2b12883cc228708a22870875286f4ba286cab228519f8284b2382812909,
  0x2be9b642bd82b82bd78572bd78462bc20342bac2ec2b9cb462b8ba1d2b7aa352b6f45a2b43a5f2afb4a92afb2d62afb01e2afab112a8d26e2a8d1bc2a858192a7d4932a5a1b22a42ac22a320cb2a3206d2a23348,
  0x2e4844d2e434292e379662e379322e0fbea2e083512e050ac2e050682d8b1c32d73a052d4eb122d450c22d450a42d2005c2d07c422ce2cb32ce11ce2cc02692cbd2c32cb43b82c421d22c379bf2c27b1d2bf747e,
  0x30ea8bb30ea89130e6ace30d432f30cdb98309c9c73099c323098c4f304e2263018a32300d4963000bef2f5f8312f5337e2f48b7a2f4682c2f0d2a92ef43392ef42832ef41652ef0bb62ec93ec2e720102e56a1c,
  0x3392b1333860f2335abd43356a53334daba3328264331308f330b9b732b137b32aa384329f28e328c431328b2bf32800b23240195324015c322517432250e431f529531d42b331682e5314ead2313485b30f79f0,
  0x362db76362899c362190835b799035b793635a5a4835959d93542ba9352943934e69ea34e303b34d812834b722034972f534961da345abf7342d22d3426c1f3422bca33f3ac433ea00333d999333d995e33c0b69,
  0x37dc85837dc84a37d131437a535b379ea1337449723723c233720207371f96436f4b6736dd20f36c7b4736c79a936c71e536c5cc336be05936b3201369c88e36740be3661445365f455364abe4363098f3630937,
  0x3953045394b2ab394995f3946920393d33f39251fa39163c638e33e538d681f38c9aa638c4b2438c424f38a432d3887b1c3879bf038418bd3841872383040738301ae38299fc381f986381f8e037f102537e2b94,
  0x3c412233c2a93d3c2a8d53c160e33bed2093be02b43bcebc13bceb663bb74593b844153b691c83b4ebaf3afb45f3acb96e3a84bda3a7680d3a7680b3a521cd39e383c39d014f39d00df39c28de39ba41a3954c81,
  0x3e1fba13e18ca03e049f13df8b733dd40bf3dd40903dd11293dc14a43db38233da83323d78b9b3d2e81c3d27cb93cef2e93cd9a9e3cd0beb3cc3b333cc0cb13caaaaf3ca326a3c939be3c8a2b73c724803c6b32c,
  0x41f488841cf99f41918204140c354132c1641329a64109ac8410211540ed97940d4217408ca86408b1dc406cacc405e978405e8e540283853fdb8393fda8d23fc3b073f2f8d73ee5bde3eb13bf3e7d2a23e74383,
  0x4422805440b28f43d743b43d59f343cec8943a7c5d43723e043708024369cb4434aa1943311d042faab042f3c3442e71a042cf83642c485042c484c42a0c624294afd428dad44273c794241040423dc7a423bbd0,
  0x46364144624bb24611a454604b2045e745e45e30b445e306145e20a345e209545e200145df817457383d45714be455f9d14544236454418345433c44505a9644ee3cc44d919744beb5244702eb4468081443940a,
  0x48ed05e48d7bb448c716d48c70cf48b307c487dbd6486541d4861a06485747048539e04842c9848411eb48313fe48133d947d7c8c47b695847b68fd47213874719bf247134bb46e21c446b729f468b1754668370,
  0x4bbcbfb4b81c0e4b6a0da4b5a35c4b41c954b3f1a44b351bd4afb8164ac848a4a929ed4a3c2e44a37c044a37b4c4a37a804a1d40b4a1d33e4a0abbb4a07b3549d08cc49a4adf49a44a6497e06b48f882b48ed098,
  0x4db91ab4d922884d732e74d3d4674d14c254d12c824d0e91f4d072584cf93104ced3c34ce43884cd71714cc33d14ca09e34c6da024c5d8a14c59b084c24ada4c19c754c0a3a64bffa4e4bda0fa4bcb89c4bc0a3c,
  0x501b2fa4ff535e4fe91854fe90dc4fbc38b4f7435d4f6a30b4f483e24f2d3454f2d18b4f2d0f54f01ca84ed509d4e9b4134e9b2714e9b1b94e9b16a4e7c21f4e7128a4e5748f4e1fa274dc336b4dc1b914db9278,
  0x53a1ba2537dc0d537db3a537da84537c4b05358457531696b530c13e530716f53070d452ee87d52ee85f51eca655191b7951888ef516744b5162a2851560f95145a92510c4a250f8b6350d7bdc50afa66506ba3b,
  0x55822155574080556a924556a9055547b58554682d550bb6154fac7854b30285486b4b547012f54700f85460884544da4a542eb2554283165400c6e53ed3b553cb2aa53c248653c1c9053c1b3653c1b0153b997b,
  0x591d3d259078e65906ad0589e041587e12d585538258333c0582ab02580f84957e236257d29ee57cc13157cc0f657b900f57b900a57ae800579ea5d57834b5577894d568b44c562625955ad83255aaa9c559c49a,
  0x5bd6a6d5bd546b5bb436e5b971175b7422a5b5babb5b152fb5b0c2395ae68c45ae33315ab243e5aa02345a92aa75a709345a4820459bc95159aca63599923a598909e598907659854715966ac159551df5953243,
  0x5d5a8065d52a085d4e39c5cf98565cf98425cedbf35ce1ab65cc14115cc12725cc11bb5cbcbe85cb6a2e5c7422f5c698ff5c32be95c219595c1d3935c108bc5c108af5c074bd5bfe30d5beea5e5bd6c9c5bd6b05,
  0x6027b295fffbf95f7dc2c5f4b30f5f302975f2f0b95f2f0715f1a0705eeb4245ec8aa15eb84265ea2bcb5e4fa495e450075e36a305e254475e244695e1a17a5e1a11d5df890c5dbe2ef5d869705d7d9de5d71ca1,
  0x6205298619c3596172242617143861573f6615739961570ee6152c2e613c9e4610f1f260fa41760fa27a60fa1a760f621860ec35f60bb2bd60902ac608ec6c6079b8660688f3604893c60440b860440b0602e018,
  0x652730c65203be6508a4764ddbac64db09764982116479262640f8d963f795663a247c639691963968e163893fa632486f631a42862e943662e846162e541e62d802a62ca45262838ca628386962388386211027,
  0x678bbb767730ea6771a55676a87467203ed6713ad766d9ac966d349d66b92db66b38eb66b194b66b1910667f994667f9046677af1665937d663dc8b65f309265a511a65a50dd65a0397658cbad655220a654c2f9,
  0x69df3c2698587f69698c369698a069658866965879695d83a694a98c68e92c068cea1a6866ad5686682668423286838b8968061f567ff9f667e7bcf67e7bce67e781167e780967e203e67d019667d0102679ec7f,
  0x6bfa9d36be0c036be0b4d6b769526b4ec606b3d97e6b3d9446b2f4c16ae81456ace3436ace26f6aaaa4b6aa24216a9c9f96a94a0e6a914a36a7ca526a6ca816a324436a2e9186a2b4856a1887869e488c69e486e,
  0x6f0e8776f009896f008f76e7f8ce6e750556e714566e329506e328db6e229b36dd410a6dbfc206dba9fe6db20966d5e2506d16acb6d040b66ce0aca6cc0bf46cb9a516c91b556c223bd6c20c4a6c0f9fd6c08060,
  0x71cac3c719447b7189a5471619a3714aaf4713abc770ef4b870ada00709fc00704eb6a7039492702cba4700b2166fe21ef6fdec736fcd4bc6fc91436fc91216fa70b76fa2b8e6f68cb26f5bbd76f5417f6f35906,
  0x74e195374b518274b511274908c77490885746ebb17433aae742f181742f116742094073f602f73e71d673c504d73a62ee730d0a972bbc1972b3960725f126725f103724689b7220833721ebe3721e1e2721197c,
  0x7820b18781bb007818b7f77ab1cc7797b40779792a7784c8876d844476c9bd876beb8176930c576873dd764839d7643aa37630a5c762105a75f20aa75d437775bdc91754f188754f1697510b03750329a74e1977,
  0x7ae80527ae80437ab4c1b7a45c337a40b567a11a317a0e8827a0e87a79e106479a6b9e79a41117997a6c799313979829c1797f0fc795189a793f067793401a790d39f78e814e784fa937832337782296278228f1,
  0x7dbe9137dbe8ec7db30d87d79a907d73c517d3c9d77d17acf7d168c07d129e67caf9f77c950307c858377c7f0137bbcc107bbcb447bbca737ba199d7b9a9d57b33c407b2cab97b24a677b238ae7af33387af31b6,
  0x7ffcb657feba037fb01c57fa51d87f7db5a7f442827f394ab7f380ad7f2e0937ee21fb7ec59db7ec347d7eb20737e96bb97e8a3ae7e813607e723217e58be77e2828c7e254847dc5a87
]

private def fiberData7 : List ℕ := [
  0x250bbd02192d4020e0eb01e220301dc89c01bdb9801abaa60147a5c013216e012b14b012b1100114a310114424010ba6300c123700bda2d00ab2d20086afd007c3a2006f3d8005d1c200441ef003c1f300099f8,
  0x5863e0056781f055fc7205242760512a7805129ab04f298904f28f704e4081046f86f045014d042c0a7042c083042b44704220bf042209003e64a0039630e03783ca032eac802aec5902848ba025cc3b0257c7b,
  0x80b20507fe82f07f4a0807ca802078a8b707832db07743a10771b030751ca1071f9830717cab0705a6906e8a4906d98de069994206998e90697b590671a58062f4a3062c2fe060545805d504f05d5048058b1c0,
  0x9df19009df13609b928209b328b098c41509694a6093b2620931161091e12d091a8bd091a87209198ac091986808d598c08d413a089fbee088e0360887c4f087dbc5087d82e087945608761e1084ecae0824128,
  0xc5b2140c583af0c3cb180c22b9d0bcd03f0bbb3400bbb12a0b953cc0b92ab50b864970b719810b719160b710ce0b6b8960b372dc0b293830af640a0abc3070aad3960aa62eb0a72a6c0a6fc300a6fad90a59016,
  0xe564b50e5480c0e52a3d0e4fb540e013220dbd42a0dae27b0d9fbcd0d94b0b0d593690d24a980cf68f30cf5bbb0cefb8b0ce7c730ccc0d30cb72200cb63910cad4930ca584e0ca58440c96a430c7124f0c6dc63,
  0x124b2501245ae9122449d121e188121e169121986411e32221199a0b112eb7210efae310b439710a399e10581ff1004c5510039330fd3aa80fbf3810f983fb0f781200f27a5d0f0b31b0e7d8a60e75a120e5a0c4,
  0x14889d4147d34b145d2e0143418514340dc13c510b13c50d613b349213962f91395c48135d9cc135b3b5135b1341358c65133c9411316a4512fb82212eeb8e12d7cbd12ae83c12942b41278a39126f9b2125ca1c,
  0x176d84b174bbcb17029ee16bc01816ae46216a119b16a112b1688b4816889a8164f28f1610c9a160bc0015ff9e415bbc0815bba7f15bb9af15acc421577cbb1560358154e9f41543a071527c3d150731d1496c5c,
  0x197e2d0195a406195a27d195a1b11948b881932c8c190c33c190c1b418ef2ba1874ab218569d2184f1d0184cc45183714318371211828234180b9cd180a16f180a0d4180413917cab4617899ce1786439176d854,
  0x1b7abe21b708ef1b6dc6f1b5ac161b5a9a61b43ac71b2d2551af1a7c1af18151aed3ef1adab8a1ad21991acc1e51aca31e1ab128e1aa2aac1a891291a6d4611a6c80e1a621311a620f61a4e49f1a12c3f19bba10,
  0x1dbac8b1da017c1d56a8a1d193e11ced1621ced0f11ce14991ccd37b1c83c9c1c83b051c83a6d1c7825b1c4d9131c4d8ec1c48ca81c338301c32a011c3141f1c1ea361c1823c1c12cb71c05bf41bf287f1b871ed,
  0x2014acd20130ff2008ada1ffaa3f1fdcb671fc22251fbe8041fa61731fa61541f9b3351f8da2a1f8508f1f78b341f73abf1f5342d1f193f31ee1c511ec68c91ea68061e9dc4e1e4d1d71e4a0411dedbd91de235b,
  0x22afc1a221cc8f21f7c2921e943621df10c21cd2bd21c5cc221c408d21c406a21ab03d21a829e21a5b2a21a217821a20e5219503e21900c72190085218622c21700fc21188f920be2cf20a44682056246201f374,
  0x24fd26a24f521624ea9da24da3b024da01224cdb2f246a17024653e8245a3a724502f2244c24a23e41fc23be2512395ace238f1002387c54237e986237e8e02347c042347b4c2347a802323bf8231d193231d15e,
  0x272526e27251bc271f93f26e941b269baf7268f9c4264423b26434c4264236f261fa3e25daacc25a5c8525a01fd2596b6e257726b255ea53253c174253c0e425392ef252515725250fe251a95f25149c6250706b,
  0x2a08b5029d41a329b00ea299b1ac296947a294dbe3291fc87290e8052901a2428fabac28f59fb28e337128d20d828a1233286c49828681eb286105a282ac07282a9ae27cbcb3276f9a1274c0772747437272ea3a,
  0x2bb3cba2b92c132b92a712b929b92b9296a2b908862b908792b769d92b62c4d2b1437c2b022c32afba482ae78b32ae785d2add1402adb0c02ad40312a82b5c2a773262a6d32c2a380ad2a22c842a1db1c2a1aa92,
  0x2e622de2e3d4b22e2091c2e1d4a72e16b172df68e32dedb152dd9c442dba3862d980322d913512d85a882d7f3d52d792a52d3e09b2d29bb22ceb38f2cddc212cc7a902cbe4332cbca872c283d42c153a62bfa299,
  0x2fc8aff2fc10cb2fc106d2fb23d32faa0582faa04a2fa31582fa30fd2f98c782f833aa2f6220f2f21acb2ef838d2ef1ac22eddc522ec94a92ec92d62ec901e2ec11bf2ea400f2ea400a2e902862e8e1db2e6f4ad,
  0x340204734012e733e347633d11a033479be331099c32fe3f532b32193241998321dc6731fb1383184865311235330deaf530d39df30c2c57308f2a730683c0301510e300e1ea2fff15b2fff1272fecb9b2fe3488,
  0x361cc6435b2c5d359f057359f046354d15d354d1253534a963510a0434e63c234e39b834df94c34df91434bb37d34ac02c34a53fc347c19134691e334678553445b103430bba3413b5a340e8b4340e8613402053,
  0x37de99d37d73e6379ec02379e9b0377a2fa3772387376d835376214f37620df3757ab937319843729182372911237172dd36ea08a36d532536d388b36c39753692b56368cad5368c826364e4b63642960363da15,
  0x39cfbab39c4851394baa439278d93922266391f3d0391a0453916b5f3901ad738e825938cac7f38c8c6e38b43bf38a91f1387b911383d3f6383d399383d0ee3824490382433638243013819ab1380b1f237e6ac5,
  0x3bd696c3bcf0923bc5b083b7592e3b5c4743b453953b423da3b1c99f3ae94033ae934d3ad81503ad80db3ab022b3a69b413a69a743a4b1e03a498bc3a498af3a474013a4734f3a3535d3a294953a00bad39d90c5,
  0x3d969063d750c33d750a03d612933d3b2093d2707e3d270633d014a23cf446c3cef9563cdd21f3cb613b3cb60d03c9602d3c7615a3c6c12f3c6c0f83c6509e3c650763c483f93c3c8b53c1b0073c1896b3c04375,
  0x3fdaa063fd98bb3fd98913fd8a113f47a0c3f292aa3f1a00d3f1a00b3f09b193ef09f93ece3313ec48383eb6c7d3e99c4c3e6c2a33e582f83e444113e442723e441bb3e2ec793e15b553e112233dcdb9c3d9821e,
  0x4273ad3427382942608ae425b3f042590394253820423a93e4227cbf41b5b6a41b0c9441599f74155361414d1c7413f02340fd42e40d914540c425a40c093540af964408bb2e40674824020a64401db213ff8c49,
  0x454dc2b44ef87b44e6af344ce46644c6a9a44ae88044888b94488871444537a443eb7f442bb4a44089a443f509f43f509443e8c7743c0b2743a8a81439c230433f1d143399c9431744642ab2e642a024b4273cc0,
  0x483f11f480826847eebdc47e442847d61dd47cd43c47bc33047ba0a147800be4778180474f2b0474492347449014727c8346feb7846e01f646de1fe4682238467f414467844a46433e945fba4e45b81e845ac971,
  0x4b9f2ca4b37b1f4b24b004b17c604b0ca184af0ba94aecc6d4adab684ac82a24aa94b94a981774a981534a5a4204a573a84a2aa324a001e64996b434996a6f496fc91491ec1e490db04487f45a486fb93484b376,
  0x4e35b704e2b9bd4e08bd74dfc9d54dfa1f54db08f24d4db164d3b0da4d0ba444ce81194ce80e14c9c1244c9c1054c78c404c779474c779224c4b4694bfa9514bd81de4bd0b0d4bce2b84bb30b84bb30b04ba48aa,
  0x50b0adf50a43dd50848135077362506910850683b95060014505bbdf5042b795013aed500c3c74fe3b854fcc0284fb78524fb78434fb60fa4f9441c4f8209d4f7e3ea4f5a2774f00c344ed2bb44ea222e4e39c1d,
  0x52da87a52d786052ce05c52c133952c128352c116552bca4c528cab65247c4351f798f51f793751cec7051a4a1351a0997519d37e519b3db519b3a0519b187519b0f45190bb65186b6b516031a510506750e0c09,
  0x552510a5519c2754f236654d5a1754cb39454b931154b209a54b0435549bc0e549446a547ba975458352543fc12543fb42543fa75543384d54051f053c32af53ba2ae53b330c5368b8453452ab5314b7752da882,
  0x576b8e6573a968573a9305717a9556fab6056e62c956d8aa9568ac5e5681aea567bbeb5677bb7566a059565dc75563ec6b561b14a560fcaa55f4c3255b2438556bc0d556bb3a556ba84553990f55398ed553143a,
  0x59b8c1859b8a7959b89aa598b0e7591539f59030cc58f2a1a58eab0f58d4b0958a4c505883bae585f878584514e583499a583492c57ff33857ff1b657dca0057c4bd657ba0a557b91d3578cb49578c9a5576da9f,
  0x5bcf1155b94c535b6d4c35b56af65b3d2575b25bbc5ad54a45ad08d25ab9af05ab7a945aac3325a94b3f5a943825a8388c5a8386e5a810b25a4f1e95a4030a5a298b65a22c8d5a1b82a59da13c59c740b59c733e,
  0x5d9217e5d921445d88ae85d76b8c5d6cb335d6524d5d1f9d65d178745d0b4105d0b3445d0b2735d083025cc0ae15c88a355c84b135c579175c4597a5c4591d5c371075beb3e45be78985be785e5be018a5be0167,
  0x61d73c961d73c861d700861d32be60f61c160b4ba460aa36d60978246078a8d5fc68735fa18345f8f08e5f8a82b5f602895f549b35f1fc5f5f16a705f169ba5ef94865ea72e45e9b8005e8e1e75e321c35e0983a,
  0x63f289763ed0a363ed09563ed00163daafc63ae90d6389bfd637a2bc635fc4b634b3ed63490566349042631d26162fba4062f08a262f087562d425f62b798d62ad36462a7a65629286662728cd620d8b161e99cb,
  0x67f0cb8679e1dc679a099679a062673f0c6673f08966dabb366c617f66971966697102667ca276664176666411e665ec9b6650b3b66509b565d6bf265b343e656629c64fa17264efbc464be247641c3f763f3b24,
  0x6b284056b2834e6b2827e6b252c16ae29596aae9a26aa801c6a9942c6a5e3c36a52b286a452f16a103ec69ce2426977ca56971a2869689c5693e380693e010692445b68eab6368e004968c89fa68b7b2b684ab29,
  0x6dd60c86d9f3be6d7621b6d63a296d44b906d3835e6d10be56cf71186ce02416cde1556cde0fb6cc60a86cc60876caf07c6c7418e6c190036bf39ad6bf34af6bf1c316be1ba56bcfc256b4a9096b4a8d16b308e2,
  0x71258dd71239d8711c195711c15c711a2e271181e27109ae570a4a8c7076be77070ab7704fcbe6ffeb9e6ff785b6fce4816f9a3576f5caa16f483ff6f320c16eed2fb6ee34716ebbbd16eb0c0f6e60a606e36bc1,
  0x7286c2f72828ab728286c727a29b727216372720f0724c2567245ac67243179723239a721722f71f0ac071e8bde71ce22671c0b0671ac8ca71ac869718bbb1717da0a717347e7172202715d13d715d0d5712591a,
  0x752f0c2752f0a474c09ca744b966744b932742f11b740d3a373f0aad73ce05073ce04c73c2221738625e733fa527333a6772dd14972ae12672ae103729607d729605f728d840728c2d1728a3d2728714672870e8,
  0x776ca7a776c9a77757b2d772a9c8771747c76fb83376dd81976da83776cf489769b81b7683ab37648abb764219476421047637cc1762d8277616312760389375f99927580084757c39275692ec754734775471a9,
  0x7a9c8887a8417d7a841487a3b4ac7a1729d79f2bb879da15279c0cb0798f07079424bc79272a07924c96790b3f178da20e78d281778bd9cf78b1c26788001a7861320785137378269b77803bfe77dec8e776cc17,
  0x7cf89ec7c5b2c47c2cc237c233fa7bc5bcf7bc5bce7bc58117bc58097bb248a7b980257b963377b6e17b7b5049e7b2f3457b2f18b7b2f0f57af516d7af50cf7af236c7ad43c67ad20a97ab8c227ab34197aa2c41,
  0x7fdbb657fd301d7fa5a0d7f953237f8321d7f052f47efb3897ee1cb17eb80217e814b47e5e2547e0940c7e0933d7e092857de1c807dc303b7dba3147db6ad87d4b0d77d202917d082ee
]

private def fiberData8 : List ℕ := [
  0x2a094702a0922028f8070285cb7027abd201dd1cb01bd10b01bd0d601ae93101ae8f601a6998017e019015fbdf0152abc014d37c00f92be00dd36c0090a3a007222500613050055afe00321b70030c64002694e,
  0x59c87b0562a180536cae053102304f793904dd35c04b22cb04a5bb5049ca4f04730a9046e449046046b04590fa0408b6404008ae03bf3cd03b782d03af064039603603759a102dac0702da9ae02d640f02a610e,
  0x8138ac0813868081010f08100ed080412807d92f9072db88072b870072808e06fcb6e06e031c06da2ab06ccc7706afa81069ea060699ad20672be8066326e06631bc06614790641c22063e447061d0ea061bc09,
  0xa28ba10a25b140a2526b0a1720a0a0bb0109f920d09efbd309cc97709cc95309b1b7209a04300994bdc09788b2096f4b60966964091a058091a04a08d116c08aeb12087d4720876411087627208761bb084d8cc,
  0xd0dc3c0ce818f0ce81370cdb0350cd70970cc6c840c9b9290c790020c093d10c043290bd441a0bd228e0bc3a160bc2ae00ba6cb80b95c0a0b6daca0b3803e0b1b1f80b0a8280adfa190ad13740a77b200a5794a,
  0xfae8ff0f914c40f888520f888430f869b80f7a9830f629c50f5d4ad0f434040f4334c0f432800f36c380ec81ee0ec42c20e8b9b20e754170e7527a0e751a70e67ca50e5311b0e45a460e19b690e0ba630d4fc85,
  0x1174029112e896112729e10f90e310e2a3810dda7010dd9ba10dd95f10af8211091256105a0c6105a089101995d10199251016bfc100e8b4100e8610fd44050fd434e0fd427e0fc73380fc71b60fc28320fba17b,
  0x143fbe2143abce142639213fec4813e499313e495e13d4b8513af2ac133883a1309a1212f70d712b5baf129224d127ccc2125901f124fb2e123d07f12318e71208ab211eb36a117894611788e811744af11742e4,
  0x174407a172b3bb16c595816c58fd16af2c6166dc5a1655b1d16169ef15ba14215ba0e915a10d3158f08f158238b154d09d151083314ec12f14ec0f814e414114d110614ca23f14b80b514b7bc614948fc146d911,
  0x19b3a8319300a31930095190ca0f18f702a18ca87d18ca85f18be40218be1b018bc9e218b538718758491861038184783b183db09182727818271ab17caca317c1c8e17bcbd017a7469179baa6174ca591744082,
  0x1c8ba471c6bad51c403ae1c1c9731c1c9541bfe2881bf4aba1bd904e1bd90441bcd9d31bc2bf71badaef1b953241b6f19e1b4f4161b4f1a61b2a1591b213751a8faa21a8f1ff1a6db761a5aa0b19fa30b19b3b39,
  0x1f4110c1ee6bc81ecb4231e9a4261e7a3701e75ba01e6a41c1e562b81e1b8eb1e15a1b1e1108a1de98881dbcaec1da4b5a1d608a21d608751d4fbf31d4a2ed1d242521d0c8b71cf04621cee29b1cdc4571c9a01d,
  0x210aae5210801c210042720f8bb420f882f20d4b4120d4a7420af89b20ac4bc20a4ab72099a1c204242f203025b2028a2020283b320269151fe4b671fb445d1fa09521f9d2771f981d41f7f1381f68a321f4a1e5,
  0x23321bd232725d23170c922f3a4522ae10822a9b8c229539c22670c5225f3822241197223dad62227478221d494220dbdb21fabb821fabb721fa80f21fa80a21f999921f68be2169134215d119215d0e12141bc2,
  0x25838c7258388525568cd2547321253c0ee251498d2511af624d235724ab2ae24a38e624a1431247eba4247943b240e257240d44a23f499a23f492c23e421023e232a23bf30623bc02b237a188237a1692348b33,
  0x2759260271d1c3270e182270e1122708b322703cbd26ecc1d26e9c2e26e0cbb268f804268c19b268c12b268514c26851142683aaf266caf5265c4ab2621b4b25ffa9d25dc15b25dc12725d344025d24342593c9a,
  0x29b605b297941b2976b95297123e290fa6928c837128bc97828bc8e528b803d288fa03287c831285abc428573962838b9f282838d27ed08027db47527d8a1127cb07c27a011a27a00dd27852a42780b31276713e,
  0x2be10e02b949742b948e42b754682b15c7e2b133c02b0197c2afe23c2aef3cb2aed3da2aeba982ac61852ac60dc2aa7a302a910372a7c00c2a7bb7b2a760982a7605e2a6336f2a593a52a4d1a32a0a0f329eacb9,
  0x306aa8c304532630260c02fbe47c2f844502f45ac32f124652ea7c822ea12652e6b8132e59c702e44ac82dea9172dd4c9e2dd4b112da6cba2da6ac52da681e2d62c422cd48ca2cd48692c31a762be6b3f2be1186,
  0x329492332949013254a14322b0b6321e49b3207a3531fec3931d22d831c1b7e31b7c96317c853317c84731591df314a176314a11e31078cb310786d310780130f698930f68f730eb243309b2df308b44d3073c71,
  0x352a20034ba24134754893464bf6346097a346091d3453a9c342544f34188783415b0f33cf3a833caa933391b0a338815033880db337fa97330e1e132fbb6b32f71de32f043a32c39c232bb8813294bec3294b8f,
  0x37962343794b3c37949b43769107375f0ce37252093722ba33716c2936ea2bf36e4c58367e073367c074365f480363cbbe363cbbd363c80d363c80b360748d35ff8f235de34835de1a835a82cc356ab233550a2a,
  0x3adf4603aa403f3a7d2ea3a49bff3a469f339e935839e519f39be9a4398235b3955bf039553b63945ca73916b51390634a38a1354389190a38733d9386cb0c386b25f3860a1f385b8083839ba937d0b1337b937a,
  0x3d261f43d0e0ba3d013913ce58243cd1a013cab13d3cab0d53c69b553c4ccbf3c042c13bf49183bf24153bf0bfa3bbf3b23ba39433ba39213b733793b570b93b570713b3dc8f3b044b03affc813af38a73af3883,
  0x3f2abbc3efa1f23ee54b53eada053ea31663ea31323e9cc453e8645f3e6baaa3e48c7a3e479dd3dd6bd43dc1bcf3da9bf13da7bd83d943193d7f88c3d7f86e3d7ec0c3d7eb3d3d7ea853d4e9e03d462de3d3d179,
  0x41871c1416cc6c4164291414d055413c010410ab18410412e40cb2c740c9acf409d981409d9164098a8640919fd4070180406e35d406ba3340208bf40208903fdbb163fc79e83fa3c323f9fb9d3f7a8063f70c93,
  0x44abadb449e317446a9f6445babd44349fb443141943e631e43c3a2c4374a9543693e4434e24443372d44330850433084c43278ad42e5ae7429320e426628b4261c8b4261af44261a6d4252a1741db1fa41b418e,
  0x465909a46538f9462f9754624bbf46228a6460e1d945fbae245dbc0845dba7f45db9af45cc2fa45c919645c910245c628745b924045ad42045993ab45962b145702f8456e90d4560c4e44f3bee44df4b144ba9ca,
  0x49411d64933b34492a120491742a48dc06748d144b48c39d8486f473486c0204863c144838054483804b48250bd482507247c198b47c18f547230d247109c0470a83446ff1ed46fc4b346cfbe946708bc46708af,
  0x4c1b4244c1acaa4bd2b604bca9e94b8b2d74b3d8114b3d8094b173374b12b9a4b0c20c4b039334ae74354ae1b2b4ac90864ac90794a81a624a7dbd64a6e3814a6d3f54a573fd4a393284a332fc49a204149498c8,
  0x4e8e88b4e8cae94e7189c4e62a944e200ef4d9fca04d9bc3f4d8cbeb4d442674d3d48a4d36a134d34ac94d290654d27b474d279a94d231dc4cdeb084cd63ac4ca7ab94c81c374c78ab64c3d40e4c371e34c28ca4,
  0x50408b850408b050394984fcc2d94fb50bb4fb50914fa148c4f840a14f7396f4f738d44f71c4c4f708514f693684f3842d4f1bb934f0141f4ee7aad4ed78d84ec51244ec51054ebb88d4ebb86a4ea22a14e9b2ee,
  0x53de20753b641e52ec36252e8c5152e39fe52bf9bf52becb252959005244be151c5ac451c58255165c975161282510c0da510a1d150f1aa850dc3d750cdae350b70de50a81be509ca8f509737f50870165078b27,
  0x56209c855a3b4055a399055a393655a186055891455562386555626a554fc3e5547b355535c215521027551ea8a550a13f54fd2f354e93ad54db36554c6b7754c0ca954a63a6546ec43540c14953f28b353f285d,
  0x5961307594546659342e1592a0a8592a08758f89cc58d81f558c2bde5886229587b2b0583383958321cd57ff3c7577545e576e98c574bad1573c9f7573bb8e571f80e5710a6657064a25704a2656eb1e4565d28d,
  0x5b918945b8b1725b7b42b5b5d8775b5c3d55b533ca5b4a2d05b0fa505b023785ae80305ab3c0b5ab3b3e5a9e47f5a9e3365a9e2f05a8946d5a2984f5a298485a182da59d92eb59bea925999c61598f1ad5984253,
  0x5da71a55d909d05d8b9625d8b8f15d82ba75d72c565d70b045d689655d3a2a75ce63ea5cd616b5ccd13c5ccab1b5cc319c5cb3ca15c99c9f5c70b255c479ea5c0fc885c0a0055bf43635bba22f5b992225b9189f,
  0x5f6b0125f582a05f48b2d5f2f9925f0f4105f0f3445f0f2735f084765ec34445ea899d5e8992d5e8925a5e62afb5e5faa35e5d43d5e3b1135e3b0ec5e2c1715dffa4c5dd00035dc912a5dc6c255daa3505da7349,
  0x618c33b618c1b56157c90614585661458426122202611d491611881460bdc5560b0884609dafd608ab616070c41606d25560229f160162dc5fe835f5fe1b0d5fcb3e05fbd85c5faa21e5f98b905f8e83c5f6b3b1,
  0x6353c3363453c963423f2630586f63030b162ed30362de36662cc05a62a8315627c157627c0fe627ac9562781c762602d3621c866620f8aa620ac3661fc19161f625161b724e61b539b61b381861aa84561993f4,
  0x6675b3a6675a84667595a6673bf8663f418663f279663f1aa6635022662e2c065842b46583161654824a654701764e3a5e64d43ba644aa0464404b4643e0ab643e06c6439c63642a13a63faaff639e346638ba15,
  0x6a1ba086a0133069ea39869d740169d734f69b63b06983268696c30e694b91f69350c369350a06922cc06917bc5691626468529c46835bcc67c8a7c6792467678631f67629d26723a4b66fe21a66ba1356675c0d,
  0x6cae9a26c9e8926c9c4036c9c34d6c340576c340466bfa3ed6bef1c66bcf0156bc89ac6bb284d6bac16a6b78c7b6b4339e6b279706adca236ac9a996aa8a496a6c9876a6c8f46a6032f6a37a376a2b3fb6a29428,
  0x6ebc2276e9d97e6e9d9446e748d96e65a286e414be6e3c22b6e101eb6dfcaf16dfb0406dc6b526dc62a56da2a246d9e87e6d9e8636d753536d1c9606ce49d56cd9c526ccab1a6cbf2f76cb589e6cb58766cb1859,
  0x70d399470d390470c723d70c61ec7083be770829fc704e02c6fff8c26fff8a46ffa2cd6fb882e6fa1c066fa1a7d6fa19b16fa00c16f83b596f821a06f718e26f111da6f081956f0815c6efec6f6ee5ab36ee4b7d,
  0x724f3e5724f3aa724f155724f0fb7248bc37217a6c71fc3b971d345471ce14d71cd09371ae9d771a945971a141271a134271a1275719632c71371f971319db712cae67126bf97117bdd711029a710cc6a70d81e7,
  0x750a45c74f535e74dd492749f248747c3ef746b163746b0f0746a909746a8d17425aa9741398473f99b373e941373e927173e91b973d2a3673c8bfe739fc53730caf272ee81a72da2ce72cb800728da3b728a45b,
  0x78e129678d8cc178a4a9f789b4ac78968a5787117f781138477ff46e7794483774a30276a79c9769414f76940df76924467677b1076703227660a7b7627a1d75d3b0075962bb759039475884a6758449d755ea61,
  0x7aedba27add1687add1307abb2897a833977a6e2e87a6e2907a68a547a1897d7a189487a1822d79e642c79bacc3798a96d798a8cf797f11c794aa21794894b7948910792a81b7913486790d93b790d8d078ed86b,
  0x7dd84877da84a87d9f9e67d7d3e67d093997ca4c747c442dd7bd5bc17bbea5c7ba636d7ba2a317b9b47d7b969cf7b963457b961267b961037b7fa427b752587b533567b363807b27a2e7b0a3437b0a26f7afe9f0,
  0x7ff91517ff149c7fe91ce7fca8997fca8627fb61567fa016e7f7cc997f6c3837f6bbe37f593737eb7b897eb1a397e9f38a7e899407e790c47e6a2b57e3a8267df418a7df41677ddac00
]

private def fiberData9 : List ℕ := [
  0x36482c0326ca602feb8a0289a10028239e0275c410270a08023f985023f8dc01cd02401cc29801a9a54019f237019c8cd01968c101502c60107b1500e29ac00a1a2c0096b8b006f98b006f8f5001cb070016afe,
  0x64bc4b0620a39061b39f05fec8c05d1b3005a012d059796e057eb7005708e705561cc05489e5050481004c5b5804bbb8504b9ba5046e9dc045646704239d90410a9204031c103ec19f03c32cd03ae2ca03aa301,
  0x86aa91086a1da085fac5084747c08432da083dad307feb7c07ecc2207913950787c1907662570764485074e1ec0727b1b0723b390723a83070fa0f06cf36806bfba4068d95a067228e0663a3506622270656327,
  0xcb510f0cb50ed0c7909d0c77b320c494ab0bb820a0b94b860b4d92e0b0c0530b0c0470af6aea0aaf8490a7417c09f2bb7096c117096ac980961226095526708f825e089a23c08961660896132087280d087280b,
  0xf463930f41c780f3ab890f369a10f1f9570f1f8fe0f0c8980f0c85e0f07b840ecf06f0e8b03f0e701c50e130800dd5a5c0db232e0dad4b90daa8670da8aae0d9c0d80d4332c0d37aa40d2f2b20cfcbd80cf5c63,
  0x11e5b9011e041211e034211e0275119342c11602a6114f3fd113019d1126c0711269ae111e00211092c810f381d10ddbdd1097cb7106b201103582510160140fe9c450fdc4700fd29150fcb3d10fa185b0f99b9d,
  0x152d23f15120b214fc91314fc8ec14d919714899651462ace14441991418c2613913e3133c3eb13230131314c9e130726612f92f912dabaa129d971127688a125ac5112599ea12159d11214c68120741f1202bbb,
  0x18558c318558a0182598618258e0182204e18220441811a77180c48f17beb5d1782b0d1779a1d1765b2d172b3a916d029e16a6c5f169db28167aaa9166c22b163a9bf162a3ec1610b1615ce475158a3c615528f2,
  0x1b069b91af60811ae58a51ad70291ad03f81ab0a341a9ebd91a7a8e61a6ba0e1a52ba11a18c181a18a791a189aa19c4a8a19c493c19bda5819b03ca199bc6e1993c40194706618e330318bdc0118bdb4f189183e,
  0x1d1f8a91d1ac161d1a9a61ccaca91cb33201c998581c9984a1c8e9e61c6c1471c6c1221c630081c614711c4d3131bb02af1b9f8771b462e91b3924b1b2ea8c1b173c91b1635b1b1111b1b0f13f1b06c131b06a71,
  0x1ecac051ecab4e1ecaa7e1eb90341e8306b1e81aee1e7913b1e790d01e6a4361e694831e61ab01e3c0fa1e16a961e15a3d1e1096f1e108d41e00abf1df442b1dce4971dad1f41d7e46a1d7db021d6fc311d4d24d,
  0x2092a1c207b959207ac73206ec7a2056a04202b3ff2013064200b0ad1fd59941fd59041fc0ba71fbba8d1f62b3b1f629b51f351401f1d0b31f1d05d1f0c09f1f0c0941f002de1edc07e1edc0631ed50ab1ed506c,
  0x236ea6f22f3b942290a882274b4022468882204a5a21df49521aa1e321a6c2821a382b219543f218e4602185cac21743f7215e4bb21589ef21549842148b832141c6921250cb212506d20d801a20d4ae820c8c2e,
  0x25458c0254111c253097425308e4252d88f25269ed2511b5024f38c224f38a424e18be24dea7c24d418d247117824710e5245f238244fa14244e0e2243b3db242c98e2419421241433323872b32375cc4236eb43,
  0x27482b527371c9270b42726fb32626d5c1026d5b4426d5a7326cf9e026b4c6526ac97d26ac948268c474268b931268b8f62669c9d265cbf5264b36e2645b8e25fda4e25e043b25d23882581b11254884125459c6,
  0x2937c0a293511929350e1292b341292b27429258b4292586128e5aff28d583828b082728afbc728950932891bbc287c2692873ad22861265283bb7b283847228003bd27b6bda27acc14278321f275111a27510dd,
  0x2bf53722bce2d62bb70ee2b7ec562b3a2f62b32b9c2b2c49a2b0b23b2b022492ad902f2ad5ad52a85c772a6bbfc2a624352a58af22a2d4be29c689b2979c4729748d9297023a296b149296b0fc294a84d2945ca2,
  0x2ed600a2ed1bcb2ebb3692e991882e991692e7d2462e7a2ad2e6c0d32e1ac802e032992de71db2dbe3ac2d769d32d10ae12d0520b2cd928b2cd43e42cb6cb62cad3dc2c8a3452c79bd32c41ad72c37b312c289b8,
  0x31f189031e39fc31a3c89319534b316b97a316b91d3164a0631638de31140cc30ed2ed30e987f30dab0530b22863047b2430379f3302ec1c302c4392ff48922ff313e2fa9c6c2f63b0e2f491f02f42b7a2ed600f,
  0x33c82e533bc99233baa9c33a2cae33a03253378be233781c8335f16a334840233481b033242c933010f332f4c2532e2cc132bbbae32ad26a32983d732982193294a87327c231327722d3222005320eca531f18bf,
  0x3616023361344d360cbf335bf98f35bf9373588a7035889ba3582100357a8b5356313435492b9352801f35198a235198753518a48349cbd23490b08347eb1e347b8ef346446634088f93407abb33f849f33ce95f,
  0x39091e4390742438dab3c38da9b438c30ba3835c993812118375ea903746a3636df24136ac2e6369bb4a3686c113686a7236869bb36829eb3681377367321236588c63658889363f15d363f125363abe636351f2,
  0x3cc48163c97acc3c6b3523c1a9be3b96c533b39a513aea1413acc0353abcc8b3aaf0b83aaf0b03aae0123a843ad3a61c4f3a530403a4dbd43a4aafd3a284a43a199f639e6cc239c80ce39afc343987233398336b,
  0x3fb21b73fa40543fa404b3f9e4293f961d03f8d3553eefc7b3ee73e53e961083e71c443e631fd3e2ba003e293d03e03ad83d78b623d6647d3d49c843cfd9d83cf0c043cf0b4c3cf0a803ced9813ced9163cc6bc3,
  0x421b30b421088b41f620c41e086041b41d2416b1cf4137ba2412d8b14112c2f4106c064106a7d41069b140f7c4e40f188640f187940f148e40a404f40a4048403eb1a4021222401583b400d36f4002c593fecaf8,
  0x44aa18044a107044942b74463ac4446035e43fdb5c43fb02143d819843d6bb243cda1a43b43064384487438292843763cf4357120432914b432911042f99e142e320242da16c42afb54428e0c8423ea8242203b4,
  0x4764a29475c8454722acb47152d046eb29a46e221146ddbfb46d7c3a469c19b469c12b468dc1a4611403461134d460a94d460480145f03a045ca2304578cb5457101b45169d744fb18244fb11244e509e44e5076,
  0x4936a7f49369af4900126490010348eaa1e48de35648aa89a48a40044864b97484d0a8484d0874846223483c16b482d93d482d8d5482a1b247f5aef47ccb7447bf12447bf10547b707847aa81147aa80947732e7,
  0x4adb9384abdbc84abc9c24aacb784aa2bc24a9b4964a8116d4a810cf4a772134a612894a5d9294a489774a489534a283e04a1e3ba4a0702a49cbbb349c019c49a9b9a4990c82495517e495514449391604936c08,
  0x4d5cc554d1dc7e4d1b3224d158284cf92474cceabd4cbf3494cbf1a54cbe4a84c7a1f74c108004bfc3e94bed0514be5a9d4bc50c44badb294b979a24b6109c4b5b4c34b4a9e84b2d3664b251ca4b142fa4af2b35,
  0x502bc864ff7bcc4ff5b964ff32bc4fdc3814fbc2e44fa6b194f819094f818d14f60c934f151d54f003734ef81fa4eb31424eb30e94ea02df4e901ad4e321874e320f44e2d01e4e0d3984ded9914de1b654d7a99e,
  0x522a0465227c0c5227b3d5227a85520a44c51fc03a51d1240518518a51851675168af15163bd651311d6511a9a450fd1b350e790750cc24350c7b6450bcacf50a231750982625061b7d505dc0950309fe502c32a,
  0x53e014f53e00df53d524453d29f953ce0a153c7add53b99de53942285343aaa53192ab52f41e752ccba852c695052c68db52c045d52b543752ae039529f3125283b14528219652821025262cb0523a87b522a057,
  0x56f6c7f56d22c056d031d567bbe7566939b560c3d5560135a55ab17b5591a5055778375572b1f556aa0755620b65558ab1553cc5e551521654da4a154d243e54973755489099548906254682ac543825953e341d,
  0x598943059542685934bcd5900aa558fe80758c0819588324f585b2f7585a46d5859c49582996258298f1581b970580f82057b2b09576f158576f0fd576a203575f479573ac54571c2be57112b4570fb3456febe1,
  0x5c038bb5c038915bde90b5bde8d65bdd9115bbd8035ba213a5ba203d5b9a46f5b992635b968aa5b8448d5b304c05b0b2565b0814e5a891ce5a6d2815a642175a571f55a233515a2087459a70c559982955993360,
  0x5e384815e26b485e269a85e2649c5e1c3185e1911f5e0f3f15e0b2555e091795e032645dfd9e25ddfa2a5d7b3005d663a65d4b3fa5cfab925cf2b615cbca325ca92a05c9797f5c9601c5c7d10c5c579d45c0e490,
  0x60b84a060b443260a1bee607c25d6059b37602288c602286e5fed0d25fe818c5fcc1725fc92f45f9fb715f593765f391ff5f29a6b5f1b8ea5f0b1515f029735f029545ec14575eafbb95e9c9cd5e86cbc5e3d9fb,
  0x645a82d6389976638991e636e10d630cc0062e233662b92a262b62ec6298261628db7f628b14c628b1146271260623e3b5621e32b6211c3361d6c8a61b62c3619042d6174420616eaf5613b27b60d9c3c60ba00e,
  0x66ec0da66d745c66b924266991bd6691caa662ab67662449165d7b2165bf22165b283c65a70ff65a0bc16578a5f65762d1656bb236516c38650fbef64f52c164ea4b464db4b264b433864b41b664a6b5f6477442,
  0x68f8a2068efc2a68eec4668d82ba68841c46873b0f684d0266849450684538f683830a683124c682f28f6827cb1682436a680abde67be4946792adc678b850678b84c67821f86770297675e33f673685966fdafb,
  0x6a3f4436a2a92a6a0f8bc6a0f8af69fabf269f240b69f233e69d917569d520d69d429f69c419a69c412c69bd90669b2ac269863c4694440d694433a6944284692cbab692cb7e691db87691d07d691d05f691b139,
  0x6d29bbf6cca8316cb9c586cb2ad96c799456c542a16bf90176bd34bf6b9da2e6b99bb66b679cb6b5226e6b521bc6b3bc9b6b29caf6b113df6b049646ac1b806ab0c156ab0a456a954b86a7da946a500826a5007a,
  0x6fb98f86fb13636f873106f61c926f5db8c6f5908d6f5906a6f552e26f5510e6f4025b6f350a76f350836efdb796ef59e96e59b8d6e5136d6e191526e0f02e6dcf0a66d7105c6d639356d5329b6d430976d312c7,
  0x721ec0e721e278721e1ab719bb1c7191018715b218715426d715225271501c7714d382712145b71078847103af37100a76707e4767078c887006c1e6fe741b6fe39836fdc4526fd19a06fcf8566fcf8426fb992f,
  0x751f95b751f92775090327503a1b74f70ca74f706974be022748cba374631c3740315574030fb73ffbfe73b2391736b065734cbf07325993732595e72f4bea72ee2db72e214372e212172b4a0972963ce7283933,
  0x782532f77fc05577e5aa877d82057790bb1776714a77669df775c4b377372537705123770510176cdbed767acad764996376498f076092e375e9aa375e72b675a69dd75809a3754f36c753c8e37530af075239f1,
  0x7a1d2d479f383379f087379e224a79d881579ab98979ab8f77986ca77982c48794f215794c90a78ed22478e2aeb78dba9378a0030789094678908e8788346178828c978668067863b4778639a97843c237834346,
  0x7bae1907bae1367bae0b97bae0717ba6bc07b993b87b8e45a7b8a05a7b870d77b742b87b3987c7b372a77b181617b16c3d7b003be7afaa3e7af93f67aee3c57ac03e87abd0ae7abc0527abc0437a660c77a66085,
  0x7e4526c7dd7b997dc94bd7dbb44a7d653b07d583f47d2ea257d26c627cfc3047cd8a2f7cc1ae07cbd3577c99afc7c970eb7c899c07c6c4177c6c27a7c6c1a77c64ca37c448b77bd246b7bd080c7bcf8a37bcf895,
  0x80008367fff1687fff1307ffbb0c7fe18bd7fe18727f6408e7f473597f15c0f7f0f9ee7f0e1567ef28967ee78ac7ee78687ee44ba7ed53af7ec1b537ebb1957ebb15c7eae4647e7a3f9
]

private def fiberData10 : List ℕ := [
  0x2e330102d8ab002940a3029409501a237101948b3019485d015a13d015a0d50142bcd01282940125ba600fdc9500ecba500d13a3009d0260091b9f008ba7c00852f50044024003e973003e954002e93c002d380,
  0x5939fa05743d005719ca0529c010529b4f050b1fd04f83e904dd4b5049b25c046c35d0469a6604420ea042c1bd041c44503c725f03ba49203a333f039839603824c1035ba3a035746b034d46d034009a02ee8be,
  0x7b6af307983ab07888410788002077cad4075a16d075a0cf07278d3072191a07218dd06d7c6a06bb23e06ac29506a992a06a30ba065f1d80637a3c062ec14061ba0d0607a1f05f89fb05d745805c633505bd393,
  0xa653d60a53bbc0a4b29e0a3f3af0a320030a21a0709b8aaa0982ca3096029f0927228092103a091ca55091640b091633e08bfa4f08bbb5f08a7c63087bc5d086e97e086e944085f9de084dbb5083cbf0082325d,
  0xbe74040be734c0be72800bd3be80bac1fc0b99a540b984020b981b00b7539e0b540500b5404c0b4f21b0b3e9f80b06b3b0b069b50af52500ae43610adcab30ac44030ac434d0ab5ba10ab00b10aa28360a9c38b,
  0xee3b700edbbf90ed8a030ea7c530e8bc0f0e661460e660e80e4c97c0e1112f0e110f80df9bf30d5d42d0d55afc0d4db340d179c60ce74b30cdfb5a0c7729a0c711060c613370c3c44a0c2bbee0c1fb850c0ac23,
  0x110b31810f2c7b10a6a0f106c407106c1ae105943f101032a1008c9b0ff92580ff3ad80fe308a0fdd93a0fc38d70fc21190fc20e10fab9da0f704b40f5e8bd0f5e8720f519ce0f39c7f0f2ac9e0f15c850f01319,
  0x137e9d3135cc80135bbde1325a0a130d81a12f514712f512212d5242129511112908fc128e8a2128e87512611e4124f3731211098121105e11de29b11acb5111abc3011a5cb811a244711a1ba4116ea32113a3bb,
  0x15669b11561abe155411f154b1eb153780d153780b151c135151186414f881214ec21914d431614d3a2514b7377149d22f148cc05148cb4e148ca7e145734b145194a13fc43513e3a3b13a692413a69051389aa7,
  0x174ac4f174843917122a4169784f1697848168e172168999a168992c167a99d1662a2e164f3ce164ec0d164eb3a164ea84162801d161235415b3c3315b39a315a718415953e3158d47115798ee1566c061566a7d,
  0x19664c01916ad31904b5218fda6818d8ac218c1006188d14018863da18698ad1815c121815b421815a75180a01c17ffc2117d026e17d01bc17ca9d1179faea179ca2a1791b411791a74178e1fe178ac7617559c5,
  0x1b13a861af19881af19691ae32e81ad9ac31accc3c1abd3ae1a96a131a8d9381a7e2631a7d2331a1ac821a1613e1a1037a19f396219f38f119db18a19db16719c549a19bd11319bd0ec19bb93119bb8f619a4874,
  0x1debb7d1dd1bef1dce85b1d848971d4e3941d37ca81d371781d370e51d2312e1d183f61d05c461c9d9641c9196b1c8dbd71c5fb121bf49ad1beac1d1be7bf21bd921a1b53cac1b32bb61b1cb651b19a5a1b163c5,
  0x205785620578422037866202cb68202444c2014b461fe49591fdc25b1fc48671fadc221fa99391f95a6a1f9318d1f7836d1f31c5b1f02c611ef545e1eee0451ed53e41ed2b2c1e8f48d1e649c11e4780e1e350b6,
  0x22f192822ee9ed22e508e22982a0224f02722483c322410962219b3221cdcc321b1be2219bbb02192c5521900ae214fbf5210a48c20f081f20df2d120da44320cc12920a10e6209c3ff2082b292072a4b2058c70,
  0x2564b0b25500a9254b193254b15e254328b253fb9c25001f324e9b1424e68212498cbb247736224431d52406a9624003b423d83ca23c6af623b747a236715b236712723342f42310340230826c22fd31322f2c27,
  0x2763408276327f27631af2760311274b8e2274085c27392ee272c0cd272402e271138d26b31702684abc267c317265e01b265a347265a1a9261a88425f6c2825e329325d924625c2b5e2599244256f0c3256f0a0,
  0x29ae863299a82c298b356296b43e296796a296692d29633c72947b2f29218f2291b8162912ab628ec89f28ec89428de45a28a031e2895a90285c4752831cb2282a8352829a1527b81c927b6c98277b10027769c0,
  0x2ca93bd2ca4ac82c84b6a2c84a512c0db082be64bf2be0b5c2bd11cc2bd0c5f2bc6b832b718072b3b2652b392592b1e3c62aa8a622a46caf2a430ff2a1d88c2a1d86e29e61d629e341329e327129e31b929ae87e,
  0x301dbc82fefbfa2fb01082f81c992f33a062f14ae22f114252f0f4732f041982ebf8382ea7aba2e5f1c72e434402e3cc812e13ae92e00a452df728a2d5e9e52d343742d2741e2d2018f2d201372d048a52cbb300,
  0x33b8474339031c33718993371862333922b333299e33320d932d6ac032ca95d32ca92532aa21d32451bf322b2f131a926431330f331291f0312722630a9a3f30a2a2730982a8306b93b306b8d03045005303c2a1,
  0x35a4b1d357c858357c84a355a2ab354c1c4352094d350c1d734fb94534ef8e334d59d234d299f34cfb2d34a223434a0309348194e344780f344780a34261f233f136f33eb18333e419233e03a233db3e633d7b87,
  0x39d4c2c399e9d4392b4563928adc38faa9838be9b838a9cab3882a8d387a30438744313837831374cacf372c43b3724333371cc6836fda3036e419c3695a31367a10d3679aed35d89df35d398535d38dc35c34b7,
  0x3c4aba83c3d31b3c10ba03bc029c3bb91813bb91163bb10173b9b2053b8a2c93b5aa993b489683b489303a6db6b3a664493a560c03a3f9953a3f95c3a323f83a2bc6c3a2887d3a2885f3a1eadb3a089e039fca1e,
  0x3ee08c63ee08893edac513ec493f3ebc3c23eb09e93e67c903e178013e1538c3e0b8803e093493e091a53dff9503dff8db3dcab843dc79f93dc2b7b3d042163ca49b73c8ab573c870373c7b3d93c704603c63466,
  0x4156cb14151b8f4137b9741248c14123a214112aae40fc98940fc8f740fc45440cc3dd40c9ab2409cc294096997408c4914071add4043b7f40318133f4ebe53f3e06b3f3ca243f288f93f0748b3eeeb5b3eea3e1,
  0x42ff34342ff26f42e824d42d083c42af21742accb94292b1542713884231360422b43842189ea420585141f62ad41e415241d9c3241d12e041ca2a541ba0b441ba06141aaa0e41a0ca9419d0cc418928c4160331,
  0x465a96c46473b8463023d4628c8f4604a6145af34a45a7222459d01445950924582b9845513394551283453ea8f4534ad644cfb8144cb3cf4492bad445a9a243cdbbe43ca323437eb82434f2af4337a394315ca7,
  0x493a36948cf9c848c7a1048c02bd488d3e74871ab84831c6748308234815182481511247ca90947ca8d147640154742ba7472f96e470a03d4708b6c46f99cd46ec05946d69ef46cda0446c5179468c41a4673364,
  0x4b373554b308b24b2c97f4b232fd4adfbaa4ad72924a998b54a949904a949364a79b794a519e14a3b8194a331e84a290eb4a2430a4a174c44a0a3ec49ccc0c49ccb3d49cca8549afa4749a40cb49a406d498c0fa,
  0x4ea5a384e73b0c4e6a2a94e199604e023d54def3ac4dc88c54daba124d6697a4d6691d4d603fc4d5641b4d270d24d1930f4d00a764cefc204cad8294c642ef4c59a4a4bf18224be5cb04b9a0c44b8e47d4b39487,
  0x5011a7950119aa4fd9cbd4f9a40a4f9189c4f7b8c84f7485a4f638304f5cc104f5cb444f5ca734f2e8da4f2d14b4f2d1104f1cc414ef41344ef003e4eec0524eec0434eeabf14ee4a004ed0ae64eca4624eb3825,
  0x52409f652323f752319e75221326521c208521b29151ea04051cd25e51242c65121133511501851008ef50db22950c2b4550bc09e50bc07650aa2f050984c25078c93504a2b15034afb501708d501706a5011c18,
  0x548f9d9548da405429976542991e541c89353f59a053ed87853e319953ca24153979415380b1053682f2532bc1c530891552edc2f52ea1dc52c342452c111c52c037e52b814f52b80df52992a2529783f5261808,
  0x5790069578b95a577cb24576239156f3beb56ef90a56b224856ad30756779db566eb865656165563da5255f61ec55f09b355d13d455cead055c140e55bf8ce55a2c19559a376558db2e558327055831ba550b2da,
  0x5a179585a178fd5a0d95659cbb9559caa1859ca14259ca0e959c91e35968107592018759200f458d137c58b7b6e58a3acb58a2aeb587a3365874a6b58483f4582b977582b9535829c3457baa43579cad557900ca,
  0x5c822a65c3e3035c3d45c5c25aac5c04b225bb5b8a5bb182f5baa0ac5baa0685b9c1cb5b9b0205b8531a5b838105b7eb8e5b7746f5b373635b093d25abca825a6e47e5a4894c5a489145a460115a460095a3ab53,
  0x5ede1a45eda0c75eda0855eb7cba5e8c3595e654725e458aa5e2c8a85e2c8875dff9ac5df0c3a5dd649c5dbb2ce5db50285d8cbfd5d5c3785d4ca975d4a3905d2a0a15d093cb5cdfc8a5cc008f5cbdbed5ca5918,
  0x61384bc612212361221016103b2b60edc9d60e388260e387a60e03ba60cc80060c93c460c849760b4860609cb256095c836084afe60541806046b3c60469b4601e10b601e0d65f32c775f2b3215f0ba875ef6034,
  0x62bf3666287c446272af8626443d62480de6242464623b39b623718c620e3cc6205cae62003b361f94a461ee2cc61c787b61c546561c0c4b6196237618fae461583b96152350614e126614e103613b166613b132,
  0x65a3bd8658c9e2658825365712ca654d30e653b8a6650fc26649d8b76494289644b149644322d642e9206400c8663ab9b2638d963638d8f06374a60636a27b6333448631dbd162e289b62c1c1162c1a7262c19bb,
  0x68f80c268f80a468e82f7683f82b6819bdf68142b467f5b3067c610f67c60ed67a6450677504d67670c9673b943673b92167392e566d397466d38e466cd84966a62ec663eab96610175660b2e365d398b65d38f5,
  0x6b031e66af8b726ab24596aa8ca26a9dae76a9d3996a91c846a801f76a7e10c6a3e86f6a32c096a1920b69e5bfe69c18a769c188369b8269697e957697e8fe694f348694f1a86943400690a83369010b869010b0,
  0x6de189d6dabca56da8b896da18576da18466d7cba96d768d86d708556d604426d4caf96d27a4e6d17ac76cfe4576ceba366ce62776cc022c6c85c786c6ebc06c522c46c4c4b66b7aac56b700bb6b700916b15b02,
  0x6fd38fb6fbdbea6f9e30d6f9c2356f6f3586f09c176f09a7a6f099a76f02c796ef14156ee49716ed2ac16e9b0326e8e1f16e7fb386e7f9b66e670e76e6688b6e472206e39b1f6e28aff6e280b96e280716de4081,
  0x72be9ff729ac2e72912de728c392724518e7216a4c7215839721417b71baad9718ba8e71832bf714b26d714a3bf71484aa713ead270f626770b685470b684b7046436703b1d0703085370308476ff39dd6fd3955,
  0x75d999675d990275cd44d75b5865758bbd375703b775298bc75298af75119f574cda09749f20174741c27453223744d36773df49f73aeab5739e249736911b7362161735c2cd734e81e730d994730d90472f5c88,
  0x783bbc978362577814be0780c80c7802a1177e516f77e50d477bbca0779c4897792496778a99177399c3773547c7709b2776d5b207659ab776464a6763f87c760a469760900475fe1f475fdaa375e828175d99a1,
  0x79fb37579e1a9d79d3c3779a227879a21ab795dc6e7924888790f48e790182d78f317d78f314878ea84e78ea84478cf21478ad4be78a887f78a221c788641678861a678650ab786506c7860951785c42a784903b,
  0x7d403287d081cf7cac2bb7c9220c7c812027c65ae17c4c39d7c468777c0dc1f7bf8bdb7be499b7be492b7bcf15f7b793fb7b21cad7af32fa7aec9be7ac7b067a8abb27a84ad77a2b42b7a223dc7a038bf7a03890,
  0x7ff0bb17fcd3c17f663057f16c947ee31177edcadf7ecc8707eb68867eb68797e5d4a17e269867e268e07e218737dfa39a7de2c527dbf90e7d7f1ee7d732887d5702a7d51c4e7d42a56
]

private def fiberData11 : List ℕ := [
  0x2c995002c98db02833390283283024317101fe1cb01cf29a019a129017ea9b0174c500110c26010cbbd00fc2e200f0c8600c9b9c00c046500b093a00a69f7009809d008aa5500602400052aa60010033000a016,
  0x53cca704f109704eead904d19a004c928104a282f049ac05049ab4e049aa7e04972b4047f86504342e7041796304178f003e1bba038393b03838d00359004034c919034c8e1033d12a02d643c02cb8ab02cb86c,
  0x6fd1bb06db94606db8e806d89de06bb0b606b7b5306a322b066a11b0669425065f3ed065d256063bacb06323fa060b14e060721d05f0ac405d82c505c4c8905af0ea057b00d057b00b0569c28055d9d2054abe9,
  0x8e932708dc21608be3f008b120108a442f08a292d08953fe087e2bd087c3760844a8b0837bc708352b507d1c5507ce82607c008a07971c9077d83107682dc075d94c075d914075541e0716a2306fd41106fd272,
  0xc540ac0c540680c448210c0c1510bd090c0b9d8aa0b598b20b4b0ef0b341ed0b222890a8c3770a888810a743ff0a3dbcc0a2ebf40a284040a2834c0a282800a0c1d00a078030993b7d0990a5b0973ca0094a483,
  0xe1d3aa0dfcc2b0deda3a0dc83680db883e0db61080d891340d84c8c0d7e1ec0d76b7c0d1ca990d1b8120cf02260cefad20cc8cc20ca54780c9b3fc0c8e18b0c8e0f50c711810c711160c5f1f90c5db410c5da74,
  0x104e0f610178f30fe5ab10fcf9e60f9c99f0f931620f930f10f4e0180f299d60f1daae0f174390f13a620f1017d0f101480efccbf0ee410f0ee40ed0ec54090ebfbda0e92b970e8e9c40e5ca630e342e40e2715f,
  0x12d2b5c12c7cba12c705212c704312a716612a71321270caa122a940121e423120bb1b11f202011eb0cc11d33a811d11da1184c581172a27114ba59113e3e11137cbe1127a7811279ab11164461093a36104e131,
  0x162849615e2b9315c0a9c15b73c215b031715a90921574805156990a154fb1c15174c014fa9f614cb27614c785514bc44b14b98e7141ec8413f92a413b596f13b58d4137a1fb13732331339a4913272ad12f3421,
  0x185830c18581181847440181ca441815873180695518068fb17a749017a63501732b5b1731451172995717298fe1725bdb170da9816f03d616c589e16c587616bd3e416a6bde165921c1647cb01646c6616409ea,
  0x1a769b81a6b4411a5c19e1a523c41a304bb1a2d38c1a288b31a2885d1a1f3281a1a88e19de87d19de85f19b5878196587e196586319552301923bc61921b7018f083b18c926b18aa8411897ae3188fa351886495,
  0x1cff2081ca8bbc1c938741c7f1a41c5325f1bfaa0b1be63861bc830b1b759ee1b6701f1b54bae1b504a81b45c061b45a7d1b459b11b1a3691b0e3ad1adc0771ac69491ac59c61ab4c531aa8ac11a9f4731a99ad8,
  0x1e574571e56c1a1e308ca1e308691e24b141e180071dfb98f1dfb9371dea3951de6adb1dc33161dafcb21da8a201da53611d9c3dc1d8c1731d8c1541d742f01d6cbf91d6b8601d5542c1d1a1861d1a0e01d104b8,
  0x1fdf0f71fd547b1fcca221fa68ba1fa43a31f9f2431f870241f7888c1f7886e1f759751f4f28e1f4e4681f3f2411f3f1ca1f393d51f282021eec41b1ee71521ec73f81ec52651eb69e51eb52121e810131e6336c,
  0x22c60e622be41d227f472223ca5e2227b7821cbb5221a311a21a30dd21924b9215c1b3213d416213d1a620e725a20b8b052090b2b20702f1205ecad202b1e420151f220061fd20031791fff0bd1fff0721fdf189,
  0x254784e25478442533859252715825270fd25212d4250b20924fd19024fd13624fc08f24f4c7a24e820a248444d241cb2224052fe23eb41823eb27923eb1aa23af9d923a64a423772ce234d8642315390230805b,
  0x283d854283d84b282c0a528041fc27fcab727daca527c0ade279fa18279a49e27818c1276d0702741a5d273a498271b40e271741526f6ac826b9b5a268a837264a456263f83a260d338260d1b625a38a6259fb57,
  0x2a779a52a7329d2a6d2962a4f24a29f431129b9bd229a2c9d2978c6329688022920b8a291b2bb2914ab0290c28628fd83d28d948128be82228b0b4028a8a682895c49288c2e82888c9c286f3be286d49228563bf,
  0x2d5f98d2d29ac02cc33a12cbeaf62c911fe2c8bb0a2c62ba52c449d12c1bc772c089be2c002ff2be44322be2ab22bb34a92ba8acd2b8e1332b4f3d12b4c3292b2d1a12b014802b008a72b008832af11982a77b49,
  0x2fbea1e2faeab62fa51802f89c642f5ec6b2f00c012f00b4f2eed1872eed0f42ee945a2eb84bc2e9ab2e2e760152e66c6e2dc4b302dc44312da49352d9a9062d8d3432d8d26f2d7f8d92d77a242d668bb2d66891,
  0x32b1bd8329e24c326bb1a326297832628e5321c9e3320220c31dea6131d814f31d80df31a6bce319142a316f3b0313b2b3310e195310e15c30f719430f710430f4a2930c881b30a621f306bb02302d3012ffa30d,
  0x344b4a3343201d342a30f341b1c7341601433f126433e045e33a7a5833981ff3380b7a337c983336184033600b5334ec4a333f1ac332fb5d331a1073312aec32ed44e32d53e732ca8de32c842932bc89f32bc894,
  0x368bb893680c7e36023f135f84793594b08359146c356b0353551b333524c123524b423524a75351e23935123ab350e8bf350e890350312e34ef89834ef85e34ea8d334d6aba34c10a234c10753486858348684a,
  0x395a33d395a285390790038ebc5438e682538d881e38d2030387220e383b84f383b848382fac2382418438101e037c437337b948737aa443376a89b375a977375a953373b23437282ac36ee08636ee07936a222e,
  0x3afd2663af52d63adbb843ab40b43ab40613aa7a4b3a84b0e3a62b883a55abf3a4917c3a2a22a3a2531939e11ad39dd3a939af82a39a498e39a286f399498a399496739830273968999396896a39660c4395a40c,
  0x3e8786d3e4642e3e348673e342113e1db9f3dc2b203d9a31f3d819bf3d7db5e3d19bb33ceeb2d3ceac103ceab443ceaa733cea0233c6b4c43c27a2f3c14bcd3c0f01a3bd9a283bbcbbb3bb738e3b9a2af3b5e028,
  0x41b823c41a6a524170156415dbe5415db47415d9a9415c96b414caa3411c37e40f7ad540eab5540cfaf7408d3ea40552e6405099d40274a640243803fd38063fd041c3f6909c3f14bd73ec6b7f3ebd9d73e878cb,
  0x43db05043db04c43c81fa43c280f43c280a43be93f43aca5343922a7438d46242d339b42ccbf6429c00142753004274365426a968426a93042461d34222c34421c0c042094bd41fb48a41fb05741fb04641fa2aa,
  0x46bf10346b40a846b40874698cb14670be8463b3c14634403463434d462e29345fb36745d414245d40e945ce3cb45ac85a45aa213459e3ca4589b26458036e45563f745220e34491475445ec6d43ff49443e82e1,
  0x48300d8482844f480a15a47f6ac947e508247e507a47c891547b6a9f4784b45478247d47733fb476bb254759413475927147591b94749be2470faea470f0c9470119146ee47146eb30646ea8cd46d7b6a46bf126,
  0x4ad2c474ab8a6d4ab443a4a78c5d4a3cb6f49e423f49b4b87497e96d497e8cf49653074936b23492e2c6492d1e7492d1394917437490434b490018549000dc48e52d048891f048800c648800894871add48693b1,
  0x4d300f94d1c4334d190d74d124ae4ccfc704c8214a4c8088b4c5898c4c3d4594c2c8c84c242e94c23a4e4c022c74bf7a874b92a384b813fd4b6c8b94b6c8714b510804b400844b371e14b118114b118094adecb4,
  0x4ffa3c54f9d83c4f6d16e4f60cb64f3206b4ef2abc4ea7aa94e869df4e831eb4e819454e7ca954e7a9964e7a9024e32b3c4e329b44e098c24e098a44deaa504de50454d9e4024d9e1b04d80c9b4d54a1a4d412eb,
  0x52dbb8d52db33752a9cb552a696452a09d5529f291526a360521b1e851b5a2551b3afd51b1b8f51972a25193ba25144c3f51432ef5116c3e510ec0d510eb3a510ea84510521750f621b50bc26c50b0247501d8f2,
  0x551ac935519b12550620454f839254ee33254e3b2c54de90b54de8d654d931554cd36354bc2cc54ba9b754aa80854aa08d54aa06a54722be5457a975419bf553be0ad53b04af537236b5359a94531731052f3117,
  0x58e1b3458bc45b58290fc57ea45c578ec67577a1f5576733f575c2e05746c27574200e56b2c445694b35568d9415667b82565c10e56571bd5656c3b56010ae55e1b9e55c039a55b6b64558d9db55892f25580088,
  0x5acf8b05aba1f85aa31f45aa30da5a8fa4f5a8f10d5a830295a75ab85a6719c5a4a1c35a1c2695a031b259e4a1559e10c759e108559df28859b53795969a325960ca159538ee5936246590c02b59013b658f2c9f,
  0x5d6db625d441475d441225d2d8565d2d8425d16b185cfda825cfa9435cfa9215cef8995cef8625caba6e5cab9bc5c7a13d5c7a0d55c7889a5c072ca5bdab095b90a545b8d0175ada8665ad38c35ad38a05acf8b8,
  0x5f56ada5f4bb1e5f3e1cc5f173d95f0b9975efe28a5eef3725ee1bcf5ee128f5e8695b5e869275e860a15e6196c5e5ea8d5e058be5defc695de63755de184d5dcc1e25da29dd5d963c95d8fc245d8a0ff5d712f5,
  0x623d43d6217ba461f52606195a5c6182ca2616d34a61693b86150a316145893611a04960e9445609cc5f60763e3606c2c3605fa7b60481116043aed602f113602f0ec5fecc7c5fbf24d5fa919b5fa912b5fa69c5,
  0x644719a644712c6429c0764299ae640ebee640c8196400c2263ba85363ba84763aca6a63949cd636aaa0635f461634b2fb633638b6322b246308c8f62fdc5262c3bec62bc14b62bc11062a4c35625f8bc625f8af,
  0x67e603f67d5a4567d083867d02f9678f11c677b0a9676020766f827766e881066ae2d76699a906689a7066899ba66813d3667791f666b17f6620cab65cb12865c5c8d656aa37656716564edb7b64b3a0364a3bf2,
  0x69ee10169cea7c6982192697b33669581f16953beb6944b99693b499693a381693a219691e400690e00c68fa31368e934668de25768c3b04689d448687cbe66852bb96832ba668148eb680e366680803967ff9c2,
  0x6d228e46d11ad16d103b76cf01886cf01696cdbc976cd7c366cd12fa6c8eb916c4caf36c46be06be74426ba80b16b8287c6b37c7f6b350966b0397a6b0391d6acab566ab88d26a974146a822f46a18c1969ee123,
  0x6f46bc86f21b036f020326efabaf6ee24c36ed43216ec79d86ec1b946eb439d6e8aad36e7cbf36e6aa006e2a1706e1bc306e1a07f6e179ce6db720d6daeb746d5f4746d5b3586d5746f6d451596d32aa86d22974,
  0x7239c9a71eb9dc71c9a1071bac1771baa7a71ba9a771a1b83719a176719a11e71734ac71443df7127a0570eb2f870c99a370ba0517090b4870909a8705f124705f1056fef1d46fc622d6fc1c8e6f84b2f6f712e5,
  0x758197e7581944754ac6a74f99a274bf22c74b28c573f215d73f212573e141f73cfa4873ad9cf7387a3d73584b7734e48b734897b733e4b3733802c730648272aaa8c72a7adf729b05c728dbb27270b51723ba9e,
  0x785f82d78569f37850a51782c960780e8e277e635f77bea9277aa172779b2ab77932ee777ea4277749c1772720f7714961770f40f76eb13e76e7c3876dc42d7680b6d765bc607653214762f396760948575d7b31,
  0x7b658fa7b638ce7b433547b2cb717b271387af54c17af3bb57ad840b7ad833e7ad79097ad78d17abfc887a200b779f102e79e8ba7795992079440a379440957934982793491278dab5978d13d0789c036787ac0a,
  0x7e1f0347e1dbc37ddbc767dd01e97db83a07d9d13c7d8c12f7d8c0f87d211ef7d1b31d7cfb3ef7cf0a067ceebd47cccbdd7c2032a7bf7ab97bdb3987bc787b7bc41c07b9ec4c7b9e1937b9e15e7b83a217b68267,
  0x7fe8afc7fe881c7fd1acf7fb933b7fb91b57fb1c917fae14d7f61bc07f5e23b7f4c0007f4a9c87f223857f05bb47eb02a57e5b2a17e44c207e2b23e7e28bac7e244087e2427f7e241af
]

private def fiberData12 : List ℕ := [
  0x23b8f001ab135018dc8b014fcb2014f8200146a45013c4560122afc00f21f100ce436007b0c5005917d0059148004c404004c34c004c28000483f60047992004793300412a2001e082001e07a000f83f00072ac,
  0x681b31064899b064892b0631c5e05b43f005670ea052730b04ffacc04f19d604e53fa04db83c04acc2004a3bcb047390d0461c9f04612d6045d38c0375251036c49503503320314bc402baae9024b8c1023b963,
  0x894880087938608742c50819b9f080c8ee07cf21707c025f07bc3ed07b9b8e07ad95207a2b2207970c207970a407912e1077dc9a0755b64071842506c623a06b24bc06ae1c306ab48c068c858068c84a068b9d8,
  0xb512c90b3fa960b2a1930b2a15e0b2007b0b1a8660aebc4a0ae4a490a9712f0a970f80a94b2a0a7b0930a1f80609ee2d509d525c09c38a509bc03709532c4092d206090042d08fc40908ce08a08b0cb008b0b78,
  0xfa8b9d0f729a20f694010f6934f0f192ae0ee710c0ed34820e910640e863910df8ca60ddc3150d6d3ca0d6b0eb0d47a240d4313c0cf82d00cd23f20cb432c0c982be0c6d3f70c1cc4f0bf7cbb0bf63010b60bec,
  0x11ec27d11ec1b111e39e811a047c119fae0117ec7a11513c0113142e11290d21120b61111f8a910f7bc910c115610a51fe1096afb107eb98103198a10319670ffd1f50ff62cf0ff1c2b0ff0ba40fc328a0fbc30d,
  0x147d8c813d53fb13bf80513b69b213923f9136701413301d012e4a3012e22a112d447f12bbb271284302127e90e12793ab12769fc126915712690fe12631f6123a9071229262121140712111ae11efc6011ec406,
  0x1640120162a2ea15fa3ff15e84c115df93915c93eb15acbb4157ca1e1567915154a2bc153d8961532cc01529b301515c31150b09b14e825514e0c0d14e0b3a14e0a8414e0a7014e09ba14e09a014be3e31495bc6,
  0x19712df195c151195034719501a9194804d18f50be189c0c4188f83017eabc717c90c617c908917c6bbe1760c9817561fb173f88d173f86a173015f173015a173007e17300631722c2116d9bd01695b5b166cc30,
  0x1c1d0d71c1c29b1c0b1581c0b0fd1bffcba1bdd0e71bcda371b401d41b102b21ad0c6a1aafcb91aab3591aa11291a7623b1a55a931a4f9ed1a2a3181a05c1f19ff34619f78ef19e61b819b046f19af22d197ac81,
  0x1f30a0e1f280251ef69c91ed720f1ebd9311ebd8f61ebbcab1ea58a11ea0bd21e8339c1e3a45f1da102b1d8c48d1d1c43b1cfc4a01cf54591cdbad91cd69a41cd13cd1cba4001c762e41c711891c710f71c582ed,
  0x20ee02320e596120c517620c511e20bf3d620b8b8320711882071169205913b20590d02040340202941e201107d201105f20079c11fe20fc1fc510f1fc50ed1fb8c4e1fb32ab1faf3e01f952a71f8fb721f5c3e2,
  0x23a904123a109a23a00402381b7c23743c12308c102308b442308a7322f982a22c1c2722c113422b028722a617722a6153227ebfc224840c224833d2248285222712e21e8bb221dc2b5215a323213a07c2136a42,
  0x268c86b268134b26629c02650bdd263dbef25c82ad25a038b256db9425693522518bda24d637f24b087424962c624399c8243132d24272a4240228623f7a3123f099523f095c23cb24a23b937123ac24c23abb79,
  0x28c291828a33b9289801128980092896b9e287b0b12866a5b28550ab285506c27de26327cbc4727c945227c84c227c01c72786ca82774be8276d02c273cc8e2732300272439326ec45826e7adc26dcb2026c837a,
  0x2bf74b62be1c142bcd1682bcd1302b3f2f02af19172ada11f2a90a162a7ebb82a56ca52a2c3662a20bdf2a18ae22a0d01c29caaf229bfa0b297d4452962c57295814a28e336b28dba8e28d93a728cd3ae28c6088,
  0x2de68002de08132d6a8ff2d59c3a2d3831e2d0fc7e2d064b12cf1a102cec1132cec0ec2cc8b192cc2b162cba2822c8b2292c6aaff2c68c0b2c68b3e2c650ce2c5ebe72c41bc22c242602c172ca2c04a502c02b54,
  0x2ffa9ce2feab992fc31822fc31122f8aa7b2f88a2b2f760012f5e9cd2f3e4932f263e52effa1d2ee21cb2ee09412ede2fa2ea50b32ea505d2e85b922e652c32e441782e440e52e390cd2e24aa82e1940a2e021c6,
  0x322416a322416532240b4322406132152b031f329e31c52fe31beb6831b32e331840a23184075316126c311519e311505731150463114b1430f604930bd14b30bd11030aba76308bc443061485304f03d302a317,
  0x3472850347284c3469c6c33ec23933ddc9d33c23d733b0a0533878ba3361060335bca2334d98c3345a433345374333e268332814933092b732e246132d7af132d11e632c6c5032aabcc32aa817324d1753234435,
  0x36d52da36c913e367e42a36672b3364534936451a53611be135e181a35dc36035cd307358fbb6358490b358490835848d63584829357ac42356594035652f7351622734f6c2234dca9c34c6b8234c113d34c10d5,
  0x394e008394a31038f086738dd14538b80da38b18553890405389034e389027e384f48f384f3a038448bb3844891383b0b737f998437e440837e427f37e41af37d83ad37bc80737739c4376f28f36ee37736dd9ac,
  0x3b2d1243b2d1053b2bb703b19c4d3aff9f83aff3083ab0b353a28b583a178213a0648439f32d339eb1ad39e646639d9aee39c48c739c488539c11003999c15397e2533970198396d26d396d26b396d053396d047,
  0x3da6b633d38ca33d1092d3cf29803ceb2193ce4a083cd19e03ca63a83ca13563c88c0f3c889873c888f43c4b4733c3b08f3c331093c330d13c23bce3c0146d3bf33953bde8163bcca0a3bc291c3b7b0b23b5db3f,
  0x410c8df40eba2040d2a1f40652bb405bb53400285b3fe72e63fd73243fc730a3f772593f673a53f59ba93f322ef3ed589d3ed3a133eb88d83eac21b3ea1c643e663bf3e4eb893e338313dd295d3dd29253dab204,
  0x42e605442e604b42dd41142dd27242dd1bb42c682242bbac742ba97242a03bb42973b5424f00e4219c7541ff1f241ebbdc41d894241d88e9418e36e4179c774158b5f41533514143a214132a52412d4b5410c94f,
  0x44fab9644dfb2544b22bf449db12449498e446da90445e1eb4429418442927944291aa441645343f997043d71f943ac9e343941b74385337436f44c435b2444358a404345bc3434131343341474334122433032b,
  0x4760a0d4744c34473b36a470f30c46f318f46f313746dc2cb469c41c468817e4688144467b2564658c7446518f2461da414606143460612145cb45b45c0bfe45b22f345743a2454fb0645499dc454231d450c024,
  0x4a291864a290e049dbc2449c094c49c091449bf2944997be449684ac4936321491d41a48e305a48e299d48e292848c590a4896baf4888111488409f4884094484a99c483a45c481d36547d883a47d649b47be881,
  0x4da50484da238f4d6e31c4d2db094d258a84d258874d249cf4d03cc34cf13874cdcc724cd68844cb22f94c870514c84c3c4b9c3fd4b722a94b5781d4b380864b380794b2a08b4a982d24a51c544a4dbf54a299df,
  0x4f4d29a4f292a34f2337b4f1d2124f0a13a4f0a0124efdc3e4eea80f4eea80a4ee13ea4edd3754edd13f4ebd2474e9902d4e983294e74c5d4e6f1de4e641c54e5b1ee4e2d22a4e2c4514e0822e4dce1644da504f,
  0x527b345525d8b5525aa0151e625d51beafd51be1e7518e2225181077516c196516c1025150073513fb805131446511202850fd07850849735084954503c99950101d55000c784fc5ca14f962c84f6f4bd4f66419,
  0x543ba075436bcf542ccb353c581b538035c53741fd536fc28535f119535f0e1534d0395335a69531e17a531e11d53092e552f60aa52e8c3d52df81552db3d452d885252d884352cd24652c6a355283c1652839a6,
  0x56459e4562814656280e855ec0c055d935055b9a4f55a687f5595a28554c8bd554c872554b00455443e6553712a5522ca45522c125522b425522a75551f0d9550f819550d0de54c416f54c40d454b7870548e2d1,
  0x59e00b959e007159e001859731e2594b2bd5936c1b591e25e58c434a58838cc58709a358659f458480a358480955844bd85835448582a2d757e730457939e957362ce57231be56ec19f56e69fa56c4bac56bec99,
  0x5be989c5bd614e5b9318b5b930f55b8a4695b46caa5b370ca5b370695b308ad5b169f05b0cb885ac61385abea9f5ab03d95ab038a5aaf11a5aaf0dd5a83bf45a7d3c85a078bc5a078af5a02cb759f78e359f3215,
  0x5ecabbc5eb11505eb10db5e90b6d5e599d25e57a4b5dcd4795d9c3625d9884e5d988445d9131a5d649555d648fb5d284235cd9c655cd82b45cd70f95cd24025cd21b05caeb815ca94945c953c55c939bf5c2425a,
  0x60378fa601c32e5ffcbb05ff9b9b5fe2c435fd94555fd74135fd73395fd73335fd72835fd72715fd71b95fb4a665f7196c5f718d35f7181e5f613a65f408325f2a27c5f242d45f1f23e5f16af45f14b345ef62b9,
  0x621a82662149d1620695961f72e861e2c3361cb1da61c489961c486261892ba616f15b616f127615731b613f803613d00d613d00b612c0f360db0e660d50c360d50a060ccadb60bfc7060a14296068ac2604c9db,
  0x648da64648b00c6456c2f6428bbd63edc9c63d839063cbaaf63a39dd6387033637b1c2636ca77635da8b6355bde634eaaa631441d6302a0262eabb762cd83662a01ea628c985628c8dc6273bf1626340e625f3f8,
  0x670f0f1670b03866fdc2c66f0ade669f28c668537e667f03b66754bf666600266333416633274661fb5a65fe2eb65ec0e265e4bd365a008c65a006e65968c965450596542c176542a7a65429a764c2cad64901d9,
  0x69c349069c0b5d69a8c49697721c69594416958a8969362b66918ae768ee29868cbc4068828ae6860432683a926683a9036838b8d67e4a0967b4223677e4af67439bd674034867401a8673524d673123f670f162,
  0x6c2806f6c1d4036c1d34d6c153d16bfe44b6bfe2006bb8c8a6b5da586b373846b3128d6b1cb436b1cb3c6b1ca6f6b1c9b46b0e3286afbbd56ab34266aad9716a81aec6a602996a323556a2a9b36a0321469d6288,
  0x6e2739a6e050a66dfba2f6ded2a56dd7c916dc1c806db6c376d96b766d8b3696d482a06cfdb036cfa14d6cef4b46ce81666ce81326cdf1d76cc71946cc71046cc2a956c9b4be6c962dd6c7aa256c2f02e6c2c9ef,
  0x7162c89714e1ca71059f770fab3870fa9b670c797970a52c07080a7870809ab7077b5e70673a16fe2af66fdc3676f992926f65a116f489f36f21b7d6f172386ec3b266eb73116eb60346ea5a346e6d47b6e6a97c,
  0x741286873fe45a73fd9e573e830f7360373735596e733446e7314b3b7314a6e73149bc73149b572e2ca972ab19772a2357728d26572691d3725f47d724583e7235a3c7231203722eab171fe92371fe90171a1af5,
  0x77288e47710c6876cb47176c9a0c76568567656842764a43f764519a764512c762f981762f916761c9cc760ec3975df02f75c3a9d757599175663b37566218753ebaa75332337497b8574793e9743849774128ac,
  0x794e3b1791b4867915a97790dbf378f04c478d916d78d90cf78cb36f78c8397789fa8178900bf7890090788421a782e24e7812a3d780886577ffc6777dec6377cb91b7787c627777267775caf8773e3057728974,
  0x7c314837bef3ba7be246b7b8f96b7b8f8927b849ff7b6397b7b3108e7aea4ae7a804767a6b4887a48b1f7a3398d7a31a547a2601079b3ca779af1e179a3261799a8cb799a86d7995ba3798f2c1798a2d8798a257,
  0x7de08977dd3b0e7dc19607d974967d9289e7d928767d800277d702487d513db7d151067d0e2b87d05a267d030b87d030b07cadb367cad9a17cad8457ca61ec7ca59837c91a917c7fc877c5e81f7c5aa327c4f4b8,
  0x7fc70b67fc40a77fc40837fb3a6a7f7b1907f7b1367f638357f5c97f7f3422c7f0b4927eff2cd7ee32a67ec8c9e7e934387e6436c7e07a367e00b2f7dff0987dff05e7dfb05c7de63ee
]

private def fiberData13 : List ℕ := [
  0x1aaa7b01862ed016f9cf014f311014b40e012603b0125391010f8b7010e803010db9d00e99e200a62e900959840067b8c006035b005d4090058396003eb0b00399e3003037f002923100140cb001406d0009ac9,
  0x38610e036711903670e1036695b03669270365bbb035f093033502203298c1031147a03003820267965025611a02560dd02383230238287021fa5c021aa0402001f801f596601f593201f312601f310301e523f,
  0x5c9b3f05b98bb05b989105adaf6058cad40583282056bcc00544240051a20005063ac04ee14504e333204d5c3a0474369046fb8e0443293043a3e00409b2f03ec9d003ea46303dc3f403c5ada03bd2620390b0e,
  0x8d138a08c3bea08950e70881c34081743107ed44307e629d07dbaee07d9ae507c02c4079835e077b0c7077b085075f420073f1c4068a055067204d06541980653439062e9720617a25060d87005cb8a705cb883,
  0xb798200b6e33b0b6e1b50b0d9110ae0b830aad2a40a4fb1e09e922609e2b6409ccb2c098cb1009668b5095c46109522fd09393d1093639b091a849090dacd08e9ad808e801808e7a9608e096f08e08d408dbc80,
  0xe9e3890e772120e712bd0e54c020e549b00e3f1830e0d00f0e0d00a0db50740db4c590d8e9180d6e08c0d6e06e0d6321c0d4a4670d48b650d4642b0d1da510ce8cb00c849fa0c350eb0c2f22e0bf99df0bc0b8d,
  0x10a046b1071a54106cc5d0ffaa8b0fe64bf0fbf8bf0fbf8900fad2230fac90d0f7a9730f7a9540f40af20f2246d0f211e90f1f0b90f1f0710f1c2770f0fbd20f069070ebb8ae0eb3b080eae2180ea118d0ea112e,
  0x1378450133589f1335894133391b131c14f131c0df12f9c8212f4bf012b796312b78f0129f805128e290126d32511d7006119e02c119701a1183242117f81911753f51154be911090bd110907210e917010cc97c,
  0x15a205e159fb501591c451578c0b1578b411578b3e1578a7415789a0157429f154a06f15012b014fa03614f544c14b82a91491961149146f145f8ff1409bf61407c5a13e906613c705413c704b13c3bfa13953d7,
  0x17f293c17829e1176891c175d462174b117174acb7174990a170a25217043f116f8aa7169eb0f168e9bf1681882168187a16420991642062163b8121634394161dcb4161d0d915ef26815c69f315c0b6815a2098,
  0x1b2d0401b2c8d71b100811b003cb1ae9c951a298d21a28c9d1a1f32e1a0849919ffbc419f1a4919d71e719b626b19b3bcc198515619729d819658fc193847819313ee190344618e63a6186f1d6181fc6e17f6a0e,
  0x1cf19241cf19051cdd23a1cc13e61cac82e1ca32211c8da281c8a44b1c8535a1c7b3fd1c5216c1c520ee1c5207b1c51b121c3c3561c3229a1c112de1c043e51b8eb3c1b8e9b41b7ead61b67af51b5e4331b330da,
  0x2035016200417720041531ffd9861ffd8e01ff12381fc69491f89b741f5c8a51f509b71f35c441f02a4f1ef9cb31ecd8581ecd84a1eb53ae1ea4afb1e9c3861e102e21dd00aa1db42161d6a0c01d23b041d233d4,
  0x22ac41c2235920222ab522218a6a21f524821e216221e20f121dfc7f21c414b21c411021b241e21b018921b00f721aa867219dbce2188193218815e21840e62169a47208507f204d348204d1a8203a0172038a2a,
  0x251e99c250f13e24ecad324d746524a639c248e97b245ac9024580972423ba023f68b323f685d23ed30523c1366239e37c2370b392370a83236089d2345ae3231f81c230402122ea49e22e39f922d839022c74ac,
  0x272ca44272bca3272babe26dc2f926c20c326c20a026bc03c26a7236269a4b22697460267d9be2639b7725d847c25d242125b5af125aa80e25a70fa25a70f225a70b425a706125703cd252b4a4252918525290dc,
  0x2a564bd2a4ec302a419582a418fd2a37b1529853fe29833bc29762bc29471c329449b22944336293c4aa290803028f2afa28e437928a319f288b90b288b8d628749d5282529427ceaf327b3b28277bc0f27363b7,
  0x2d343f92d340bc2d340af2d2716e2d219ad2d1c3a92cd23192caeca62c439d32c2787d2c2785f2c174a52bb1aae2ba91802b9fc932b8539f2b6a8b82b6a8b02b533a12afb4522af60862af60792ade1ee2ab009b,
  0x30311f22fe70d32fd2a8a2fbe1002f7224b2f4fa332f3131a2ed8a462ebea112ebb83e2e7bc722e591522e4fc322e32ca92e00bc72db8c732db48262d9916a2d8d9fc2d80a1e2d7a09e2d7a0762d739572d738fe,
  0x322fb2a321cbbf320734732071a93201c9731f6aa83195360314e93431462ca30fe21430f5b5d30d7c0830d7a7f30d79af30be43d30ab199309d9c7309782d30919ed308b49b308228830510cd3051059303c3fb,
  0x3419b1433f51a333e7a9b33e51e633dc9da33c610f33c60ed336d24e334e95d334e9253332cc232f9c0332f9b4d32daa2b32c042232b2b9832a194632a18e832991eb32930b2327748f325d3b13244a92323b41a,
  0x37734263719b623717834370610c36f501b36bb1cb366d3f7366719a366712c36453543628a7c35ec19235bf1c0359101e35783c8356126d3540b463536b01350c90634df8a634ac8b6346baf0344ba86343c42f,
  0x3b0e49f3aedc483aac2973a8f8883a8494c3a849143a789e83a623aa3a1a1f13a0cadf3992ca8395f89c38fa1dc38e685038e684c38c82a538b919e38a837b38a3c2d386a92938313d937f1ae037a0c58379ab27,
  0x3ce2b023cbcc373cb6c893ca8a5d3c9e8073c6caff3c4fb673c381313c380f63c1a1b83c079d43bfa9883bfa9693bf9b763b8a8253b80a8e3b7d3dc3b7b4183b7b2793b7b1aa3b772f83b254043b2534c3b25280,
  0x3fedae63fe43b53fdbbb43fc22d93fb78643fb346c3f989943f989043f91a703f919ba3f6ac703f58a133f583c23f3981d3f292f43eb64663ea1b533e9321a3e2d0603e0f40a3e0914e3de51f03d7bb8f3d5c4a2,
  0x42a821d428e1fd4288bed427cad5427abb0427932b42562c7423a1ef420f2ec4201b87420097941e68ef418c2174139896413581f40cd20f40afa6c40868a9407a97a407a91d403242a4027cb94017aad3fefcc1,
  0x44b636e4494363447eb84446f940446e47444640ea444c873440ea0544012b143dabe243babb643aea6543a541343a527143a51b9439cb43439ca6f437208a4370393435e38b434e23e43242a342fd82b42bc486,
  0x470f0f3470f07e470f06346e833846e81b646e3c5746dd25846cbaf746a1bc5469745b4661aab46442cc4640c7b4635281462f43b45da4be45c338045a63ef457782a4575b61452c88444cd13344cc81544c5a39,
  0x48ffbda48fb9c848b931348b026948a31a2488e37348883de486e2034836322482d187482d108482d0f4482d05a47c197147a9a984798b404794a91477748747699dd474626147432af472d135471a160470f0f9,
  0x4bc93704bbb93b4bbb8d04bb6be84b5c92f4b5c8f84b50bd64b382064ad23554a75a4a4a68b314a54a2c4a5385b4a25c514a251434a2512149f3cba49be26749b114149a9c27499f307499c2564973a6649534af,
  0x4e470134e0b2b34dae4964dae00d4dae00b4d6a3184d5d08e4d5b1824d5b1124d5415f4d3f9e44d2da244d2d3ad4d0bb1d4cfb0524cfb0434cf799d4cf00654cee2a64ca9c404c960b14c388334c0b2304bd8002,
  0x510b36d50e21ce50c80355071b59505c97f500c28c4fe4c3f4fe02574fa0b584f9ca4d4f8f8ba4f8bca74f7fa274f7429c4f431c24f109f54f099b34edb3db4ea03454e91c714e7e9c64e7b8ca4e7b8694e539d1,
  0x535737e5351454534e43e52efbbe52db1e552d799652d79025276c105276b445276a7352769a4521fbdd51b60d851ac15051ac0db51a740c51a733d51a7285519aa605177176517711e515aca1514d3ff5137cbb,
  0x5518c8d54e1c4d54af43854aaa4554a6264548fb21546110954610d1544931654452e4544131f53d50be53c1a0253c0ac253b9a01539103a538b18c538b12d5381a295380bcf537917853790e5536e991535893a,
  0x56a4bf8568ec05568eb4e568ea7e564a83956358c8563044e5613c075613b335613a7856139ae56139ab5607bba55f5ac555ed14255ed0e955791d2557249a5567c115567a7255679bb55320a85532087551d8c9,
  0x5909b0658e114a58c23eb58bca0d588cc5e586f22f58691fb585abd35858c8e581dc7e57f492a57e62b657d3c695785250577c1f45732a765727a08572344f571b35f571a3c957180ac5718068570db9a56cb388,
  0x5acd2dc5ac81cd5ac30385a93c295a8ba095a864365a474285a44add5a442535a1fb1c59f43c359e400c59dd24359da9755990b6c597317e59731445967b6b59322ef592d417592d27a592d1a7592a424591c032,
  0x5d484145d3c41b5d1f2d25d18cb65d1030a5d101cc5d053305caab7d5ca7b725c8e1475c8e1225c6c29e5c4e2ce5c3999b5c3992b5c344c35c232e85c1fb9e5bfb48b5bf41c55bab0045b94bd05b774815b3c91f,
  0x5fd73ca5fc341f5fb736f5fb03a25fa8a155fa62ea5f9a1ec5f951e05f7bb995f5e0ad5e783095e5eb575e174b55e11ad75e0418e5dfe03f5dee2db5dd64835dc78575dc78465db1afc5da98a15d6f3b95d503a4,
  0x62fa13862f482762de44262d2a5e62738de627201062329c9622707c620625f6178828616d878612bad16115a1960feb2d60f739260f422060cb488608dc91605dbe4604bc77603dbdf602b15160072e15fecb5c,
  0x666e97d666e94866543d865e598a65e596765c2a3d6571bc16569b4b6546b036511ba864e629964e3823649a47d6491a8d64541c164390e3642fa89642f3c66407a3c64008ce63d4bd563c5bab632aacf631dcc4,
  0x68da38168aea3268a2bb3688fab56880b756848a346847c68683213f6822a4167b3031679f981679f9166788195678815c670e1a1670204f6702048670200166eab2666debf266c5b0066bec8c66bdc1d667b86b,
  0x6c363e36c2db976bf7c2e6be430c6b7b9fe6b7aa6e6b7a9bc6b403a36b2ec3c6ac79906ac79366abb49c6ab0a3b6aafbf36aa0ab46a072aa6a02c4769db13969c900069bf82469b1afe694e2cb692537868f2295,
  0x6eaaabb6e910c46e88cbc6e849286e628c26e628a46e06ae76dcf2c16d703956d598a36d598956d3e1db6d3520c6d2ebaf6d27c986d0734a6ce509a6cb24a06cb037a6ca403d6c859596c692c66c688806c41a2d,
  0x706c2c0706ac857053abf704b419703aac8702e8c5702544a6fd19bd6fd10776fc888f6f97c016f97b4f6f8dc8a6f528376f4da556f3e4796f200536f200476f200416f200086ee905c6ee8be16eaab0d6eaaaeb,
  0x7236a6371fa84e71fa84571fa84471fa81171fa80971efaa071ddab871d4bb271c2cb871b60a271b607571ac9ca716ab717150ab2711545c70fac6470f13c070de20a70c82b770c489270c33ec70bb351707a455,
  0x748a32074739de746a02f7447b24741c955741c8fb73bda5a739cba7738b4567350412735034273502757326c75731f210731a16d731a0cf73051237305101730448472dab17729f9ff7296a597255ad0725136a,
  0x78008e4779da227795164778d88d778d86a773d8cc773a42376db44176a3ab97658014764e20b75e608b75d92c3759a42c758d0c6758d0897587cae75253e7751002974e824c74de49474d1a1f74c63a57492c35,
  0x7a4c9a57a1849279edc5f79d49d979b040079aa85679aa842794a46a7939051792c4257919a357907bfc790232978e50e278e395a78e311378e30ec78bb28f78b2aba789c16b78964ad78551f678124767800974,
  0x7ce23b87cdc2077cd740d7cd733a7cd72847c41aa17c37b347c0b0ab7c0b06c7beeaa27bb44537bb113d7bb10d57b733357b2eaac7add9ac7adc98f7adc9377adc14d7ad8b1b7ad89ea7ab298b7ab28f57a4cb49,
  0x7fed9d77f584b17f2cc167f2c9a67f23a377ec69687ec69307ebfbbd7ea64067ea63377ea627d7ea61b17e9ba1b7e51cab7df71157db8c157d863857d3c1f77d30a5b7d29c497d28197
]

private def fiberData14 : List ℕ := [
  0x232a6f01d02a701a982201729e301542e501461400138222013406f012e4950127c4701212d2011eab9010028600f1b8500e59700057490004d989004d8f7004c449003c405003c34e003c27e00369f300083fc,
  0x55428e04e2b5d04e045a04dd0c604dd08904d3b8d04a89e7047d03d046cad90416106041284e04128440400ab203d3c2b03bf99b03bf92b03384b00326aad030502002e8c4d02d639602a0b1c023f3570232b43,
  0x6f2bf8069e26c06948ad068b9d1066cb4b0667c330665b3306643d0064e10f064e0ed06472ba05fb36f05f5c3905ee3ca05ed3f205dcc3005d90bf05d909005d5a9305c11d8058e202056b389056a8600565be6,
  0x9330aa08e149e08de22708c7bce08b63af0876b10086e24d084c819082e2b007e61f407d385607d384207c744807b496a078236207749e1075b184074acbc07499ca0743bc00740ab8073500c071db1806f6308,
  0xbc10390bac3000b9fc7c0b951340b7d98e0b643460b608fa0b3bc6b0b10a6b0af8a010adaa9c0acb2d00ac30490a599bd09e829f09bb18509bb0dc0971050097104c09504b3094925409430c0093cb47093c9a9,
  0xe1c4920e022340df8adb0df13f50dd3bf60d69ba70d611090d610d10d42c870d342a10d0cbe70ceca9a0ce51780ce50e50ce14140cc59f50c962e30c8f4b60c77c570c612fa0c3fabe0c15b170be4bd90be2a2b,
  0xf860510f691740f690e40f3bbfb0f3ba650f2dc660f250270f2282c0f0d40b0f0d33e0eff1be0ef2b250ee72180ee610e0ecc0640ec705c0ebd2030ea5a090e971b30e970b80e970b00e908c10e873500e4a0b1,
  0x11e73e411e143511e124611c92901199b06118607b117d919117d8e1116c383116b0cb116b06d115b87f1124968112493010f82ac103b92e10392941013a47100ec760ffc28b0ff83e30fb3a530fadcc20fa7b8f,
  0x1482031144a40a142f1f914253a21413b1913e23a413e1c3813d201b13b28d913a31e5137fa33137847e13778b5136e339136e2831359023134e2281323bbb12f2af51284b8c124dba5124522611f52c811f2a5d,
  0x171744416ea1151676018165096d16508cf1630995163095c16279c7160d988160d969160c86515d59fe15bd8b315bd85d159eb7b159c9c91553480154715515470fb151484f151484814d23a014bb88b1482c22,
  0x1948252190fbae190523018ec07e18ec06318c581c18b9a9818aa24e18a0a14189a1e2188e96518853ad18610cd182126a17f1ab117eaa1117c427017c41ba1791a1a17754281772874176cb0a174ea381739bc8,
  0x1bceb161bc82ea1b5daec1b4abda1b2480d1b2480b1af9c5f1af30001ae99451ad048e1ab109f1ab10941a9d1491a70bbe1a0bb371a0844119ce48219c124f19adac0199abc71982418198227919821aa195fb9c,
  0x1d6bac71d5e9941d5e9041d5e3201d580111d580091d53c581d4aa581d2c80e1d2aa391d1f0da1d0219e1caf3681c9ba821c929cb1c8fc9f1c8aaa61c771871c770f41c553111c43c421bfc49d1be29421be28e9,
  0x207c2f02040b22203935a20302ee2020359201ab1420190fc1fde9c81fdd15a1fd4bb01fc922d1fbf3261fb70341f6a47a1f0689c1e7e3631e46ac91e120321d91b3c1d919b41d74a081d722421d704011d7034f,
  0x2396b4d236daab22f5bdd22b546d22ab89b22a3a4b22989662298932228fc96226c18f226c1372240b53220fb6121cd43b21c18c221c18a42170993217095e216b2912147c1520dd3b520a891320a88ec208185b,
  0x2672456264d8ba26420352633b76260111725d622e25c393525b6b9d2597abb2567ae8255e2da255cbb9252d1082526249250ac3724f90c724f908524e608624e607924d817924bd2b5247442623b9c2e2396c03,
  0x290d0c429043732901929288b25628572d8284a2bf283cc08283ca7f283c9af2838ca8280c0ac280c06827ea4092794164277d8eb277909a2771b6c2737ba127178ca271786926ee46926dbb8e268539f267dc3c,
  0x2c5f9ac2bdf33b2bdf1b52bab8672b8cc1b2af08b62aeda2a2ace8572ace8462a9f9602a9c0042a783992a35a292a359d92a358d72a1298b2a128f52a049282a011a129f4c5e29f0ba829c1c64294902a2945120,
  0x2ea9b822e9c25b2e5923a2e543752e19c732e1198c2dffbb12dfd3fd2dccbc52dc2c772db993e2da1aaa2d85a5e2d729e62d6910a2d2f32c2d2440e2d0220f2d008b22cef9772cef9532cecacd2cc5a612cac295,
  0x314e093313eaf231192ce311721030dbad330b332e30ab47430812d73080197304198630418e0302e3d43029c9a2fba82d2faa16b2f99a3e2f95b802f7231a2f4199a2f4192c2f0f1f72f0b04d2ed2cbd2eb089d,
  0x33e52a233d537e33b12a033a4c60339d47b3345006330607c32feb6032d536532c9af932be41c32bd30f327e01032480ce323fb773215143321512131d984031c143431bcb8a31bba1f31adadc318d17c315b2e9,
  0x36c7b983697a6636829e436732c53656b293637c24360026435eb48935e293c35d79c035c407835b9a9735b11d4359f467359388d359386a353d26235180bc35180af3500082350007a34f033234bc3b7348f8ff,
  0x39d62ca39bca92399845c39862673949033392382e391a1eb38e149338d8b9538d0b3538cca3238b028f384c462384141e37f24a337b3836376ecb4375c900375648f3745b5f37432f737259f036d642336ca1ce,
  0x3bc2b123bb50c93ba5cb23b8ab703b7dbd53b552453b4c17a3b4c11d3b354313b152af3b02b3f3af7bea3ae31dd3ad62043ac647f3aafb7a3aac3d23a92a5f3a6bcbf3a652f13a642ed3a6040f3a48c5b39edcaf,
  0x3e8923b3e738253e472253e4495d3e449253e33bba3e24ad53dd542f3da33bd3d9ebbf3d7f4203d5d8bb3d5d8913d5c15b3d5c1273d40b0d3d313c13d1449b3cf61713c570373c151a23bff4c13bf324c3bf01da,
  0x418b898418b85e418588e415c029411cba6410f23d40efc6540eebcf40902c2407a8cc40522b34032b0e3fffbab3ff4a893fb62c33fb48843f753c23f649f83f63c3e3f378a83f378873eea01a3ed98f93e910f3,
  0x44be18d4489aa34462c51445d30543c606b43868534386847435442d43111964311102430e8a2430e87542b0336429e45d4280200426cbdc426b44642241e041d303e41cdc0641cda7d41cd9b141cd18341bbb94,
  0x472642146ffcba46f909946f9062469821b4674880465b3b64631a1c45edc0d45edb3a45eda8445b19d7458bcb54568ac1454c34a454a21545380d2452fbfa4523ac6451281f45034aa44fc83b44f49bf44cebdb,
  0x49fc00249e39a349d94364965b55495d0174934cbb4930b27490c88c490c86e4908a1d4904c7548d025048cba5a4872c98485dabc485413947b2be047accb9478f3ec4772c97475b3c6475015047500db472bbc9,
  0x4c0fa7a4c0f9a74bf714a4bf6a174be736d4bce96e4bcd13a4b9c4844b8614f4b860df4b62b1f4b60ca74b5e0594b4b3ac4b02ae44ad23094a891584a890fd4a60b914a5317b4a333844a2c2a84a019a049fd91b,
  0x4ee23974ecb9724ec2c3a4e8fab74e808b44e808614e552374e511764e5111e4d7913d4d790d54d4a28a4d4546f4d0230c4cfba134cb996c4c96bf44c63bf74c56c0c4c56b3d4c56a854c43b484c439a84c0fc17,
  0x50a39ea50a1b235072330505a01450598975058ade5057c9c5033c6850151ad500f207500793b50078d04fedc3d4fc6b584fb93fe4f7f0ab4f7f06c4f632e14f308774f22c6a4f092f44f07a3f4f06ca64ee832d,
  0x5348240534510b53450d6532e12a531d9fa52d181252bd45952893e8524f1d3524e328523fac452309db5221b0351ff44f51e89cd51ac005515f31e5140a77511801d5117366510d96150d7bc450b819850b5443,
  0x56f1cb156f044c56e049956d8afc56cb2ef56b01fd5699af8568f29b5686bf9561209255f6bef555fa68554f0c3554f0a0553a02f552a1d65528be254ce48154c31df548c1ed545eb01540fca9538a157538a0fe,
  0x591307058fd97e58fd94458f102858bb03a58a53f3588397f587139e586f138583942a57be28c57b741a57b49e957598155738b5157348b95734871573430b573426d571bc04571bb4c571ba805711a415707999,
  0x5beda765be61735be61545be4ab65bd320c5bc9a575bc09c35b7000f5b7000a5b5c12d5b184ae5ae6c915ae69d05ad3a245a8dc275a8dba35a8b18a5a8b1675a5c12f5a5c0f859f00ea594fbb4593cb2a59212cf,
  0x5eb2a355e6b8455e371415e2ec855de70735dc8a235da41ee5d722df5d4922c5d2cbb25d2cb6e5d1a17d5d1a1485d194325d11c4e5d10c295c988be5c9585a5c858d85c5c0215c550015c39ca25c19ca05c1532b,
  0x606301660552d66054ae660541c5604b23c60094866009180600195f6000b865ffc3a95fbbb405f959c45f829fc5f789315f788f65f730a95f56cc35f5629d5f4b3df5ef2beb5ee9c025ee99b05ee71185eb69b2,
  0x6244933623a2886226a1e61ef91a61ef8dd61eb1d561db96361db8f061930036182c4061824786168a43615f4a5615c4836131b5b611f20e61148a660e125c60e035260c324a609e0d3608035660642a96064151,
  0x640989663fd90c63ee39363ed98263ed91263c990d63bd22f636e0e2635c255635b8246344992633f4c4631da5162d01b762cc86662b1c8d62af2fe62ab212629836762961cf6292a48625cbff6256b7c6253b79,
  0x667f4b7666aa16662b452661088865abb5465a4026655c124655c10565370b7652d1c2650a39b6509b8864deaa564d1a0564b447d64994be6494c53646daeb64663d164522cb64443cc643d94d6421334640f455,
  0x68833cb687b3d8685032f683c36a6814855681027868101ab67e146167d643f67cc14e67b108f67ad27b678aaf3673644a66d4b7866cac1666ca9a666c217566b93d766b792666b7903669cad4669911c66933ed,
  0x6ae22dd6ae04716ad72e76aca82b6aab2636a828416a69b216a5fb9069fd1dc69da0ae69c746e69b34a169b00a56972a7c6945c54690c47969083aa68fbc1368fba7168fb9b968c3a9968a7b696892c0768929ae,
  0x6d1e2cc6d13b156cfe8c86ce3aa46cdfa966cca4886ca7b726c85c506c77c6c6c391f66c0f2206bf68e36bdf4b86bcc01e6bc71906bc71366bb81e86b838ef6b7bafd6b34c4b6b2eafb6b2d2f66b190ee6ae742c,
  0x6fd8a0d6fc716f6fc70d46f8c3926f72b316f212d16efb48a6ef81596ebe1116eb7ca46e81ae06e7b4106e7b3446e7b2736e5bb7f6e554ac6e363e96e1e4126e1e3426e1e2756deb3f16d8c9d26d8a41d6d2c463,
  0x723609e723607671ecc0071deb1371d037171b7a06716e1ec7163a6071513de714b31d711637d70d848c70c72ff70b0b3870b09b6709ab41709aa747095be57092807708834970881a57053a21704d94c704d914,
  0x7559a87754bbc37514838750f0f274e4c70749b952749b19d749620b748c4727481a59747f87d747f85f7459cab745424473e58e6738f191737641973739237373901733b1c17330b747326b0272f8219728b304,
  0x77ca96277ca8f177c70de77bcbe177973b877731477773122776e3ee776dc11776da72776d9bb7732cad76ad3f0765b8a1764035e763cb1b762fb4576160a776160837608b8775b985275b9843758403f755da81,
  0x7a0c0817a0b8e779fda6e79fd9bc79d31ef79c249479b51f2798814b798811079693d3794e9c679041de78fa36478df83c78dc85478dc84b78d383078954c0785830778299f178249fb7822c45781e181781e116,
  0x7d5808a7d538a37d538957d279b87cd90bd7cd90727cc51077c890c57c7d0587c7d04a7c632b47c3eabd7c2919f7bed1567bd1c8b7bbac257b98a367b7cae27b61aae7b5135c7b451a47b1341f7aae39a7a9991f,
  0x7ff29467ff28e87fe9a9e7fdaa697fc99ff7fbe20a7f47b6b7f462317f343817f150087f00bbc7e9b3cd7e6d8137e45bb37e3599c7e251cc7df713f7df43247de03d67dd638b7dc928d
]

private def fiberData15 : List ℕ := [
  0x2223ae021cc8e020783f01fa07801eeb4101eea7401d40cc01ca2fe01b9c8f017d178017d0e501613f901572cc014a820012139c0118209010222a00f910600e4aed00e23f600bc49500b0460008b0450041ac8,
  0x4d187d04d185f0497cc3049039f045f2e3044ab9e042430a03e83c403ab99303ab95e039f2d203930f903828130381a01034447d03313ee03294b3031092a02f495902b991502a8828023b87402382590230c31,
  0x7dd39107c00c207c00a4075d28d070206706f204006cfad906cca18068601c067f37c0679a21062822e061e176061e11e060649e05f828e05bb46405b5400055e9a40553b7b0510b9a050dc5a050029904fc9f5,
  0x9be8b309be85d09b33aa09aabac0996c030996b4d0990c4b096fc42096f278096f1ab0945ae9093aabc093a093092fad708f828608e789d086a2e5081c8be0811afd0803ca207f826007f081707e29c207e0c99,
  0xc0b4b50bf7c930b43cae0b3b4170b3b27a0b3b1a70b3513b0b350d00b2b3610b2b18d0b05b840b03c720b011ed0afe9cd0aa717e0aa71440aa1c3a0a7db960a5c3150a49bf40a2f8380a2c42009e197309e1954,
  0xded4660daeb5c0d9eb980d9e1e40d941240d941050d87b4b0d7b8a70d7b8830d42aff0d10a700d109ba0d06b860d0240d0d0233a0d022840c99ca30c892ea0c619850c618dc0c5728f0c500580c5004a0c39b65,
  0x1167a77112f41e11239c610f14a710ca25310ae9e0108ba691010cb610063e90ff72170fbb15a0f0431d0f01aa90ec017f0e860a20e860750e782420e59b190e4d3370e4b13a0e412560e38bc50e2d4550dfb184,
  0x13a9a201397a8c13963d11380ac613724c0135844813374ad12cb91b1292c65127c33f1262031125c88b12488991248862123a43512378e21230258120c142120c0e911f52dd11a784e11a784411a5bcd118d00c,
  0x1676379167445b165c9fc164a30f160c21415e136015b8b71155bc63155a3771517ca0150216a14f2ab514e53eb14cb3e114a401f14992f014759a11472444146eb5d146824e1462be214328cb143286d13ef836,
  0x1975469196b276190cac418f607f18f49f218f29cf18e500518e3ae818d43b81883aa618588b51841bb11817a3a18109cb17832eb1778a41176cc41172ba43172b13c1704082170407a16f6a1216ad9e116a6c15,
  0x1c148b01c10b491c109a51be8c7a1bd9c321ba10301b49a401b41bbc1b358111b358091b26a511b072111b063d61ac58c41a90ad81a8517d1a851481a703c91a612b41a4599719f702f19edad619d7ca519a14bb,
  0x1e253641e192481dc9bd51dae07b1da11791d601291d5a43e1d313751d184871d0f14a1cf52021cf18161cc13d91c830fc1c7e3781c730bf1c730901c703301c66a0f1c23c0c1c23ba01c23b3d1c23a851c148b8,
  0x20903922082281205faf320499bf2032482200a980200694720069221ffac2f1fca9641fc40a31fc40951fba0ea1f78c2c1f75bf11f4baec1f051621f050f11f010ff1efe2971e9119f1e63b761e3a29c1e39b69,
  0x22c02ce22ac99522ac95c22713f5226abb222391f0223281d222297422228e422063ad21f741821f727921f71aa21bf0d221b739021b0c762195a55217b9d52173405217334e217327e213c23d210d26b210ac81,
  0x24b530124af1ff248b1f12466b2f24548152449933242980d242980b23fcb9523c81d1239eac5239a33b239a1b52377413237727123771b92361b8f2333cb9233296b232a47c23098fa22fb29522f83a122e62b9,
  0x26570bc26570af25f818625f80e025f115b25f112725ee48325d647b259fc8b2593a572593a2b2593a0525939e525939c5259394b259391025648eb2557a612550325253d29825252e024f61c724dd10b24dd0d6,
  0x290221028fa88028ce49628c6ca128bf31628be8d7289944e2875156283788e281b9d0280a80e280107027b7471278c2042786ac927799d7274b91a274b8dd273a3b3272b039271fa3e26b189226638842659b67,
  0x2b9b88d2b9b86a2b93c0e2b7c8d32b31a902b083cc2ab60aa2aaea302a6c0342a0c1702a0645729f724c29f143929e8b6b29d21b729c408a29ab3d829ab28a29ab0f3295c900295949c293e0cd2924be7290c17b,
  0x2de80df2dac9d62d888562d888422d869462d868e82cb08542cb084b2ca7b932ca01c12c9f8232c932ee2c7199c2c691dc2c6030c2c523ba2c4c9f32c4547f2c3acb42c39ab02c184ab2c069b32befb822bd8c7e,
  0x307e877307b2c03079245305dc0b305db3e305b120303fbea30072372fdcb722fa4c972f71b392f71a832f6820d2f59bb92f583882f4e3632f3f1822f3f1122f3819b2f3812b2f2702b2e7b42e2e29ae22de814f,
  0x3299a13328c168328c130327895732788fe32768b1325841a324545432348ba31d4abd31c590d31bdc463168c4c3164ac2315cbab3149430314111931410e1313e8c7313e88530e3a9130d33af30c438b3083006,
  0x353343d35154b034ef1a234e7a5d3490321347cca63463c2d3417c523407c47340380133f141933d2a1e33c1b113379408337927f33791af3374381334a022331a3ec330403e330226332d138332d024f32af866,
  0x37753b03766b803766097376104f3761048375fbe436d635836cc42a36922a73681427366eabf3667afc362a9ea36268ef36103fa360ebc135fb00035ed1c835e498f35e493735b8991357ec9f356fbe63533b6e,
  0x3935c14392fb323928aab391a34a3907b8d38f82da38ea92f38ea8f838ce17238cbcaf385f31e384da1a383e470383db87383a4913815aca3810a06380001837ebaa437d986f37ba22437b792e37acc8437763f0,
  0x3cf82683cf6b6f3ce71de3cba45d3ca5aba3c499d23c0a2a13c071773c071533bdaa2f3ba68c63ba68893b7b1653b734533b118c03b10aa03a7f3523a3a41b3a16a5b39db34639a6bdf3945a19394318739430f4,
  0x40388884012c923fdb4a83fd016e3fc59a33fc42673f84a5a3f558353f3932b3f19a473e94ba93e7ea263e3012d3e1eb8e3df73f83df109b3de00513ddf0083dda3973dab85c3d6d9fe3d532ef3d46ac73d24a32,
  0x43b4aad43a1b0e437e250437c108430519a430512c42e531342c7a5c429cc6a429681e4291af44258b0741d937f4199803418f8c1416aa1d412ba884113992410a3ca40d442440a74374086308407e139406539d,
  0x462a14d4607b53459f31745863bb45849d845383854534bda44f1a2c44d29f844aa37a44a705b4482a39446e141445b2c14454335445348d444698b44468f5442c926442c903441bcac4403886440387943de945,
  0x486fade483180247fd95847fd8fd47dbba447cd4aa47c0a5447babcf47a231c4784ba2476d194476d1044769ca9473a8c946ed01946e202646bf84946aebe3469116d46910cf468cb5f467e9ac466c4a44660a87,
  0x4b6a05a4b648504b6484c4ab789f4ab78944a9280f4a9280a4a8e3994a5724b4a34a0e4a348e74a192df49fa93849bec3849baab6497d21b496428b495d9fd491e4b2491423b491416c490635048feb104899bfe,
  0x4e851fb4e6e3284e610644e1801b4e05a1c4de62934dcf3234dcabd34dba3894d838414d7d9c44d6ea034d072b14ce48374cda2894cd73144c752654c2a2334bfb4884bf21284bddbff4bc1bef4baac9d4ba63f7,
  0x4fdba254fd4c5f4fba1234fba1014faec284fa9bbe4fa70294f920964f8b8104f86a824f4e1754f41bd04f2c4894f293484f291a84f23be04f15bbf4f12b684f0bbed4f010b94f010714efc45c4eed9d94ee6231,
  0x51db3c051c9a7b51c28ac51c286851bb0ab51bb06c51ae107518fc7851491435149121513611c50ffa4650ddad450ca3fb509b1d35046cbc5046b625031c3f5030c8a502ea96502b1f650001e24ffd3664ff4216,
  0x53d13f25396ad5539120b536515153634105363344536327353484585319aa252e446e52de35152c782c52a8a9e529282d52882f15274c745234960522023f520540f5204322520315d520312551f639b51ec9fa,
  0x57792285776b3c57769b45723acf56ebc6d56d0bc856ba14056b5827568a9f75635cbd5633ba35612c125612b425612a7556102e7557ea0a5571be85516ba75507c3c54e789a54a62b75482b1a545c3cb53fa8a5,
  0x5945235593e9ce593da075928480591c35b591a4b8590da9258e537d58aa17158a93c3589918e58884295862a36585c02e5859998583a2625827ba858059d457fdaa357f9a0857d025f57c8a9a57c30045792b00,
  0x5c898e65c7e3d45c749db5c5683b5bff9885bff9695bef2d05bec9e85b88ae65b80cc25b3faac5b27c335b120215b04ad35aca09e5aca0765a55c4f5a440125a288245a1caf55a1242559d3bb459b1b335964a94,
  0x5f264945ebb2ae5e5106b5e0b9635e0b8f05e092c35e082275e044595de41115dd030b5d8c96f5d8c8d45d5d0b75d33c795d1e8815d1e4615d1a19e5cf526e5cf51bc5ce590f5ce58ed5cc817a5cc811d5cb5a22,
  0x61591ae615201a614d852614d8436144ae1614090c6102c9860df1e360de8de609a334607f41f60484b1602f9bd6026adb602649b601905360190475ff103a5fdf2f25fb92295fac4365f609665f609325f531ca,
  0x632fa7d632f9b163268ce63262a862efa3862e146762d68b462d686162c92af62a4bbd629b87c6279468627642b626d955626d8fb621b113621b0ec61e031261bbb1861a4a6d61a1b0661900556164b206159407,
  0x64dd1dd64d988c64d986e64c899064c89366498423647299964682e4645929d644d1b8644a1ee641aafa640f898640f85e63bb87e63bb863639818963980f7637413163740f663620d963532446339acb632fc06,
  0x66ac05766ac04666901ec6686af66665bdb66644496610059660d26c6601b3165f13dd65e341165e327265e31bb65cac1665ca9a6657a0ae655a181655a1166513ba6650e832650b3b564fa11864df14c64df114,
  0x68b3c7768aa8da68978ad686500768361da6831451680cb7e67f1b0d67e413e67d68bb67d689167950606789b566744a9b6741b09672747566fc9e966ee40266ee1b066e01b266dd0a166d49f466bbaaa66b6c85,
  0x6b7b0256b69adc6b4515f6b23a2d6ad3a4a6aae32a6a90c736a808a96a7a20c6a779c36a361506a360db69fc10a69f93e569b2c1d698c3f369831496974b5569312bb692c0f269231eb692217c691b41c68ddb45,
  0x6e202006e1636c6e0fb1f6dd4b386dd49b66d818736d6e4046d6e34c6d6e2806ce63b66c8ccc16c82bce6c5726a6c2bafb6c221966c221026c0a4226beb1356bc52526bb7a666baa9df6ba613f6b90b6a6b854be,
  0x710c8e3710618a710616770f41ef70e5bc770d940170d934f70af8c370af8a070808d8705145e70201176ff0a7c6fafc866fa12a56f6184d6f5db246f4f9346efc25e6ebdbd76e909616e8d3b76e852be6e44354,
  0x74000c573ab357739e3fc738135e73403dc7315acd72e5c3b72dc8ee72d72f872b5b9472a4c567275b2e726f01472178b272080a6720334071d01a07194ba57178c40715a152714c8337130409711cc437114183,
  0x76e093d76e08d576bbc2676a244d76871f976644507651c347630c90762a1e7762588f75f602a75eabde75e71c975e211f75ceaf7758eb597583c4a757f8bd757f87274ddc0a74d91ad74a93c67461b297444a4d,
  0x7a942497a0c29f79d706579c80b679b342179a3462797c31b7970cb7794b1be7915b6d78b1a3c78b138c7884b267866a1577f1cbf77ee83d77e999d77c546b774734777471a9772d3c277269c0770c98c76e694e,
  0x7d018a87d018877cd7c6c7cd12b87caa49a7c67b277c5c0c87c03b747c003737becb047bd92237bc79cc7bb33707b92ab37b6809c7b52b8a7b4ab037b3e9097b3e8d17b2c9e67b2432d7b1c46f7b0990e7ac4445,
  0x7fec3437fec26f7fbf0ca7fbf0697fb33367fb1b027fa5bfd7f704c47f44a347f2cad17e834ba7e7cb2c7e3483c7e26c8c7e1321f7dfd2647dea2f97d8f3057d71ab27d5835a7d313d2
]

private def fiberData16 : List ℕ := [
  0x227b4702279a9021125601d749601d69a301d319201bfc6601ba37d017e450017c08401253fe0120b8d00b0803007f002007643a0066b4a005c415004d18a004d1670044b20003d48e003939b002510b00250d6,
  0x4dfc0304dfb4d04cb86704caaee04c60f3047f36d0476c33046c36f042e463040719c03ffb4b03af8d70389444038896203888f10388424037c3a50353993035395e034048a02dc46f02d6beb029f821024a297,
  0x67525006711ac0662ac1062cb55062a32c05fd2fa05eb27805eb1ab05e802505e3aa605d119905ca82e05bc2eb05b8bf6058e99f0586b860582a02056f16f056f0d4056c0200552841054d38f0535800052383b,
  0x86bcbc086a88a0840a9f0831c050831b4e0831a7e07f3c8507e3a6207c9c1f077d4ba076c8ca076c869073b860073509d0728c71071fc28071db3707191f1071493d07148d50701ae006f331606e61d9067533f,
  0xb0aaef0b03b000a9f8980a9f85e0a8d40d0a8d33a0a8d2840a873350a4b26d0a4989c09cb37a098e85a098c0cc096e3b50954abd0934bb9090928a08d345108cc32e08c73dc08b8c9008afb7c088813c087588e,
  0xd559de0d304820d2bb490d2b9a50d23c800d169130d168ec0ceaab40ccf3840caebe50cacc0a0c9310a0c6d96b0c601d60c314b50bf3c5a0baa01a0ba83510b8ac130b8aa710b8a9b90b6eaa50b5c3310b4bc21,
  0x10331ba0ff716e0fcec670fb89560f941570f940fe0f609800f1c22c0f181760f1811e0ef03810eaa30a0e823230e6d22e0e330b40e330610e1a08c0e1a06e0dd813a0dbd0150da43920d8d3750d610820d6107a,
  0x130e02213051dc12cf47812b6bdd12ad23f12a8a4b128b171128149e120f9db11ebb1011e33e011d3cb711c99c911c244011c18b2118f9e3118d8be1157a2d10db49210d931c10cc9e910b52e110478041033270,
  0x158694315869211517caf14d0abf14ca2c6146d30d14003cf13e804913ccaf213ca23513b1c68139ac2b139a2da138cbc8137e3011370bb813708381365994136590413600d91355a911335b9013331231333101,
  0x1897b98188d8921887a63187c8d21835bff183436b182f48b17901d2175499d1739bfa17379c8171989b170302d16fd32816fa32f16d492016bb3a216aeb121686b6216509a2162e30515cf8e215c88bc15c88af,
  0x1a4f2ce1a4b4601a3c3671a2400f1a2400a19f5c6519d09e119c698b19c68f519b5b3219ae25819a411a19a40dd19a2bb7193911b1934081192d25c191299a191292c19120f2190c28618f745918a1211189b2e8,
  0x1db791f1dab4311d61b2a1d5d9411d382cc1cfea5b1ceec251cde2421ccaba01c77b831c121f61bfe8641be6a461b6e0da1b3dc3e1b3881c1b023f01aea9191aea8e11adb0321ac03c61ab44c21aaa0801a62a94,
  0x206d15c20589c520121ea20108c620108891fef2491fbab711f883f41f832a21f488731f2ea291f252dd1f13acf1f131701ee41e01eb1c5b1e841961e841021e7d2b01e5e1ff1e35c571e1f2811dde44c1dc42cb,
  0x229197822918e522553a32250adf223b494223b318220a38a220824121fcc2621f4b2921e718721e70f421e625321d538921609c42155377213c8b620ec04e20ec04420d0bd8208f990208f9362082aa8206d195,
  0x24fe09724f02b924ebadb24caa1d24c4c5824518162423cc4241103023e1a0523ce8de23cda18237194a23641e2235c1d823498ac23498682326c46231e98d23079d422f680122d74ad22c54ac22a732122a6983,
  0x279d2772769c70274809e2748076272f408272f27f272f1af2712ae7270141d26e248c26c5c1226c5b4226c5a7526b437226803ae26721ca26623db26151bf25e418e25d320125b62de25ab8ae255f43d255785b,
  0x2a00b3e29e216a29ca10d29b587829b491729b1bd7297223c295fc1c29383582916ab8290797e290794428fb9ed28cca3b2892cb8288624528709d12869c64285ab782847a8c2827b4627db97d27db94827c73f9,
  0x2c472142c3031b2c21cb62c1ca662c17a652bd6a4a2bc82202b7b2ff2afb07c2ae00b92ae00712ada1dd2ad10aa2ac02252a9b8a82a9b8872a911072a8ca6c2a5b8c52a56b1f2a3a3fd2a309e82a2ebb42a00c0b,
  0x2ed30502ed304c2ec781e2e9a17f2e8625a2e3ebaa2e3913f2e26a3e2e213d62e19c4e2e0040e2dfe9d02de5a932de10272dc23642da306f2d28c872d07a0d2cf58352c9f1262c9f1032c9301d2c92aec2c4d49b,
  0x30e3b9330dfbc330dc85830dc84a309db343048b9530394763033c4230288b5301623a2fdc9892fdc8f72fb2c222fa38312f83c532f63c722f483bd2f3a2e32f260392f0c49f2ef300d2ef300b2ee78e32ed8b6c,
  0x338e8e4338083c33111d532e19cc32ad82a32900d332761353259a9a324c20c32243b2320404031fc26e31fc1bc31f98ee31c029c31bf92831b443f317f9f531763ec31618cd3151066312c44531248133120bb3,
  0x371e3e2371d39d37134b936bfbf836a0c4a3679b063672ad136723ce365cc07365c9ae35dd27c355c28f354cb0e3530c553524853352484734e889a3497a5f34929f0346b47a346abbb34124b3339ec5e338e974,
  0x39679e7395f0c7395f0853956ac4393f8a638e7b4138e7a7438cd1be38bb18238bb11238792b73876caa386097a386091d382c005382446d3807bf137fb01937bd33c37bd1b437aac75377b2fd3753c4b373a0f9,
  0x3c7a8333c471463c470e83be721f3be3c233bc532d3b19a893b19a4c3ad197b3abf8363ab40113ab40093a542d93a2c4813a26a5e3a16b793a124163a121a63a0cb043a0c84d3a0045d39ff0ba39b32b5399f419,
  0x3f023d53eff2213efc8fc3edea883ede8a53ec8c383ead0c33ead0a03e541653e2a2aa3e228563e228423e060293ded3133db93543db4cb43d952a03d7539c3d5daaf3d4d1b73d4b9113d45c353d30bbf3c9c209,
  0x4190837418841e416bc20415d3e3413b163413b0f040c930b40b49f740a1bef40913cc404f308402089f402089440104623ff88993ff88623ff33a63fc622b3f843af3f58a613f5403a3f3bb663f213d33f109ec,
  0x43990df43951f24381138437aad44359c99435542943010ce42fabca42daaf542c296842c2930428cbdf428418542840dc427a495425e9cb424fba942183ac420e8bb420e8914204a5441dc35c41a32c9419d87b,
  0x46abc00466f88b46563594654c5c461124045ef9c345e52f645d135e45a1b36459016c4583c184583a7945839aa44baaf3449b2824480c0244809b04462ca744211cf44089c6440214244020e943e3a37439914f,
  0x494ca8549421c04921abe48bf47748b9bfb489326b486e0a9486c31a47d936147c32d7478b4894789394474b39a473bc374735404473534c47352804713af846f28b146f134046e395846e38fd46bc3f246afae9,
  0x4bd44304bc687d4bc685f4bb68ab4bb686c4bac0b74ba22004b9d4a14b939cd4b694364b5ccbe4afb3484afb1a84acdc274a91bed4a8b33b4a8b1b54a3f89649f0ab149ac231499b3e6497321b494cc0c494cb3d,
  0x4f3d90c4f3cb0c4eeca134ec4a924ec0b8c4ebdc1b4e68bd94e4f2124e332514e2732b4e25ae54df19da4de0cbb4dac3734d793e14d4c0554d3723d4d352cd4cf92ac4ce5cc04cb48084cb43964c674614c1ac93,
  0x51e311851bab8851a29b8519ca3251801815180116515bb3351542ae51382c350fd8eb50a0b07507a92e5075177507515350619e4502b4bf50203de4fb69494f9e99e4f6e38e4f5535b4f4ec4f4f43af74f43443,
  0x54ad3b154732a3546e46a54613f354363da53e1234538f159536dbcb536128b5355a08531381053120a2531207552c321952c2b1152979fb528f13b528f0d0528eb7652879ee523cb175237979522f8e751f3b50,
  0x56f908d56f906a56f79f956c619156c52ed56b829b56ad06556923c5568942f56681fa5631a59562443455ffb9955e231e55de00655ca03d5584a0755728175563c47554e2a4551da0f54eb8c954e2ab254c73ba,
  0x599115559910fb598bca85955217595248858dca3958dc8a358dc89558d6a2258a02c75883a04584d29d58428775825a5d57f813357bb1fd5795b1d577a973577a954577704f57770485772b025749c6b5726051,
  0x5bd62275ba14325b518575b518465b3dbf75b3b1975b0638b5ae63c25ae04ae5a949eb5a912155a79bd25a74a285a732105a680a15a3e8c45a3c4745a332c55a2d3565a1b9315a1b8f659ff93959bab5d59b52d6,
  0x5fd11e55f6b2a15f5424f5f25b975f0c1fe5ecec545ec2b245e890125e7e29e5e641405df9a0b5defb035dd59065d6614c5d661145d5cbab5d1bc3b5d0c4415cd93c95cd32dc5cba39f5cb7bc05c314a25be92ca,
  0x625029562100ff61f581461cd216618e9f8617ec9c6179024615c1f4614e984612596061218fa60fb2e260d7be860c1c0660c1a7d60c19b1609591c607a326603a87060240bd60240725ff337b5feeba85fd6bc1,
  0x64f42ea64ee02664edca664c285264c2843649c21e6458439642f36963ea24863ca35363b6a676383c846379236634a988634a969632dac8632d14d631d8c1631699b631692b62fe1fc62a524e6269115625918c,
  0x66d227666c137f6699b5f667eb14666c264665748f6652ca3664ebd06629c8365e20a765e208365ddafe65c3c6965b73ea6595c6e65920ea658c854658c84b658aa8e657cc986559874651120a650e9ef650042c,
  0x6960368695502f68f03be68ed2bc68e940168e934f68d43a768572526854b706849cc36847c146814c0f67f7afb67f2cb267d842a67b69c26777c8d6764b57675f15d675f1256757230673c172673302366fa95f,
  0x6c6d2d06c4c0c06beb13e6bd48cb6bd486d6bb6a446baa2d36b750076b6a9bd6b364796b172a76addbe76ac61616a6f01b6a6095a6a521666a521326a33a0369f782b69ef27b69e2b2269ab97569a001f6962c97,
  0x6f78ae66f6c85c6f58aa96eeeab66eb04106eb03446eb02736e479456e320866e320796e26a876de8ca56de19d76db2ac26d90c1a6d8da686d83a996d44bad6d4449d6d3f3c46d1d9296ce618f6ce61376c9bb25,
  0x716d9c1712e1d37114352710aca070eab1970ab16d70ab0cf705c17c705b87f705118670510e07050be4704592f70458f8702d088702a164701aa2a700d2ab70004bd6fea9b36fd93b66fcd2ba6fc2af06f99257,
  0x73fb3a173d501873a9a90738c034736739e733b12d732bbee732930f731936072fb95272f20ef72e53fc72d731572c2a0e72c00bf72c0090727ab6a72699347257b857233ab3723234571ffc7371ddac071c5045,
  0x756142d7547b91754333875431b6753a82c753a23375352697524363751cbf5751b9007518c117518a7275189bb74df82874ac0b374ac05d74a8374748e00c7479c48743d1a474162f4741046c740e206740c03e,
  0x780a35a77d99a077c9b6e77ba380776921a775dc3c7744a1c77172387708c7b770008f76dc44976d71ad76940d87689296765e3cd765c29876514a9761ebbc761dbd475c18ad758fa47758aa8d757007e7570063,
  0x79ab47f79a010f79a00ed797703f79722e4795c8e67959bd1794f92a794a8b8794a8b0793aa60793822378f347c78dc8c878b034378b026f789f387785a0597835aad782e14e782ccb178212437812951780da26,
  0x7c528a47c43c2e7c429df7c3b1e67c2b90e7bf52f97be54917bdf86b7bc92d87bc54527b82afc7b544567b40c7d7b009ce7acf3097a9e3a47a9845f7a9122f7a3625579e012479e010579dc00e79b62d579afad2,
  0x7e18c4d7e0eb307e019b27dcb2f17d973657d80b7e7d72a247d651477d651227d3a1c77d1e94b7d1e9107d1e1a17cf2c867cbc9987cb2c177cb2a7a7cb29a77ca41f37c93cc17c923c77c7c8937c6dc097c528c2,
  0x7fe5c7e7fd8bb07fc73277f4824d7f4649a7ede3e97edb4ab7ecf3397ecf2837eb6b827eb5abb7e97a6a7e7c4a47e7a4b07e5b1087e549097e548d17e521507e520db7e4695b7e46927
]

private def fiberData17 : List ℕ := [
  0x1702fb015eb100155336014c306013716a013716501370b40137061010d8360104bd300f02e200e990e00d3cac00c208200c207a0097bf800938b2008aa510068bd90064ca600554680053a9600393f3002ca95,
  0x467b0a04300c10422412042234204222750405bb403e69f103bea1d03b4bc2037b1c80376067036e8aa03462fa033fb9f02f1cb902e4a1702913670290b59021e8bd021e87201b0b8501951f2018b9e701728cd,
  0x6c339206a404d06a09f8064317e0643144063b0ff0636c8d06301ea062d08105f1ae50594cae059323c057cbb1055b91105523d70541bcc053f20e050b34b04cf44c04c387304bdc0504bdb4e04bda7e04809db,
  0x822bf50811865080b21808099200804bd507f688e07f5a0407f1b1c07df30907de9dc07b318007a08a707a08830783a40075f9f507389c4071325e07130c307130a0070f88a06ef8b906ef87106d58ac06d5868,
  0xa02b2e09c81cb09981f0098c2c9097f2f50975c0209759b009679a30958098095805e094e9b7093bb2a0936aa40935a09090c1ec08deafc08d68ad08c74b108c02b208abc2a087a8030873b6b0845935083d321,
  0xbd09710bc620d0ba999b0ba992b0b8e8540b8e84b0b760e20b6b20a0b584660b551260b551030b1da600ae20de0add3da0ad7a640acca980aaec400aa9a080a8c2cf0a87ab30a812660a5b2450a4791b0a1987b,
  0xe0bb340e099990dfc3bc0d9b2aa0d94aa70d910140d7d9c70d52bc10d4eb7c0d41b700d1e2a60cfeb450ca94670c9f8380c991450c894b60c75c240c5680f0c5680a0c452af0c324860c001760c0011e0bfaba3,
  0xfb5ab00fb346e0facbaa0f9b2a10f999380f849810f849160f823030f5fa390f4f9230f4f9010f158070f113bf0efa2020ecf0570ecf0460e91c8b0e7a9fb0e5b23e0e57a280e5536c0e50c630e304190e11be1,
  0x12b386a12a7830129618712960f41259ab4123a441122b3fa11e430211d88f911ce14611ce0e811c698911c68f711209eb110649b1091850109184c1021bcb101c96f101c8d4101a22510149e80fe8a8a0fc9cc2,
  0x15ac42d156224c1558cc01514462150982c150388014c001614a0b001474a6b14691ed1465a81145048f1450313141f1e1140b0c2140b0a413f8c7513f2a2b13ed4b713c648813ab02d1334982133491212b388d,
  0x16c101716943901689129167e34a165b40b165b341165b33e165b274165b1a016424151634a491633b771625855160390a15e60c615e608915e08a215e087515db0ba15d040615d033715d027d15d01b115c7453,
  0x18f393a18f381218f21e618eac9718bca6318ab2c718568d9180ea5f17e7ae417b3874179027b17599d5174ba8617483ac17463ab172b0c7172b085172a2e0171ac3517038fa16e94c316e69d616e0a9a16d7077,
  0x1b363c41b330ef1b2d32f1ac61611a8149c1a3120f1a29c0c1a29b3d1a29a851a2409b19b696e199493b19948d0198e979198c318198716d19870cf1953a54193fa8e193a3ed192516c19250d3192501e190bc96,
  0x1d45bae1d39af11d3615d1d361251cfc49e1cfac521cf190f1cf18ed1cdec201cda21b1cd20511cb22201c7eacd1c1014b1c101101bfa3a21be54801be40ee1bdcaf21bdc3e71bca2ad1bb79001b5cc921b3d8b5,
  0x206b91820623511ffb4491fddcc41f60c3f1f5aadb1f511971f3b3811f16bd01f0726d1ed014d1ec89f31e584951e3e2a31e299471e299221e1a4a11e19c5e1e0b3ef1df92161de4ae71dc83e81d6419a1d6412c,
  0x219c0e1218a3b02186ad8217d12d217681c21684a72161b05215f31b215229021509732150954214fc3821491d421310b821310b021074a420d7b6f20b1c2820ad9dd20a68f2209c1f720941f9208095020808db,
  0x24071bd23fabdc239932823551fc234fb7823440d7233d21222ea0eb22a9317229b94c229b914228e45f22858a32285895226f9d1226eaa822592ba2246a7c22380cb223806d221c43421a393c219d2f3219c119,
  0x27a10a5279c97a279c91d2772b01275bb84273610d272232c26b43c826ad149268dbaf265d827264111a26410dd2625888261098b26108f525709b82549b8c25474432525af8252143d250ccab24df4462430c44,
  0x2a6e2bc2a40c932a3cb8729a88ca29a8869298f469291101b28e815728e80fe28d396228d38f128ceb7328cc97428cc8e428c007f287ca01286c909286c8d128632cc2855ca3280e3ca27d9b5627cd40327cd34d,
  0x2ea640f2e6fae12e638f32e359412e22a3a2df89cf2dd0bd22d54c872d20be62cd12b12cc29592c5594f2c558df2c4136a2c3a0932bc58cc2bb52c22b9ba882b7e9a12af43fc2ad32312ab7a672aa11cd2a919b3,
  0x3065c183065a7930659aa3061c36305f968305f930305abc6304b48a30413de3022b9d301f30f30014a92ff42da2ff0aa02fd14112fd12722fd11bb2fb913e2fa5c762f9fa292f9b1c22f4bad42f1abf92ed6c60,
  0x331a804331287032ce83c32c917532490e731fd8bb31fd89131714b03129c653126c3931219e030e085330e084730e084130e080830b5a5630b500c30acc143093c00308604f30860483086001307219c3068c56,
  0x357b802355641b353ba653526cbd352641c34fcb9834e3360348bc9f3482386347cbfe3467c1a3465a1034592d634561d3342a2dd340ca70340c9ba340c39733a7b823396184337c1f433393883333b5b3325bce,
  0x37a4b8f378e97d378e9483782aa2377e35a37643f2373a3d83731335372049836f1ac536b924b36b6a333685b433685a6f367e457367d9d03643b8d363841636381a6361d81d35d7b4835d79a835cf03f358283d,
  0x39b0c9d396903139672d7395f234392b059390e3dd38fc24438ee3bd38d982338c6a5d38c102838b933038ab1e2389d4b8387718e38298193821a8b37f2b7b37cf40837cf27f37cf1af37cc8fc37c43a837abb08,
  0x3c6fa693c1f3b63c08afd3bcac273bb0ad53bab9c93b59ac13b46a683b460e63b433293b322ea3b2f11f3b1f0a93afe47a3ae700d3ae700b3ab52533aaa2ef3a77b933a6cb2d3a42c543a2faf03a103553a049cc,
  0x3f6d9063f39bff3f129fa3ee21fd3ec03643ebb1ff3ea41153e7c2c43e78bb53e2b40a3dbdb073d9ebf13d98c6a3d974643d859403cfec843ce815f3ce815a3ce807e3ce80633cb5a463caba4d3ca3a4e3c98376,
  0x423f331423c291422022141d245141c5c5d418290b418290841828d641828294178af44175adc4129c22411e35f410f347410f1a940f3c4f40eca3740ab9e94089160408115b4081127401013140100f63fbdb9c,
  0x451dc4244ff32744fc4af44f5cb444f2cb244e890c44d4af9449ec2b445e0be445180e4445ac644148b643f92d943df97c43ba835438f849438024a43713b743382d3432381f430c9ce42fdbc942cfc7d424a241,
  0x473926e47391bc472e49946cdc8246cb47c46b8191469632246893574687b1a46790c946631c04640c7f463f41f460abe345eeb6e45d8a8c45c79d74581821457ea0b456a2994563c2c454d474453ab3c453a9b4,
  0x494e985494e8dc4944a6c49219434921921491cabf490836348fc42e48fa37248f4c55489b0a1481520647f198647f18e047e317747e315347c52f647b344847b20c447a029d477bc72476d18c476aa6a4763c90,
  0x4c26ade4c0902b4bf597f4bd42ec4b729df4b362bb4b29b7f4afaa1e4ad4adf4ad32d24ad2c104ad2b444ad2a734ad29a44accbdb4a794614a69c264a651884a651694a5788f4a4e86049efa1f49a7a24499a3ec,
  0x4f090f04ef728d4ed9c594ed50e34ea631f4e7ca774e3da824e2a8bf4e2a8904e0e3e44e0e1344deda0c4de1bf04d600134d5283a4d290d84cf53234ccf09a4ccb2a94cb79724c823c54c6d30d4c374aa4c352ff,
  0x51d713251d0c4e516202251423c050fc4b550d088b50cf97850cf8e550802b85063b2550511965051102501b3eb4feaa924fd8b0c4fd60404f572524f552234f482054f3b9704f3aa764f37b394f37a834f09163,
  0x53f345053e6c7853b5a585367b9553132145301b6652c825752a4c5a52989fe5288bb8524929e5247c1e5246ba05231995523195c521c99e52003e051ffbf651f611751f531951dd05251dd04351dbc3151d7166,
  0x56a38a856a3887566f14a566ea61563f0c855ef09c55ec21155ebbcf55933615591005558919d558912855374ba551949a5506a2a54e54ad54e3bb354db82554c2c7e54abc6b54803c3546a992546a933542bb16,
  0x592731458f2b58588c0b7585e200585546d5822b26580a98a580a96757f712f57f70f857f324857cc3f7579c06457871f65786ca55768be9575e33f57581b2574382456f5a5056f521a56f239956ba0ae56b3242,
  0x5b2f86f5b190155b148bc5b148af5b07b5e5afc4375ae194e5aa18395a98c175a98a7a5a989a75a9005c5a8412e5a642265a61a355a0923059fc2ae59f488459dec8e59deae359ba83b599d89e599d8765975a59,
  0x5e492bd5e42b525dfb1515dea3795de438e5de14705dd235d5dbe1d85d4aaed5d3eb715d3a9835caf0205c6f01a5c5f1525c31b655c233545bc7a4f5bb53a75ba0b7a5b94c1d5b901ee5b5089f5b508945b398ce,
  0x616ec0e612833861281b6610682f60f83a560aca3b6081c3b5ffbc325fce29b5fc83155fc69ad5f8d0375f8a9ef5f772195f37a275f322435f2d2b75f268325f263495f261a55f00c715eecbdf5ec41e55eb2aa5,
  0x655dabe64e10da64c845b64c6a946475b68642648c63da36963d51de63d392a63844a8634686b63383a662dfa6262ca2ac62b0a2d62ae255624547361f1c0161f1b4f61bac2561b532b61b4a9f61a787d61a785f,
  0x68a3a9c688437e685244d684d43e682839e682813967ee88667ee87967b7ae66751b6267359c666ea29766d82ab66d5c9166c1215669688c669686e668cc4b668a892666f034662948566171bf6615006660c818,
  0x6aca0456aca0446aca0116aca0096a904776a8eb1e6a7cc476a400976a2e39b69fd3b969f49e369e3c6f69c939a69a728769211906921136690394269038e968fa8d268f3c3368f1bfb68e025b68a409968a4062,
  0x6dc223d6dbe4816d65ca26d54b326d201646d1c2e96cefb7d6cdead06ccfaf76c883896c79ba96c4caeb6c294586c1fc096c1098d6b922fe6b8fb406b4cb836b358566b358426b1e2c36ae71246ae71056aca04e,
  0x704f2367030b8b70299c570143206ffa2ca6ff33746fce8006fcc2b96f5f2b56f49a136f11b466ef905b6eef8ab6eef86c6ee7b536e8919f6e7f82e6e75b0e6e4b18f6e4b1376e2c3ba6e1487c6df7b0b6dd0423,
  0x735883e734695873468fd73432cb7337194733710472d420772933ee7251bc7721033b72101b571b5c89717a0b3717a05d712b2ee7100413710027171001b970faab670ccb757092b91706191c705ac3c704f4bf,
  0x764b3be763b32476052e87604ca075ce48375911e47581a3f755ec04755eb4c755ea807558a2c750a9c374d09a27490bfd7472bbb7456a0374294b3740619873ed46c73c444573b1b6d73a21be7381bd6737028f,
  0x798cbe279380c5790d02a78a6238789fc2f788ea327873156785d42177eeb0477ecc2977e73b277d4c7977a0293778ba89776e45c776a096776917b774705a774444a773fbf47707b9676c31ca76850b1767f078,
  0x7b319557b318fb7b1abcd7afea5a7aec21c7ac316b7a8f4307a7eac07a6a1137a6a0ec7a5b8ea7a5a9da7a3110779db31279d419379d415e79c8c0779c8b3379c8a7879c89ae79c89ab79c13d179a79d2798d22f,
  0x7d209c17d033807ce8b947ccf43a7ccecc17c85cbe7c75a477c358a67be2be57bd825c7bce4bb7bce40d7bce33a7bce2847bb60587bb604a7bb4bea7ba59ac7b652d17b610267b4c9d97b3a3a17b3793d7b378d5,
  0x7fbabad7fb3b507fb03a47f9f47b7f6638a7f610337ee893f7ecab1d7ebca227eb6b5c7eb42c87eb0cbc7e9409d7e79b117e698107e5a4947e590c07e498667dc62ce7d783d47d3ea2e
]

private def fiberData18 : List ℕ := [
  0x25cc9e0235b410235a74022c19e022c057022c046022439c021e811021e8090208b1101e1b2101998ba0172424016019b016012b014837100a51c20079418007927900791aa0069b55003081a0025c5b001c262,
  0x4cc19604cc10204c724304c01be04aa414042ca03040cc0003e2ad803cdb2903c129703a935803a0afb037db0003560a80356087030d4c203008ac030086802b50ab02b506c02944620292428028516d02850cf,
  0x812c7d07c1431079db5b075a449073fa4f073baf1071f10706db22906abb5f06820bf068209006594640629c38060348805c298505c28dc05c12880599b650581255056bab6055ba110523a7b05028a104e3b0f,
  0x9e81cf09e735609d10ef09cb0c309cb0a009b58c809b0ab9099f3d70982c4609713230948ca00900c3b08e508f08de1fa08a29ac089a94b089a910088d4b50889b02087027c0867401086734f0853029082632a,
  0xc521a20c198960c081c00c010490bd849f0ba92440b97c050b97b4e0b97a7e0b819d20b3f4400b3ca900b2e1200b28b350b2424d0b0ec340afaa490acb92a0a823f60a6cc440a61a590a45a9f0a290310a1c11b,
  0xe63c260e32ca70e162680ddd3f70dcbb7b0dafbd20dad15d0dad1250d7a2f20d472250d3d9fe0d2f8280cea8800ce31760ce311e0cdaaab0cd0c190cbe8770cb9bd10caabea0c8ebf30c6fab80c66ad60c62313,
  0x10e43ef10cf43710b795710b78fe10a4a0b1043cb9103815010380db103795a101b3731016cbe0ffe2ce0fe1ac30fc7bbe0fa1a240f45a8a0f450a20f450750f3bbfd0f1a4a30f02ba80eedc410ebb3aa0e973e2,
  0x12c93d91231b61120993d12098d511ce85511ce06511ca21611c1cba11b74ab11b5bc1119d89f119d894117994511624ae115c2c011509811150916113028b1129ba011298ca112986911092c11101a0c10e942e,
  0x147f349147f1a514691c314664c414528d91443850144384c143283c141ec1c14153ff1405cad13bfa9313b3a6a13afb2d13af89c139ebda138cacd137395613590a91357b08134f22d132439212db05212db043,
  0x17388621735a5117213b4171600316daba716d926716cb46b16bf1f916739331659b0d1634406163427d16341b1161647215b53cf158504e1585044154fa05154ca13153235714eca0f14e625814d42fa14b5b2c,
  0x1b0730c1ade99c1a53b0a1a3d9cb1a3644219f3b5919e9b50198aa6419630cd19630591952a07193e89d191e96a191a2da18c301f1865800182b8ea17f53b117e605417e604b17c11801774bee175a36a1738899,
  0x1e87bce1e7ebae1e464551dd94111dd92721dd91bb1dcaa011da6baf1d991da1d87ca61d250be1d14ab71cdf15f1cc71e91cbf3d61c6c3191c383761c348841c0a1bf1c08c7f1baa97a1baa91d1ba7a0d1b639dc,
  0x20b180820708132062c4d205fb532059a65204cb0320189d81feb1871feb1081feb0f41feb05a1fcf2371fb7b3f1fb24971fb09ea1faa1611f9610e1f8eae11f85b601f4b9f21f400c11ee93e01ec7ad71ec310c,
  0x221e119221e0e121e308c21e306e21e1c0321e1b4d21dac7121c348621b716021afaee21ac88d21ac86a21aa3bc2193b85215fc9d215da8c215c0d221460012141ca221082322106ae520f982f20e7bb720c42c6,
  0x24e10df249f31a248182d24603c3241041224103422410275240991c23f9b2523e8ba923be8de23b4b9123a129c2396c1b22f443d22f207022edbec22c799422c7904227ebfa2271ab3225425f2231ca422229e1,
  0x27b32a727991fd2785463277bc6827688b12732c58271f18e26f486726dc18a26dc167269823d26682172660bcd2619bfb25e782025adbbf25a781b258c47c253f2542521aa924fda0924e217724e215324e114f,
  0x29a41f4294eb5c293d8ae291742a2906bb228f617828f60e528df49328ce17d28ce1482888423287e29e2842413284233928423332842283284227128421b928331fb282daea28073ad280581c27fb32227fa1ed,
  0x2d403cc2d0a39f2cf8c962c9f9d62c94a1c2c7d4502c5937a2bf183d2bd2cb62bbcb8d2b862922b7db2f2b6d3bb2b1a47e2ac3a4a2aad0322a3d9822a3d9122a261922a118fa2a118f22a118b42a1186129fa023,
  0x2f96adb2f711662f711322f6d07d2f6d05f2f3b80c2f37c922ebbaa82eb34892ea71472ea71222e811422e810e92e7b13f2e653ed2e25b6b2e0aae22de01d92dc2c8d2db992f2db98f82db5c8e2d86b2b2d7d82b,
  0x321682e320ba9a3205a3531e3aff31ccb263194a4131708c0315946d314fb9331400b5311a30130e1bac309d3703098410309834430982733077c82307519130693803044bf830361e4302405c2fc63dd2fad8da,
  0x34921f6348b9fc3472bb3345600233f2c1d33f11f733bfb0633b7bb0337b2cb3377c483368be33367bf2334aac7333d0d3330da2132cb9cd32caafd329691a32968dd329128e327c1183257330324c1a3322e812,
  0x36b819936a9c803672ac43669ba13642b6435c82b235c6c54357248c355fbeb355c3c9355b0c935579ef3556375354f882354f87a353ab32352d18b352d0f535191f134d03a434a918834a916934a7b40349329b,
  0x39a91d1399d929398c056398c04239861d0397c35d395034a391f0b2390d28138ea44738e41a438b92a5385fc5e382bc59381acb7381446e37c82f537b434b379b212376249c373430e36ff2ad36e388136c293a,
  0x3bfd0d83bef31c3beab473bea9a93bd81d33ba4a333b988303b8e2e43b811b83b7182a3b6b1633b6b0f03b60bf43b561733b561543b33ae33b022873adfb463a963543a8b2523a71ca93a69aca3a4ec0939d99c4,
  0x3d198eb3cd4af93cae0243ca48353ca040b3ca033e3c978b93c978713c849343c763433c7633c3c7626f3c761b43c6b3383c6b1b63c6818c3c6812d3c60b203c4b4663c414b13c23bd53c0c3ca3c0b3513c05b7d,
  0x3f3e3f93f39c853f232fc3f08a1e3eca1553eca0fb3ec02d43ebdb9d3eb61c63eadc5a3e853e43e4b43f3e3fb833dff1723dfc08b3de99133de98ec3dd21ec3db99173d9b40e3d8e2223d732083d6a4bb3d67a63,
  0x41e387f417b9f041754bf413bb7f4123858412384a410f924410f905410124040e98bd40e987240d7a5c40cda1b40cab8940b69594098a6c405aa2a4052451400b2d03fe7ac83fa632e3f6f03b3f582473f41c83,
  0x4441c3343e2bd843e2b6643e290b43e28d6437d31f4360286435eb05434f44e433f44c43339494325421430d3044301a6042f2b9b42bba7842bb9ab429323b428e8274287026428181d426e98f426e9374255cc0,
  0x4731c69471e9c84677c0c4677b3d4677a85465fae7464a20e461524e45e0c7545a9386454733645471a145470454525c0a44e0b1244d5a4844aaa3e4490806447dc02447d9b0447a82c445ebb5444e995444e95c,
  0x48d586d48c940d48c933a48c928448c927048c91ba48c91a048a93c248720864872079486b8c6486b8894853374485217b4829af447f923947d894647d88e847d5c9847c9c654773abc47734304770c5247463ba,
  0x4ac28ad4aad99d4a8b4bc4a42ac24a274574a222ac4a1b1584a1b0fd4a152ae49f28e649e203e49c00cc49bebf1496a03a4954906494fae8494d2ec490916c49090ee490907b490309248f7c8a48f23e748d58cb,
  0x4d08bb84cd5c874cca1894cca0f74c951bd4c78a564c4ac6a4c411d74c36c2d4c30ad24c06af64bd2b3b4bd2a6e4bd29bc4bd29b54bbe2af4b902984b883944b6407c4b5a8d74b34ac54b2aa774b14b6e4b019e8,
  0x4fc7ab14facb954fa83df4f759934f7595e4f5e2a34f3fc0f4f2f46f4f0c2944ef4c8b4ec73e94eb40174e69aa24e382764dd52664dd4b814db59834db4a314da4aba4d9da1d4d972994d4ca2e4d172b54d16b6c,
  0x522a1df51de26d51de26b51de05351de04751d99985196b10513d9d55131b995111037510533450ffbc050fc01050dd8fc50a4ad150931235093101508e152508441f506e93e5033a8f50190a350190955014bb6,
  0x55dc90d55681395565834555db77552417455240e45514a1a54efbf554ddacf54d009b5491b79546d8aa541004053c89dd53b416553a217553840a5537daf3537d90f537d8ed53742f753080c452c82105298ba5,
  0x58bca2f58b99385885435582db82582c8415811b1857d744357d62ed57cf49a57cdb6d57b136357abbc4576f807575a1705741a2b571c1ce56d1c2b56a23e55697a04568ba155663171562e01e55ec02155dd2eb,
  0x5b0f3455aff9f85afd2a65af7b845acc0b75ac88935a843075a5f1e55a382dc5a3783f59dc10959dc0d159d8c5f59cb00d59cb00b598308e5959c3c5942c5d593c8a7593c8835938c2c5904a8258e7b9858da2bb,
  0x5d4095b5d409275d3c3725d392205d388ce5d36a615cfa0255cf8b1b5cda4175cda27a5cda1a75ccb39a5ca3c1a5c95c325c701975c609db5c124775c0a1155bfb4165bfb1a65b86bde5b792955b5543a5b0fc78,
  0x5f8a4455f879285f733245f67b1e5f5317e5f531445f413e15f24ae05ef116e5ee80735ed03e85ec83485ec81a85ec22005ead8605e8aa305e87b7c5e4025b5e3329d5e073375dbf45c5d959905d959365d7f039,
  0x62f9223628e2f86279804626b866623bcc16202ae961d24846198289618dc2f61799e76163c81614697c61140e7608701860684276065b886060214603a3c55ffb1435ffb1215ff4caa5fee2a45fbc36f5fba2e6,
  0x654ba4c653d4af653a09a651db1564eb1ff64e980f64e980a64e4a3864db3d064d7afe64c536764aa022648f8c2648f8a463f9a0663eb3a663cb21963bc84f63bc84863afc9963a48886369246632f3fc632d3bd,
  0x66da3db66d1a1866cc12666cc10366c40bc66c40af66c04a1669a429667f0b6667c44b66433626639ad5662f25a661a11f65f9c0765f99ae65e51e665cf09e65cf07665ce28d659c2a065970786574c156560c95,
  0x696f8b069569c16945c946939ac969212dd69119e0691041e6910168691013068dda3468cb38768c309868c305e68a91c9684237e68123a368122ef67dd3e667b0c3e676294a671fc766709a6966deab066dc4c3,
  0x6c6d0d46c560516beca3f6be69f56bdd3146bcec046bceb4c6bcea806bcbc736b9c4746b6693b6b668d06af706f6af28196add4b06a871ad6a7b9cc6a7ab8c6a6c0146a5f8e269e63cb69c33c869ba9b2696f8b8,
  0x6f93bc66f8d8bb6f8d8916f374366f114676edb2be6ec9a3a6eb725e6e629eb6e3da286e1ab286e10a266dfeb526db604d6d9e0156d7c2a16d6f88a6d351796d0a0e36d011c56cc43976cbc38e6c95bb96c6d16f,
  0x71be39071ac44f71761e3716348f7155cbd7148c7071278167123ad37119833710e94d70fb36870faaf070c238a709e05b7050c907034ca87026c60701d9116ffc4396ff54b86fb2a026fa84086fa827f6fa81af,
  0x7610a2775ea23675a5135757fc2075619d474ed90a74e0c2574d430974641b7741e89774183a2740697f73db3c7739f3d4739d24b738221f732420a729894e7291c56724513c7229100720e14071f81c771e0c91,
  0x78dd98d78dd92e788a2df7877ade7872a3c786019f780319a780312c77baa5777a41e2776cc61776babd77392bf76ea0f976ea0f376ea07e76ea06376d447a76d296276d28f176b844a7665964764ca457640b16,
  0x7b2f35e7abf0367a97cb27a890747a7f9417a74b317a66bfe7a53a427a4ccac7a3fb277a22c227a1d16b7a0f95179e08ff79bb83879abb1d795a186795a0e0794c8c7794c88579428a6791dcb479172d978f94b3,
  0x7da69f37da33787d038057cfe3f07ce1bd37cc11b37cb8a5d7cb238b7caab8f7c8f2507c8db177c3930b7c2eb967c259317c258f67c0ac797c08b5a7c08a917bd30647bce0c57bb6ca57b93c9b7b779ca7b5dc6c,
  0x7feeb9e7fdba537fb006b7f9747b7f9494c7f949147f81b697f65a2c7f4d1de7f401847f3b4537f292967f263ab7eb880e7eb7aaa7e8c0b37e8c05d7e6d2cc7e533dc7e2d1ee7db62b4
]

private def fiberData19 : List ℕ := [
  0x32815102db49902d9aa202d084d02c784f02c784802969f402240c10210ae2020718401cbaed01c110a01ae36d016ba6e016b9bc0137b0f012eb2d012c47f00de8a900d03ca00adbeb002fbc6001f248001bc50,
  0x5d0a87059417405940e4054a45c053824f052200205160ee04efc880478058047804a0461406046127d04611b103f91f003ec04e03ec04403e58c803e530103c2a7c03a62e0039ea8a038f1cc0380129035a041,
  0x8941820894112085b4bf081994d0807224080409b07e29f907c5a1407c585607c58420799b8d075d878075431d074318507430dc0740a4e06d4ab006cb33f06ba3dd067a46806174860603bb005eb0bf05eb090,
  0xac70a50abec530abcb480abc9a80aae1ca0aa7a5e0a7b0f30a6a4570a26c3309bc23409960de098a9c5097088a095d8220935427091ba9f09163b9090fc3c08eaa0f08e7c0108e7b4f08e501608be32f0897bba,
  0xd292ec0cfbcbc0cd74a60caea260cabb410caba740c839700c2bb510c062cf0be1b0a0bc3c4d0bb4aac0b7aaef0b6da000b642430b5ab950b4a3190b3c1600b2ca280b0f03d0ae94aa0ae72d60ae523e0ada22e,
  0xfc548b0fa335a0f5d4700f523bb0f23c9f0f211780f210e50f0e1680f0e1300f099800eac0770eab4110eab2720eab1bb0e812ca0e779520e70c6c0e398650e323a70e0c3e40dda3c40dbb3020d5ac460d5331f,
  0x1295b081291c7112919be1263175125eb81123f0d312358b5120e00511e791a11e78dd11dc41011dc34411dc273116f0a6114abb1114142e111fc62110394910d78061081b4910819a5104c2571010b990ff08c4,
  0x15c71bf15572051541382151721314fd90f14fd8ed149548e149180f149180a14411881441169142a32b140148513a28da13962c51387aa7131836e1314350130a3ee12fa80812f211312f20ec12e21cd1299419,
  0x18da2aa18d099a18d092c189e12d189436718783161839898183985e183030317b6032177a99d171fa061718b0916e949216e5c6716ce46f16cc08616cc07916c69e816a9abb168f99b168f92b163ac8915f21c7,
  0x1bb516c1b881651b0119e1af336b1aedb391aeda831adc18b1adc0f51ac9a391aa3b151a6434b1a5032e1a2f9ad1a10bdb1a0b11c1a029fd19d8bb31965cb81932934191b93f190380019032f318f90fa18f7cc4,
  0x1eb6ae31e868141e4ab1a1e209e51e023ab1dfd9c91dee8181dd08e61db13961d6dcae1d4f3bf1d372b21cf1b461ce192f1ce18f81ce031e1c91b121c56b181c44a5d1c4103c1c108d21c0a2401be23f51bcbb58,
  0x218d053218d047217e0e2216335f2142c22211d26420d4b8c20bac2d20b103b20700c6207008920668382061a0b20593fc2021c1d1ffabbc1fef4c01fed82b1fceaad1fa04b61f773be1f6a28e1f4cbc81f0b9ce,
  0x245844c244817123db40f23c8acc23a39c1239c9c32387867237789a234546323300d82324bf322e8ba122e0a5922e01f52292c21223ebe12207c4221fc19421fc10421e507e21e506321d003e21bf87b21a68b2,
  0x26d5862269a94a268b39a266b1722650a042633831262dad1262d1352621c9e25efb7925e9c6925d14c325c1230258ea78258e9ab25532df254e811254e809253321a2517a7624ed48024e01cb24c082124812fd,
  0x28a830c28973a22869181286911628110ae27f824727f22772797b7427401ff272c0f9272a2db27288662723c302714cba2712ae8270da70270d9ba26f70a226f707526ebb7e26e10bd26e107226ddc1426d5899,
  0x2aff4382ae28ca2ae28692adea292ad29df2aa39912a6ea122a682372a533342a3b9b22a194002a18ace29e348129c6bc529a93cc29943a52981a42293c8cc293a2fe291f43d28fc3f228f5a7b28e449028e0b59,
  0x2d1eb9c2d199922ca51472ca51222ca393e2c9db432c9da6f2c7ccb32c6cca42c492912c082692bf206f2bddbec2bc7c962bb39e32b88b662b6ebf72b6949b2b689f62b55c942b2a2eb2b2a21e2b20b772b0fc77,
  0x300ec0e30060172fed0372fba9402fb13c32fab3c22f522322f343602f064782efc0bb2efc0912ef39da2ee5cbe2ec7c912eae3852e2fb372dd0bd02d9eb652d9d30b2d5ac652d59ab72d543982d4d9462d4d8e8,
  0x323a97c322034732201a931f53d631ccc6631c981a31bd128318a1d4316b2943160c36314f8a131423fb311c2f530e4aa130c2b8730c012030a9a663095299308ca1930762ae3063afc305a01c304fab1302121b,
  0x33d533833d51b633ca02533a210d3394850339484c337cc4e336c8a7336c88333602363346286333a81e3326ad5330c23a3307b6832f8bf932f1bb832ad18e3286297327dc12327db42327da75326fa953253c24,
  0x35c00ff35b0ca1357bc353568874356496f35648d435552d035412e6354024534f93d434f13d134e59ef34c89db34a1b713490c2a348ecb2347c2b63434ac8342224c341095633feac333e685a33e216633e2132,
  0x389b8a3389b89538841e23879918386b3a6382f2d8381ab2537ec1f737a224b3777051374995737498fe36f246a36892f73664997365cca836410c236410a435fa83935dcaf635d919535d915c35c297d35c2948,
  0x3abc8fc3aa19cf3a914ac3a733403a68b203a5cb133a3fc233a3f8823a3f87a3a379e13a1918c3a0d3df3a09c8739ff4b939de17a39de11d39bfaf439a0b30397343a397028b394e15d394e1253920b6938cfb93,
  0x3cb526b3ca92b83c949763c9491e3c90a0d3c484613c3bc083c3ba7f3c3b9af3c080273c00a9c3be53073bb61d33b88c323b5bbcf3b43c1b3b269733b269543b2313d3b230d53ae937f3acc9fa3aca4153ac1391,
  0x3f42b8b3f402fa3f17caf3edeaf83ec396d3ec38cf3ebfab43e6ca8c3e69c513e4c2c43e449fb3e3b0b63e0fbad3e093943da1cab3d4d4843d471233d471013d1612a3d10b6f3cf4b783ceb3733ce20973cd8a0c,
  0x42a48644297b9e4294010428ea5c42598c5424aac0422c9c641f8c4a41cf22f4172300413fabc41262c940e0b8e4094bf64051a8240280ab402806c3fe0c163fe09a63fad2bf3f803da3f5d0b33f5d05d3f448ad,
  0x4510bd344fe43744ba40d44ba33a44ba28444964ad449343944859c4447447a444522d4432c2f44249ee4403c2843f8b9243c1c9d439ec0b439eb3e439a1d6437d90e435130d433b9fc432848342eaabe42dbb72,
  0x47a21e0477347b475ba1c4753331473841c4734004472b2b546f5ba946e490946e48d146dea5646b800c46b22f2467545b465fa11465b216463628946310524631043461983345a9b974581aee45769244576905,
  0x4a2e1064a29bfa4a1bbed4a1095b4a1092749bf02649afb6449a8b35498098f4980937495144b4910c93490916249090f148c7060489794248978e94865c5a4861ae4485716b485429a485338f483c22747b747c,
  0x4c573044c418c04c3a4644c0281d4bfea984bf403f4bcd1e74bc38344bbf09c4b8613a4b5b1004b4043b4b2b0924af1c484aee0c74aee0854adab104ad24bd4ab83b44a9c40a4a848964a772da4a44ac24a35ca0,
  0x4e93aba4e748b84e748b04e433de4e20b294db11984da69a34d60c344d4e8034d3dc794d2f85b4d2e2a64d230544d2304b4d082024cfd2a54cf68884ccdadc4cb34094cabb174c9242b4c8b8404c633a04c621d0,
  0x50bc0ea5097af95043c055043b4e5043a7e4fdf2104fd89194fd88e14fcf3274fc2be64f4c8eb4f3b8ef4f3048d4f2fbf14f232014f1e8d94f194034f1934d4f0525b4ee393b4ee38d04ed73e74ea2c824e9d1dc,
  0x533441e52efa8152eaa9d52d42d452cea44529a389527a3a8526702e52633755243296520020851e332351b49d25191231518f407518f1ae517d26a5163bb5514cb76513e265512db215119a5550d1a3850ca024,
  0x55cb3e955ac249556e3ea5563b5c552b46b54eb97f54e8a0354de26c54d382354baba354b9c97549f9645489c44547a35e543937c54360cb543606d541e42053feb4a53c5c8a53c095a537bb7d5351253533f26d,
  0x58afb8058aa35258553b7582dc2c5827c26582301b580f03557dd070579c0ba57959f357939a4574c3e3573fcb05715b6c570007d570005f56f82cd56df25a56b94495685388563798756378f456131b755d60e3,
  0x5a999315a998f65a77a355a3cbfe5a193c75a10b5d5a0082859baa3c59b704559b503a59988845991bd8598e0b9598e071594fc985949bc059452fb593eca359339d8591a9a258d788d58d786a58c920e58c010c,
  0x5ddfcb15da84735d9cc755d8d06b5d8b08b5d6aaaf5d6343e5d4c3845d483545d323ac5d219d15d179fe5c622a95c34b1c5c0a0075bd78be5b99c025b999b05b64b835ae64555ae441a5aaeca75aaea3d5aa2a17,
  0x611e88760ec9c060c61b3608fa18608d94f608d8df601f3ff5ff0af15f7d9775f7d9535f6eacb5f548495f35ca55f1a47d5ebca415e98c255e8c0805e539835e488305e43c3f5e1f1385e084045e0834c5e08280,
  0x636c9e6635a26763314b5631b88162e99d562e64c162d920a62c3c5d62a6a5f62a59c8627ac4f626dac7622d0c961f485961eba9b61c411161af4a261ac36261a435b619abdc616c02c615f989615f8f7611e8a8,
  0x662b996662b902660594b660591065d73e265c1b33659c357657009e657007665391436539121650c47264e2a5164dc11b64942e9643296364328f0642ca8f63ec05763ec04663e988c63e986e63a839f637d9f1,
  0x67ce370679c47e674d207672b92e67153f4670dc13670da71670d9b966d6b3266d230666bf45e66b1215669ab8666953c16692ab966839b8667a23f6670441665ea1d664282a6636417663627a66361a76635c45,
  0x6a5fa9e6a5d4746a4ec8f6a40b906a381556a380fb69d2bcb69c1ad96974a626964459694f8aa694831b69351996932c40692e2586909ade69029e468e13d768bba5068acbef68698e768640196849bf8680fb9b,
  0x6cc3c956caa0736c993536c970cd6c8bbd26c742a86c3db3b6c3d9b56c3399c6c1aa466c0f9936c0f95e6bf04296bef1266bef1036bd09456babaa46b993056b1d99f6b10c8c6ad1ac66ac7bd56ab3c6d6a6c23b,
  0x70261ea6ff949c6ff6aa36fc924a6fc5a526f8bb2a6f139586f138fd6ebf1796e73aff6e3401f6dfe0556dc94526dc72686d61a546d5baab6d469c26d148b76d0d13c6d088156d0694c6d069146ce42096cceb14,
  0x7172161713f0b1712f1ec712b9bd711d1f27111c1f71112f07110be8710126170f210870dfa1f70da18670da0e070cda2170c213970be14e70a94bb70a43a4709a4c27088b45707d17b70562ea705116a7032813,
  0x73ac06173908f27377476735a88f734a88e733040c733033d733028573192927312add72bc22372b322a728d82f7286aa0727518d7256b0e724ab9d721f443721732671f994171dca2071b42e5719c16e717b3fd,
  0x76ec0ce76c1b3676c10c376c10a0767a3d9763d020762f3c97603c9a75e1bce75cca4d75c883675c495975b2a33759f2607588c567560b5674fdbe574b700e749f02d74329d973ba0ac73ba06873ae36a73ac0b4,
  0x79d62d379d289379770017909b8a78dd10b78dd0d678c8bae786d012786c1de784c8bc784c8af783fad277fb37b77c33637789c58777815077780db77761a077601d7774e1f87723b247705abd76f8be076f5225,
  0x7b2709d7b170297b1091f7b0aa887b094a97affa2b7add3557ad41157ace9177ac09077aa31907aa31367a7a9a17a76bf07a633af7a4a4547a3eb3c7a3e9b47a20bcd7a1122279e80d779dc98a79dc96779db311,
  0x7e4828d7e2e9ac7df79337d8a00d7d8a00b7d87a937d6fbbd7d2a95f7d07c317d051dd7ce107f7c8f1eb7c79c5f7c779ed7c57c477c53c607c4fbb67c32cb77c303aa7c1317e7c131447b7fc6e7b494b47b452e1,
  0x7fc6ac17f83c187f83a797f839aa7f8287c7f3f1e97f29bb27f27b2c7f25b287f2389f7f238947f183617f162907f08b7a7ef685c7ef52637ef4b227ec0ad77ea8ab37e61a2c7e592e7
]

private def fiberData20 : List ℕ := [
  0x2a4015028f1650276829025b90b025b8d601ee80001eb9c201e9adb01dd31901aa3d4017cb98016aa7c014a810013642b012988b00ce92e00bd2990071c5d0057287004c3c60023a91002043400149be0003140,
  0x53e0ca053e069050a90f050a8ed04fd98704fd8f404fd25704f2c9504a8aa30478c500445b6e0414375040fa56040e143040e12103ea3870386854038684b03173a202ec3c002d8adc02cbbbc02af06502a7b9b,
  0x7819f60767812076124e072c3230719ba806b317d06b3148069225306803700646a5a0631831061a292061889e061887606069ad060095205e03de05dc00705cf23905c833105a41b705a3a0205a01840571816,
  0x9cf3df09c718309bf10e098f023095fb100937ba9092e03b091d21708f71b3087f898087f85e087ba68085fbf50842298083581b0809b1c07fa2c207e082b07da9f007b238107a622d07920c707920850790bfe,
  0xd739af0cfa0330cddc110cdda720cdd9bb0cbda8c0c943e30c90cb40c74ad50c4d3ab0c2bc9b0c13a100c11a250bd10130b7f4760b6a9c50b4a9cb0b3faba0b170780a1e01e0a01c0f09f30b609f016f09f00d4,
  0xfcf4980fc1a060fa7bf30fa6c8d0f8ca6a0f821dc0f813f00f77b680f673600f55a280f248730f238c00f121fe0ed301d0ecea360e58c190e51b860e37a960e31aaf0e0c9550e0c8fb0df29fa0d73c080d73a7f,
  0x11819da115ab90114e43c11350a81135087110ec3f10ab4791089c94108923e107a194107a1041061444105ec47105a3a410452b4103abbe1030cb5101cc4d101cb361012b88100643d0ffe4000ff722c0fe62a2,
  0x139c8ce139b4c3137a9f31362a88134b052134b043133ac03133ab4d130638312fc29a12e186f12cfb6a12a3022127a3bb124eb211211906120520c11e6a1411c9b2b11c68cc11b98a211b98751190c221183028,
  0x1579a4d15460ae15212da151da5b14f30a614c31cd14c1485147a3ee146b4c2146708a1462b321439a3314343e61427213141d354141997c140b4b113ebb5b13e334913e31a513de8bf13de89013c08fc13bc242,
  0x18e014218e00e918901dd188f3b4187103a185f3051843b67183fc4f18229fc181797b17da17917b01de17a922f1780ae3177eb80175223d1722c9016d6b1116d4c3016d0b7716b935815ce08e158e46d157a215,
  0x1b2e8fd1b1a4991b028391adab8c1abf20e1ab946f1ab537c1a9e3e21a92c051a92b4e1a92a7e1a82c8f1a5c25e1a29c0e19fd34b19f5bc719ec18019baa2619924bf196d1f91912aeb1910a5018f189c18f0480,
  0x1d8ab1e1d68b991d38cbb1d1cc5f1d0cb1b1d0ac091cfe2b91ce00b41ce00611cd929b1c973d11c251951c2515c1c1ec841bb38b91bb38711bb2b091bad87c1b684131b682711b681b91b651a21b414a91b2e958,
  0x203608420299ec2024be5201bb841fc59c31fbe4291f96a111f95b301f661721f5933b1f591b51f58a8a1f551d21f31c8e1ed3ad81eb7a381eb2a551ea3b891dc633c1dc61b41dc0a0f1db782e1db0c2f1d96c6b,
  0x2220433221789d220e931220e8f622080c121f83bf21f2a9f21e093c21cc9d32191b5c218d21f216049221433e72134232211eb69210d9f820eb0ba20d20c620d208920a2b1f209b115209a4ae205f94d204d207,
  0x24664712421b5023fd81c23ee16223ee0f123d29c723c23d523afa9323984aa238b45b2389a4c2361aa7235f0ab235f06c2341082234107a23359d722f033322db8bc22db8af229ac5c226db1422640052247af5,
  0x276629e273e4492706cb626e3c8326d62c32639c4c260ac932604b9225bebd225bd86025511732551154254b49d25438642542c1625429a6253fc40250d9a02505371250524a24be37324b784924a12e8248da8f,
  0x2a6a2482a5d3a62a589282a4eb792a28a6429f5b1d29e4ae129cf254298643e29789df296e10c295bbcb292c81a28e20b228d0a30287cabe286bc412869461283cac9282089b27f020127ebb7d27d30d827d1bb0,
  0x2c291222bfe1912bef16d2bef0cf2be2acf2bdd8bd2bdd8722b72c1a2b694a82b690e32b42a602b3618c2b04c812ad542a2ad31572ad30fe2abd0f32ab7c042ab7b4c2ab7a802ab6c212ab10992ab10622a6a999,
  0x2e61a852e5f2122e13bda2e11ba02e0fc522e0c36b2de5a902dda0ef2dcd1e02dc49172d8a87b2d7047d2d6514e2d2a4a02d1f9132d1f8ec2ced3e42ce1a972c790532c790472c3c1602c3b48c2c2f3292c29147,
  0x309982f3065c65306235f30362d2300d2c1300a17e300a1442fcb1db2fc0a582fa70032f862c72f723e92f67afa2f434282efb16e2ef2b622eb71cc2e9900f2e9900a2e9614b2e961102e87c2e2e61c0c2e61b3d,
  0x33a30cb33a306d33912493385a29337e129334b2b7332702a32e40de32db03f3277afb32534bd324f307323c47a3207ab831b1c9a3169b22315ec9c31559e93135886313587931071a430f08e230cba0330b6c74,
  0x362d06735e3b2e35d6aec35d22fe35c346335c28be354d397353c9ff3533b35351cad6351c39e34f2b8a349999b349992b34740d33472497346a13334549073442af1341c4b9340094a33cc33f33b948633a7c24,
  0x3889111386eb0438512d1384a17f382a2a5382126e38211bc380a3f137d9c4337c148237a500e378d2bc3780975376da95373c22b371d8c3371d8a0371c2ef37078c836ef2d036e21ac36c5a8d3696c783667457,
  0x3aef9563acbc183acba793acb9aa3ac841f3a62b393a62a833a393eb3a2a2c03a243cf39fd38539f598b39f58f539de98e397b25c39444463902ace38d80d238bfa3438a417a38a411d389e109389e0d1389cbcd,
  0x3cf11983cbb8413cb1c893ca7ab23c9f2003c81c733c7983e3c53bb63c504143c2aa213c208963c1d2273be7c233bdca823bbc3ed3bb1a3a3b9329d3b8f36c3b559ee3b530a33b530953b5210a3b0c9c83afb301,
  0x3eb5c063eb5a7d3eb59b13eafb0d3e6d0a53e581643e341c63e118203e0c4373dcf1003dc78563dc78423db04a63da6aaa3da54ba3da44b33d8236d3d8132d3d6292f3d628f83d3c94c3d3c9143d3205b3cf5834,
  0x408b945408a024407ac54404d08f4037b1540340114034009400fb0a3fff11f3ffd11b3fe29c03fdb9f73fca9703fc821a3fab47b3f8820a3f744c13f6f3fd3f5284f3f528483f3f0f23f2f1e83ed83b93ed0cbc,
  0x42ffad442eca1842cb3ca42bac5842aaca5429d27642972f74290b9542652a842453dd420314f42030df41fb30f41c6bf241c48c54189b7a41698a141454624143a2a411a11c40f82c440d51ed409d357409421d,
  0x46619ae465998a4659967460fbef46000c945cec6645c681945bb80845a9c7f455705745570464553b1a4552959452426244bb3aa447e1cf4448a2344479c1443642d4402a0b437c163437c0f04351312433cc42,
  0x4945c0d4945b3a4945a844925a1648ee17448ee0e448d90e648af43a487a830485e91a485e8dd48238cd48193e8480cca347ecb1747aa3824782b3847829b64743b434743a6f47413004739aae468928b4661c07,
  0x4b828d74b691384b629fb4b619ce4b4eae44b3e9974b194694b043404adf8ea4ac12444aa23034a78bf94a660eb4a479964a479024a1b0da4a191e249d688d49d686a4993ae9499116a497f95149769e649693ec,
  0x4dd8c024dd89b04d8504d4d6319a4d6312c4d582bf4d4ea1c4d1280c4d0319c4cf0a434ce30924cd21f24cc49904cc49364c8a4a24c2228e4c08b0b4bf09684bf09304be71fd4bd64b04b9e87e4b9e8634b95c35,
  0x51183f650e2b7f50b894150abafc509e2095098858509884a5070c555021bc3501e95b501e9274fff22e4fd13ae4f960404f863554f7fb7e4f5b4964f53b184ef40364ee388c4ee386e4ed24154ec793b4ec78d0,
  0x546c3ce5461888540b1e153dc30e53d549e539cb7b538fb9d538e35e53693b2534f866530b46a52cf01752c82375264b34524498152449165234881520f9d55201ae051f34ab51bbbc45178a51516f15a516ac51,
  0x56c2992569e3915693093567634a56562f0564782d5641af4561e431561e006561120555dc02755c42bd559845e5579aa15531b76552e3af550dbe054dd33754d2bc954d2b5254cb3ea54ac32454a71c95489bba,
  0x58511e358401e7581f986581f8e058152b5580bc91580693557ffa6d57e126157d821e57a7c1257a7b4257a7a7557a38aa57851f1578096b5779a47576fae2574daa9570795d570792556e22ab56ca18f56ca137,
  0x5b3fa7b5b264a45b248ac5b248685b05c1d5ae61d85abdb945aa7ade5a7c8265a2941e5a0547759e33c859af90859ad48b5968b02595238b592ccac591d23f591324f58fb36458ae470588cac658811a1586bbe1,
  0x5db89775db89535d8e0555d5cbbd5d113dc5cdfba55cdc2ca5cd3a315cacc1b5ca4c4b5c579ea5c4d0d95c3b30c5bfcc565bec2ed5be9ae65bdeb415bdea745bc43d75bb29d95ba18015b9740a5b7cc4e5b46c3b,
  0x60c046760af8c460a3b8e60553166053359602147c600eac560054af5fffc6c5fd30515fbcc485fb3c275f66a455f4105c5f3bc755edcbf75ecaa655e9ca945e7590d5e59a775e24b2c5e171e55df32a45ddeab0,
  0x6327a406318cb762b42b1627a0a7627a083626f2cd625a270625a1ba623618962360f7622a926622a9036220c596209124620910561bf97861bf8e561ad8b1617a3d66161bc1615b8bb615b891613b814611f920,
  0x65beaf96592123659210165628f9655caf365232c8651196c64ffb0664fb1d464ec80d64ec80b64e804e64e804464ceb6164c844a649d1d0648e25d648719e6447bac64108ad63f0b4663dfad3639326c6356bf4,
  0x678c05d67742596737bdb6728c7267213a76715c176715a7a67159a7671583d670b3b86703425670031366f2b6566c69b2669c28166658a9665e2ff66472636637a89662a20465e98e765e283565df01865c8a46,
  0x6a1987d6a1985f6a0407f69ea45a69e22f869bf38f69bc4b869b499f6975c106975b446975a7369701d669072ad68ef35368be038688013f6823b9f67e5b9c67dbb6367b401f67aa91967aa8e167a205a678c0b3,
  0x6cdcca76cc49346c979ef6c791466c790e86c4ca6b6c469666c469326c2b9506c2b8db6b7e99d6b730596b61b786b34a866b322ee6b193206b13ad76b072a66ad31e46ad28806ac132a6aa632f6a8413e6a37b25,
  0x6f574396f103fb6f103266eba46e6ea3a196e98bfa6e80ab36e701f46e6992d6e561186e08b456e01c206df83b36deb0c26deb0a46dcbb9a6dc90376dc52df6dbca3c6d6e83c6d52a5f6d223936d1e0b86d1e0b0,
  0x71a034771a01a971763747162add715d95f70fe34870fe1a870f5ca170b9a3b7093487704c3b17045468703ebd87026c4570261b8700c3d07000b726fdd47e6fc48326fbca226f8fa9c6f78c016f78b4f6f712d9,
  0x73deacc73d12ea73b7821738f3b573701d1731336672f5ba172d424b72c6b5172c643272c198872c196972c185072c184c72b9a667287a67727793a725106b7227aac721148a71d60b571bbbff71b135671a2af6,
  0x76db07776bfc6076ab1eb76a6b5d7663cad7645bcc76423ad763d43675c31bd759b1ca754cbb7754c9a375041717500c2c74ed98574ed8dc74d889774d5c1c749e208748f13974722b6743ab6f741b9bf741ac38,
  0x7a6bcb27a429f57a342fd7a2a2787a2a1ab7a27bc279d1cbe797ec88795300478c0ae77881c537869982786991278208fa77a34c077823d3777992a77382a0771d2bb771b252771609f7716094770d0ee76efbf8,
  0x7d3bbfc7d078ff7cf38457cb68707caec9f7ca48257c95acb7c6f3c57c4e3277c37c647bfec267bfd13d7bfd0d57bfc2417bfba0d7bb809a7bb64c47b9e98d7b6282c7b4c2697ae22e57adfb087a74c0b7a74b3e,
  0x7fecb287fe99767fe991e7fb93d97f7eaf27f719617f3cb967f298747f050b77ee0a357eca9937eca95e7ebb8027e9938d7e583a37df12247de621b7d911497d6e1c47d6bb5a7d5ea20
]

private def fiberData21 : List ℕ := [
  0x32a80a0313a0203129eb02a809c0274af9025a47902539060250b12023bacf01f2bcf01a19840190c3f01854a8016c1ec015bc1f014743600b613500a1180006c1da0051086005107900443560030c7400219c5,
  0x517c0705179ae050e4350502c4804e8c2e04cd3d504a9335047a411047a272047a1bb045f47504279e004232eb03e419e03d924503d33f003a015703a00fe039ba940392a270387362036bc25035b13a032a80f,
  0x8a227008a21ba0888b2c0862b6b0840358083600c07ca222079a8c407709a1074d94a073cbd006f003706e7a5506e0cab062a3ac05f8cba05f52f605e29e305e20a305e209505682ec05449c8052e88d052e86a,
  0xac1a4e0a9733c0a971b40a932bc0a5aa600a449f30a24c2409ce30a09c085809c084a09ba23409b6b9609b28da098ac9b0986b6c097ec26097518a0975167095983809269ff090189e090187608c385c08a5aaa,
  0xcd10210cae2f30ca88ca0ca88690c9cc1a0c69c7f0c5ca5b0c19a9f0c14b6a0c0f2440bf08bb0bf08910bd4ab60bc64bd0ba92480b8042a0b7dc270b7c4430b5d8e20b449590b213590b088040ae14c20ad7aa2,
  0xea69390ea61680ea61300e72b980e5601f0e3713b0e370d00e313470e311a90e178810e0348a0deeb410deea740dde3e00ddb0840da084f0da08480d8f23a0d8dac80d73b140d5908e0d571910d2fb660d2a1ac,
  0x10d0ada1096a1a107a9d41079405107934e107927e1041ac410151750ff8bee0fc54210fc28400fc128a0fbe3df0f842e50f4a39a0f21ab00f158ae0efb1b80eddc6d0edbc040edbb4c0edba800ed017a0ed011d,
  0x13ab19313ab15e134547213263ab130fc3012e59d012cd3b512c503c12c4aea12c038212900ff123626c122d00e121e145121b9fa12199be11f809711f139711b9433119b82e11203a3111b22610f7c6f10df029,
  0x15c425115be43415b10be159a8bd159a872156e361156dbb014f4b4314f4a6f14c799814c19ad14b90a714b9083149ab1b14920c314920a01437b5d14114c413ff2e213f716013df37713ceb9e13bf01113bf009,
  0x18922c7188fb28186e99a186e92c182e1cb180fb191800052180004317fb09917fb06217dbab9178809317818a2178187517689701733bb8172eabb16fdcaf166e429164eab8160316115f1ae615e439515d0213,
  0x1ad691c1aca9d31ab5ac31ab326e1ab31bc1ab14731aa030b1a952e01a758671a608eb1a342ac1a2f8f319fb19419fb10419e89fd197dc491960006193c97b193b0311932b23191bc4c191010e18d29e618b2a1b,
  0x1dfa1f11de0b221dd18b91dd18711dc63e61dab42f1d7236d1d612e71d5737a1d052411c7c25e1c600a91c298d81c1a14e1bec99d1bc13c21ba4bf61b8518b1b850f51b582281b3aaf11b25c6b1b21bed1ae7016,
  0x1f7cc6e1f7b37c1f624a61f4135f1f142981f0f9e71efa0031ee339d1ee32ad1edb2ca1ebb9921e9e0201e9a8781e988ef1e7db531e59a301e4daa51e35ad71e349c61e2d0b61e1923d1e10bbd1e04baa1e008f2,
  0x21da0d921b291921b28e121964312182a5a2182301217636e216b25c211fad1211538e20e59832085997206904d2043ad8203c3fe203c3ad203c2192035c4520289a3201317d20131481ff43b31fde9a21fd6088,
  0x231eaed231cb172316201230aad92305a0d22f104522d4c9922d331322cca9922b7c4d22a11d9229ea58227f92e227d2cd227cb65226139b2260be22255a0c224dc97223c439223c303223c03f220930021e5030,
  0x25bbbff25883e92586c612569b34255a0ea2554bc4252bb1124e51ce24da8ac24da86824c9a2c249c13e2471b32245e31624549d5244702624029f223f310723eb3d623e198823e196923d6b792360128232a2a1,
  0x27e212527a942227a83bb27629262762903273e8802737b8a2733019270c38d26dac3b26b420e26a591a26a58dd268f9d12688017267daf7264ea1f2642981264291626308b7260fc1525d025f25c80c925bc39c,
  0x2aa901a2a81a2e2a5aa572a47a052a329492a19b3f2a0c1a029fb94229fb8e929e8a4f29d091b29a182b299e857299e846296634a29039dd28d5cb728cdb8928c73a5285323628479c32828b0f280f9c727e215d,
  0x2d5e0102d3229d2d189bd2ca6b0d2c89a9a2c74b502c742562c138b82c138b02c06a082bf8c692bcd0ce2bc81c42bbf8a12bb43202ba4bbf2ba3bda2ba1b9f2b4e0122b46a462b3944a2b103c62ae648d2ad7c0e,
  0x2f872ee2f7549f2f6f3e52f5a0152f3f06f2f090c52f08a8f2eb620b2e7e2102e720982e7205e2e42c092e1d2d02e0a3b62dd3ba12dc7be42da62d22da4a902d9910b2d990d62d7fc5c2d7b2422d69a1d2d64c5f,
  0x319227831921ab318b42b3189c173189a7a31899a73172b83315313c311e1d2311c468311740d311733a311728431149113109b093108c9230a91d830a80a830a808730942d53092c3c3038aff301cca4301b005,
  0x33d30f133a992333a990133990aa336a866333b0bc333b0af332249d3312b5e32fd90c32f2b0232d788232d787a32b241332b227132b21b9329f9153288a89325e331322fa8d321a1e83204403320434d31e5329,
  0x3611b7835d88e335a3a35359ec863581c7835693dd35678b2355d45035470f9352abf13514176351411e350594f35058df34d39f634bb16634bb13234631cd344d4a5344a00d344a00b33f888b33e721733d3162,
  0x3897a91388fc5938720cc386244137ec95a37b436437b0c5637b0494379db813796bf93793bcd3788a69373589d36df03536d9be836b9ba736b6beb367f2ba367cb33367b3ba366ca32365aa543635b543612b37,
  0x3b1340c3b1333d3b132853aaf3b93aa0ac13a98cb13a82bea3a764763a5c2d63a44b8739fe49c39ebc9839e3b3839e39b639e247039bf9d639631c2390001838f603338de94038ddc8938bf98f38bf9373899ba6,
  0x3da68593d9cc463d4ea4a3d1c2fe3cf587c3ce0b6f3cd403b3cc33303ca58a53c6cac03c5dab73c440143c43bfc3c422593c3a0d33c18a403c0723b3be5a963bca9463bca8e83b93c0f3b924a73b1e1503b1e0db,
  0x406d12d406a18d40460074044aef40369f0402224740204b64006c323ff2a653fc9a673fb34843f8516e3f7b2383f209563f0e3393f0e2833f00a613ee7a7b3eaf97f3e7282a3e1b37d3e19acc3e191523da72a7,
  0x43b21f443a989a43a3cc343244ae42e2aa4427a07b424cc3e4214b3b42149b542054a141f992941ed93d41ed8d541ebb8f418ca4b418580141579ee413e82f413310841243214123b0640e5aa0408a963408a8f0,
  0x45cb0d145c4c77455e18e454fb5a451747b45011dc44f0ad444da47e44a5a9344793c5446687d446685f4465c184465a7944659aa445ea09443990f44398ed44169cc43fc80243eb1fc43eaa9743e199c43bd3c3,
  0x486fa2f485748b4844ba048391904839136481ca9548153054800173480015447e5bcb47e52bd47dc29e477889b473e0004704af046e61df46d492046d1a3346adafa468f81e468201b465f45a464296a45cb109,
  0x4aacbc74a9ca9c4a9c14d4a774be4a4c3554a31a154a0038649b2b2449a82c5497540249751b0497187f495fc8f4955adc493e44e4918adb48edaab48d1baf48ccc0b48ccb3e48ca9cf48b4a2b48b33a948aca2d,
  0x4ddf0614dc7b904d3abd24d2737b4cf00324cbd3b24c7e2774c6aaf44c4c98c4c153634bd28a64bcf2244bccb914b6b0504b6b04c4b633674b580604b4f49e4b08b1d4b04b4b4af84ac4acb3ec4ac1c014ac1b4f,
  0x4f6424d4f6243a4f4f8b54f4ca394f333844f0d0274f0599b4f0592b4f008414eb10ad4eaabe34e68ae14e583884e4fca24e4bc964e371f54e2044b4e1b4b34e162b14e151714e114874df2b744deebfb4ddf0b4,
  0x520c29b5201c0051f193451d6a11519897851988e55157218514d187514d0f4513302c510c03e508c14b508c11050842235080c0a50493e750052044fcb96d4fcb8cf4fbe8fc4fa3bc84f8fcad4f864234f69b04,
  0x5546abe552f4665515cb454fba6454aa9de54a9074547a288546b45d545ea5d542e85b540a82d53f240653f227d53f21b1536b3fa534c9ca5301ac652b02bf52ab94152919ef526345152379e552328535232847,
  0x5787972577d995577d95c5777c42572db0c5726c9a56f826d56f342056c3a1e56a732a569831c567c034564d825563b471562a91f55d716f55d70d455d512455d510555d241655d21a655ae3685595c57557a0ba,
  0x5a1119f5a0e1585a0e0fd5a001bf59ec1e959ddc8c59dc0d759d12e959d024359571f859541f758f590a58af9fb5895458587e428587dae4585b212581d3a4581c38c57e5c1e57e508c57e506e57c9a0a57c7c44,
  0x5bd8bf45bd24b85bab95b5bab9275ba42925ba03ef5b77b5b5b711a45b588965b414085b4127f5b411af5b3bb725b3b0b15b34acb5b1b2b35ad52295a729005a56caa5a513b45a451385a410555a35b1e5a27c6c,
  0x5f033d95ef34535ee7c6a5ed9b185eb70395eaac7c5e903695e633d45e36b2e5e0dc655dfbb0e5ddf43d5d9b3755d7a4475d50b155d273be5d22a3c5d1f1e25cf1c375cf03765cb08e75c218365c0513f5bfd3f8,
  0x61fc83a61b141d614ebe16140c62610a30860f49db60d048260bbc4f60a1b46609020f608835c6072bd860163ce600c2075ffe12f5ffe0f85ff29865ff28e05febb265f778de5f71c2d5f5087e5f508635f082ae,
  0x63cd9ea63c38fa63b3a4c63afa7663acc546387cb0636a3f363512b56326c8e630fa03630db2d62fb8c662fb88962af41062af34462af27362a00ab62a006c624e3b1623689262324916224b4962249a561fe824,
  0x67754906763bcc6758af8674983d6729310671dadd669739366948bf6694890665e3fd65e0c7a65bd2ce65ac8c265ac8a465a815565a80fb65a0b7f6520452651a0e664bd48864bb823644f3516436268642f360,
  0x6a140e46a0d3c069ffbc969ff18569ff0dc69efa8169cc82869b42fd69b1cbc699431f699120669843d36920b07691408f68a3c63688d1f9687998968798f7687705a68432d3683d0c7683d08568012006790c93,
  0x6bc7c196b7fc126b7fb426b7fa756b6cc646b591966b591026b541c16b130546b1304b6b009186aef2206ac93a86a9a2666a9292a6a903926a5910d6a529476a529226a4fc806a4a0086a322146a18b456a14174,
  0x6f190cd6f174386efd9b76ef7c1b6ee4afb6ec2ac96e6a9b36e65b706dec9c96db33576dae45b6cb688a6ca73806c938d26c6fa536c528646c502506c4f0b36c4f05d6c46ca96c3ebae6c034956bf722a6bdc2e8,
  0x71fb39471ea2f571ae286719b0497181c14716cab2716581d7149b1a71043bc71031e170f1a6b70e209f70e209470a84c070a6b407088440702c1b26fe9a496fe2afc6fc28226faac7d6f7d16b6f2894c6f28914,
  0x75803dc752119975002e374fe1fe74d5bf774bca2174bb3f57468a8c73d8b8573d03de73bd23773bccc1735407073399657335bc1730f9ed72a2a8772a0b99728e16c726515f724f179723f17e723f144723e851,
  0x7900bd778e38ee78a441c7893aa3788b86578854857841a1c7826a167801a5277fc2f277aab5277758c1776797c77273b776b42af76a3c8376961c0768e917767ea63766eb717625481760e8c875d626a75be06b,
  0x7b16c677b13c2c7b019647affba27ad52b47a8c9137a8c8ec7a77c557a4ecbb7a2bc607a0c84e7a0c8447a0b01c7a039e479fd15179dd4b979ca4b579b223e799b1d779838c0795718279571127943aa679194b2,
  0x7e20a3f7e0a0737e042c27e03a257dec8567dec8427da54a37d95a827d6aca07cfdb257ce62317cdab277c8e3487c8e1a87c8c3db7c843ca7c7dbf27c62cbf7c491437c491217bef32b7b91ade7b5d1337b27b2f,
  0x7fc728e7fa62a97f9baa87f8fadf7f7e38b7f7c2627f6245e7f60b367f5c3737f49a8b7f4637e7f29a7c7ed30777ec50cb7ec506d7e91bd17e741777e741537e470137e2d9317e2d8f6
]

private def fiberData22 : List ℕ := [
  0x27aaf8021aaa00217ab201bc8e7019c03c0193bab0183417018327a01831a7018188f01773ca01502ae01309e3011c1f900e937e00c50400096c9e007246f005fa6b003590900358d1003199b003192b0010bc3,
  0x4183250408aea03ec1d503e443203d50f303d025003bb20e03a83d3039fc970381c9103799700362ad70334b75032a483031798703178f4031541e02d122602c10a202c107502c083d02bc14602bc0e802b38a9,
  0x6564ad06492ac064582f06109bf05e2a2e05d5b1e057296c05698570569846055bbaf0556a52055290e054694d0533bc4052ebc20515bfb050a9d704ceae604adae80487c1904642a80462a9e042c882042c87a,
  0x8b710008a0bbf0885074083cc7108240b90824071080d2ed07ef2bf07ae015073a43a073089c07269ca0722227071440c071433d07142850710bd8070037706b394e06abc1606ab9a606a9b080695a49066647e,
  0xb3ea0d0b35a620b18a890ad5c340a8eae20a8632c0a7d3950a6c94f0a6c8df0a53a5b0a4501609ef00609d3bcf09c51fc097ec560956b02095040b095033e0938ad5091cbd9091b2da090ec5c08ee35108c5128,
  0xd6cb360d323760cd821f0cba2580c9eaca0c979dc0c813e80c6f16b0c57c390c462b40c3426c0c1eb540bd743c0bd6cb10bcb8d90bc24080bc227f0bc21af0bbeab80bb80fc0baab920b9c3e00b87a9b0b4204d,
  0x111e118110e0a3110e095110613c1092b2f1071833104bbce1046972100bc480fe3b6f0f8ea210f279f40f021b80efa36c0ef49850ef48dc0ef22950e94a220dfd2990df34820def9330ddac4e0dd697f0d7837d,
  0x13ac2361398828136f0aa13613a2134838d1333afd12f683912e315112bf472127e14b127e11012280bb12280911188aa911822ba117f807117ac4b1176c661172c2011698551165ca2116283b1160802112d32a,
  0x1650be2164ba3e1649437162445016218c8161c119161c0e116181e515ff9be15ea1ff15c8ae01556bdb150f99914f48b714af19314af15e1482c68147d9f014638861463879144ac2c143518413ff3a713ae43d,
  0x18a43f618a0a67189b4bb187ba201879a45185fa0518509e6184a02a182849d18090301801ae917ddb7b1793b0e178ec141789387175a10b175a0d61746a2f173bb8117392d816d7c0116d7b4f1680c0a1655bb9,
  0x1bf23181be946c1bde3621bb22571ba6a981ba51261ba51031b4cad01b45cae1af90141a9d9381a7919d1a6b2ab1a5a3961a52abe1a24ad219dbbd219b235d1997ba51970380193cc8d191325918cbc0018c39fb,
  0x1e948251e754a51e6d1451e463971e419e01e1a09a1e082d61df49f21d8d1961d8d1021d540c61d540891d2a4311cfcaf01cfc4801cea1b21cbab321c9eac01c719e71c63c7f1c5bbc01c510011c211071c0f12a,
  0x2028b2420223132015447201240720121ae1ff2c5d1fea2a21f634921f623cd1f3b9ee1f36b471f369a91f2100d1f2100b1f1b4431f1288c1f1286e1f079db1ee9b821ee23101edb1c61eb11401ea1cab1e954a3,
  0x2353c96234196f23418d42340464233e0a6232eae722ed4a022a630d22a2a7622770ca22770692260a092254a8b2248ae121e0b462156235214ac5f211f22821059c420f7b6a20d482420cac89209ec69209b81e,
  0x24f4c0224f49b024ca8fa24c3bdf247628e244c98c244811c244137c242d479242923924190a5241901a23f541023f534423f527323d805623d804223b4c7523aa11a23aa0dd239a339239a283235c27b23568ad,
  0x29a0444293933829391b628b7959289c4ac2845229283d9a127d9152278b8bd278b872274342926fa3aa26868e32665386262a4b525da2d325caa3f25c4a5525bb3eb257b4b2257abb8256c1f7252694225268e9,
  0x2bcf0702bc12f72b95bba2b813342b72adb2b261942b261042b2393e2ad6c622aac02b2a710202a6ca822a5021e2a483302a384452a169f62a1216129ec42329e4a5329d484129d029729bccc229ba39829a735a,
  0x2dd242b2dad3de2da0b652d9b2cc2d909e82d86c9a2d6596a2d5808b2d3709b2d2bcbe2d1dc882d1942e2ce3aaa2ca99802c7a4422c5b97e2c5b9442c548372c50b432c50a6f2c4d8192c2a3fc2be62eb2be2268,
  0x3102b6830d72fe30822df3054b3730454993029c512fba37f2faf4842fa23fa2f7d3892f7c4222f4a93b2f4a8d02f1400f2f1400a2f073642eea48b2ee5a882ec4b672e9e4362e862012e028652de29292dd4237,
  0x33d5998338f01333162c33315a3c33069603304c2532dd44f32d9bf0329aa1c328d2913276cc33255050325504c324a231323034932301a53212188321216931d83dc31c345731871903187136314147631052f2,
  0x3650453362349535fc18935fc0f735f1b0c3561ac134ff38534f2c8f34f1a1134e43c734dd3b034b903834a4363349ba03349245a348fbc8348321634643a83460215345d3dd345532d343425e342c358340c264,
  0x388f40f38638ee384cae4384734838471a837f71ad37d30b537b41fe37931f337910b3379105d375cb2937562b1374db6b372d33f372824d371a09d370039136ee42a36ea40636ea27d36ea1b13666a33365b826,
  0x3bee81c3b9bbec3b908543b9084b3b564273b2b2083b0cbd73aeab353ab12b53aa31553aa30fb3a81c783a38a5c3a3707f3a19b503a03c7d39452f1391a30b391820c38fe09f38fe09438f088038dabf938d6a23,
  0x3ea79973ea6abd3e913723e862653e510c53e318113e318093df18c13df14413de512d3d6a3f33d311bd3d2e90c3d249393d0294a3cf50ab3cf506c3ce429c3cdf8993cdf8623cc02bc3c6b1cf3c39bf23c2ebee,
  0x412612740cc0cb40cc06d40ac86040a8ba940a8adc40a891740864aa4085bfd405012e3fc69a23fc38883fa3aa43fa3a6e3fa39bc3f90b2b3f5b0b43f5b0613f48b1f3f12be33f068e63f01c2d3ec708e3eae359,
  0x432915043290db431182142eab8b42e219242dfb6942bf9c942bf1d2427d200426a9d8426529f4260360425235c423c41d421b064421a0b641ef0b141dcb1a41d196241d18f14192bac417082c4130487412615b,
  0x45cf8d3458dac7456eb234549bad454396444db47a44c90d244a3b744486aa344668f2445383a444aa6a4444b01442f3a3442f19e4408a4b43c2cb843b637a43a5c74437110a4367a184344810433f1da433dca1,
  0x487c13448738be4839c404832191482dcc0480dace4804a5d47e7a4147c411147a3a3b4790a1b478fb5e47773ed474e3bb47250c94719b0446e9c1c46d598d46ad2cb4689c7b46773d6466f90d463e143463e121,
  0x4b2785e4af8a774aca9d64ac10344aa10c24aa10a44a543be4a50b944a2db004a282f549be19c49a082d496ca30496b0b8496b0b0495228f492e46149124bf49000a8490008748dfafa489b31448873664880498,
  0x4d4e88d4d4e86a4d36bfe4d308934d303204cebc044cebb4c4ceba804ce41e14c954554c568da4c138cd4beb46b4be3bc54bd3bff4bb235b4b9ca4e4b952cd4b7d2ad4b693884b3e4854b382ee4b2dbf44b27898,
  0x5064b7950611d9500cc7c4fa5aec4f971b34f92b174f4531b4f101c74efe1a04ef825f4ebdc864e8fa464e7e2d94e799e44e7415a4e6a9cc4e312134e0f9cd4e0830f4dda3e14dd2add4dc03bc4da62384d51b52,
  0x538d91b5372003530394152cd88152c9a8652bacb7525d1c15256896523db6e51faa2c51e7a9a51c720251b6c7351a20bc51a20af51a195651531c55151a615121a69510a4bd50ee1ec50b04bc507cba45069906,
  0x55c1aa555c007c55bfc0e559196655919325577c9c55398de553306b552eb3355262d4551cb115506418550627955061aa54ca24c54bebd054b6be75446a9d542eaef542a34553cc32653b028c53aaa8d53a72b9,
  0x574fbbd5743c8c571d4775708cba570242f56dc17c56c93f8567489756724595672214566a85c565f17d565f1485654b07564f1ac561822455fa42855f907355f29d455ee37355d21eb55c7a7055c79ba55c6294,
  0x595521d59409715923212590d2d158f1c6a58ce80c58ab2b358a746558911d0588e0c3588e0a05864a0f5825bc65821051580581257f615f57e24b957cf44957a9877579d913579d8ec579d430578942657788e2,
  0x5cd18f05c7fc4d5c3597a5c3591d5c299ce5bacbc95b3722a5b2613a5b11c935ac98a15ac803e5ac63845ac60c75ac60855a60b9f5a2bb055a0542159f985259f984359ee98a59ee967598c219596716559570c4,
  0x5e4b2175e4abef5e4a1745e4a0e45e49cb35e222bb5e14b705dcacb45db89e95d9a8ba5d828845d7c22d5d6807b5d603535d454a45d321575d320fe5cf24a75ce2c3b5cdf1d35cdc0325cda1c85cd58ce5cd1963,
  0x60e20a760e208360c817860c80e560b5be460928d8607ea6d607482e605838f6021463600c49b5fd545b5fca1c35fc24a95fba97b5f78af35f18b215f173b25eddaf95ec72345eb5b835e792e55e5938e5e4fac8,
  0x62a8c1a625907862448bf6244890624412462441056242b12622518662250e061f13da61c4cb661af31c61ae17761ae15361aa39961a4b40618eb3c618e9b4618c176618c11e61493cc6131b9361274c4611b8c0,
  0x642d181642d1166406a0b640331d63f249f63b394c63b39146392a926372a48635ca5a635700063322436321c67630fbe6630d3d562e8b3b62e89b562e813162e80f662d000862ce30a62ca33162b296862b2930,
  0x67424a666f317966d4a56666321a66500ea6631a546610be9660d87e660d86365e844665d7bf165d3b7865c0a0465a804565a5c1265a5b4265a5a7565801f5657dc90650d86f650c0f964eb17564da1dd64542b6,
  0x69b105869b104a699a8ef69990236998a7c6985bae6970b9e693806668b39ef68a9c6d68a0c8a688ca81687e34a685bb5f684b20a681faaf681c12f681c0f867f9a9667be0226787309677a2c6677434b675a3ea,
  0x6b87c5e6b87bb76b7bc606b33ac26b27bb36b1a3d16b018cc6afa1156ad31496a67c4a6a368676a2cb8a6a2a4116a2a2726a2a1bb6a122ff6a0e9c06a0b39069ee2c969ea2a169df10869d5bc169d38eb69be4af,
  0x6e0b04e6e0b0446dfc2fc6dd822b6dbdade6db68596d7bcb06d253a66d083226ce3b066cbe9736cbe9546cad05b6c958b26c8f99a6c8f92c6c7143f6c2b41b6c274056c2734e6c2727e6c090046be02666bda355,
  0x70528fd703918e7022290701e9de6fce13d6fce0d56fc010f6fc00ed6fa581f6f963196f85a076f5bb576f214336ee516d6ee50cf6ed33166ec1bf76eb723d6eaabe56e960316e914386e6e1c26e674156e4b9f1,
  0x736aa6373524097322b15730a853730a84772f59a472e72cf72dfa4f72ddc1f72bec94723d8ac723d868720b96e71d284971b1bf5719ea1071433d471159b770f448e70ce24470b82fb707c4c1705ea067052958,
  0x76632b77661293764f32776469df7612005760782975e32c475c2c6e75bf18375bd94775bd92275b70ff75aa2f4758a03f756ec58753023a752993f748f00e7473a42743ec4c73d609e73d607673a2ba17387470,
  0x7946bb5794215d7942125792e9fd791340d791333a791328478cec3578168ae77f818b77f80f577db3a077cd2a67796c52777981b776aa87774d9357732c3e77244a876c932e76a942476a234176a2274768f225,
  0x7b8e3567b4b0177b4511f7b263617b1c2327af81f87af1af67ad1b9d7aafab07a7639c7a6f2787a6f1ab7a6ca8a7a4c84f7a4c8487a2dc137a2da717a2d9b97a1f32879cfb03798ec03798eb4d7987c817966835,
  0x7df62c57d9219f7d8c2607d792e37d690187d08a477cf636d7ce70d77cd287d7cd285f7cca1d17cc12517cb924a7c900927c8c9ed7c899e27c8808a7c0e9cb7bc218f7bc21377ba61237ba61017b96bcb7b90920,
  0x7ff99a37ff94547f973b67f719827f719127f6801d7f4339b7f22bb47f1e3717f081ea7ed72407eb70367e8c0277e5b3b17e539957e5395c7e532a77e4f85a7e3c1fa7e3139a7e08b8c
]

private def fiberData23 : List ℕ := [
  0x26b05f0265064020fc9b020ebc501d5bcb01921db018201e0165ae6015f3c1015e4a40156b01013a8c1013903a012935a00facbe00f4a2b00cdb9800be97c00973d60080385007980c005137700373240016266,
  0x58830e053ec5c051c93c04d547804bd8ef04afc3f048f238048d12f048d0f8048b3af0465c94043f35b043610d040ec6504042ca03f996303f98f003ec2bc03b52a403b11d2033010f03300ed027b245026b07d,
  0x82bc53081f45b07e68b907e687107aa06707a2218079f1970798c4607979d807892dc076f13e0768a280746a39072842507241ea06f8b0206903060689c7f062a9410628499061eacb05f71ee05f110e058a393,
  0xa549a80a101bf09fc49809fbc5109ea9c609cdc0009c0a6b09c085a09b585409b584b0995ba2097a35409513bd094f252093bb16091e93d091e8d508c616108a519d087b48f0879aa608549da0841c320831ab0,
  0xc928c20c928a40c7faa80c761740c760e40c7148e0c4c2510becc1e0b961bd0b660170b522f50b3543c0b1d0ff0b13afa0aec90b0aec8d60adcaee0acd0350ab73570ab71cd0ab70000ab015b0ab01270a54b48,
  0xec23040e96a970e891860e890e00e8484e0e848440e7517a0e7511d0e40b1c0e2e9570e2e8fe0e04bfc0de84200dcbc090d99c930d82aaf0d7936d0d529dd0d3e14d0d1b4390d1a2330cbb42d0cb7bc80c95b8a,
  0x11123ef110e30910ebb4b10d09c110c189b10658a6105cb5d1047ae11015a960ff60300fe431f0fc7bac0fb9a4b0fb6aed0fb38370f9289e0f928760f710520f710430f3a8340efe92e0ef19f70ee4b9d0ec4a0e,
  0x1383cbb13684af134b988134b969130b158130b0fd130242f12eaac912b397912b1bf81285a2e12723b4126644212399711218c101218b441218a7311f2b5f11c519511c515c1190001118b1ad11592f81136849,
  0x164428e163747d160728816070071560415155dca9155000815373f7152734915271a514f505614f504214af8f914a7be814a0ae514a03ee1463ada144e1ca1422cb21421c7b13fcaab13f13ad13ba3ba13ac81c,
  0x182d3d7181cb1d17f426917f405c17f192917aca3b17a438b17971e3178db671764468175738616f507716e7b3416e220516d995d16d992516c3374169582e1691005168826816638531663847165ec5a164f25c,
  0x1a3db891a189f11a152de1a0d3c719e2c8a19970de1983896197d0aa197cb0f1951998194aa191931a5b193137d1927376190a8bd190a87218f90131891b69186ca08186309f1863094185531b1832ac7182fb73,
  0x1c1c8e71c0c8a71c0c8831c0b3781be046d1bdc1e21bba0251ba09c81b9e2ff1b864221b761e91b5ab2b1b428c81b3db6f1b2f2e41b083151af4af11ae99391ab8a601ab09851ab08dc1a9e8cc1a66c271a51c9a,
  0x1e62a651e5f9f01de49421de48e91dd3b521db944f1db137a1da99921d80ac41d6c1c41d69bc91d4946b1d422301d292d01d1f3bf1ce5b331ccdc1a1cb694e1ca0b3c1ca09b41c95aa71c8ac6c1c5c1181c21a15,
  0x20d229220c8036206cb39206ca8320623b7203cbe3201c1c220154381fe409d1fd3a6c1fa79e81f8bb2f1f868811f7d2351ef1a471ee34311ec93f31eb89c51eb69241eb69051e8a9071e79ad41e6f2f31e66b7c,
  0x22e932922e63ea22d203322c44c422b9c1122b9a7222b99bb22b42fd22b04bc22b03e522b0183228bcab223515022350db220e44821f7c8421d242921a446021881d42169c3a214d231213e2b120d994c20d9914,
  0x259c96c259ac2b2598b81258b41f25823f2255b13b255b0d02558a902548c7624f247124871f32468b8e2460850246084c244340b244333e243c36b242640e2409207240720023e30bf23e309022f926e22f91bc,
  0x2882c5d2855bcf2853a0b27c519027c513627a5c4527859ed275a4402734a2c2700bce26fcb5126f001b26ad83c26940c72694085267582a26678d7265daf226481fe264594626458e825e034725e01a925b3382,
  0x2a6f4442a6a80f2a6a80a2a4fa1d29ef1d929e89ec29aeaae2995243298f90c29849e5296db3b296d9b52954093293f335292c3ae290a02828e934628cfc0728cf9ae28a23ff289c193289c15e28953412895274,
  0x2d2c4c32ce51ff2c70ba72c5c94b2c5c9102c55c662bfc4492bfbb7b2be60572be60462bc70bc2bc70af2b8c9d52b89a702b899ba2b73bca2b524772b0c8922afdad22af99b22acec6e2abec832aa50c32aa50a0,
  0x2fd50752fcb3f92fbeba02fbe9112fb597d2fb59482fadb592f9e0152f8b8e22f7f97e2f7f9442f26c352f20bfa2ef88fa2eda0a12ed94572ec9a0a2ec2c4d2e75af42e19c892dffc612de33e22ddd16a2da037f,
  0x3274098327405e320704131b628c31692dd315babf3158390314425d311e0883104a9930fbc6f30f4bbc30a0c59309b019306ba343048c0a302218a3022167300f4b92ff6c162ff69a62fe80b82fe80b02fd50a2,
  0x34b318134b311634af4883482b6334734733450a14345095234453b334081173406491340604f340604834041fb33dc1d033a5845337fbda337c1dc3376194337610433293d1331087432b020232ad1e632a9a2a,
  0x37c71cc37c483137bd47c37b706f37a2cba371aa0c36ae91f36843fb367f0b6364b12a3642168364213035edb103597870359341d358f2a9354523d352d03d350c03934c4a5634bd4c234b740c34b733d34b7285,
  0x3935bc4393205539288cd38ffc2338f4bed38f2c7438e931838e68b538e133838e11b638d801838bc1e03891135388e88b388c2e9387521e386836838653a5385e106383cb2c37fe4a537e6abd37db91537caca0,
  0x3bc995f3bc08293bb6bde3b9dc473b85be03b803533b801c03b8019e3b6882d3b3a12d3ac4c723a8f02b3a8d4263a843a13a6a1093a6a0d13a4d3ec3a2f42a3a20c7939f2c6a3986a5a397530039483313943151,
  0x3e451263e451033e0e2423dd3a5e3dcec523d9fa613d8c0d93d7f8223d61a953d61a8d3d618593d3da173d2718f3d271373d26c2c3d010ca3d010693cf22783cf21ab3ca11b73c204863c0cb5c3bf43803bd2224,
  0x400c9123fca0f23f87cbd3f7aba33f669a33f64b553f3caba3f3a9f23f348863f348793f2043b3f0f4b33f039993ed3ac03ecd1963ecd1023ebb89c3eb4a7b3ea4b643ea30033e9c2fb3e861333e80c343e7626a,
  0x423f392423d35e423610a42231f9421c13441e69f441e421c41bcbb141b044e41a6bdc4194c56418311b41618c9414907f414088f41393a641282ea4125aa540e5acf40cd94040b7b9a40b793a408e128400c982,
  0x44f644c44d53fe44c615a44b346444801a4447239e4460977446095344573bb444bae3441211a44120dd440333743d432543cb96f43cb8d4437729e435d9d64352b0b434821142e497f42b343e429e321424e428,
  0x476ba7647632be476111347610ec473c29b47199724718be946c891946c88e146a92f946840bb468409146698ea465bb62462face45c50d24593c034593b4d457f1c9457a94a45408d84536a5345071a04504419,
  0x4a872264a5c29f4a59b724a333d34a1ec174a1ea7a4a1e9a749e222d49c00a94975a0649700c048f04b748df97848df8e548b049d48a1bd048512c6481b23747f23b947cfc4b47c6c9e47c001047bf47e4797475,
  0x4d24c854d1daaa4d0ea4e4caa2484c9d8ab4c9d86c4c653204c602b74c398204c094a14bfc4674be539f4bbec634badc024bad9b04b763084b7583b4b63aa34b3236e4b2b3454af8a0f4ad2b834aca2644aa0b56,
  0x4f314214f13be44ed92d64ed83914eb1a224e9e1a24e7701a4e6b3434e6b26f4e6236c4e5525f4e318c44e1ca4f4e168604ddb86b4dbd1654db80144d7db404d7801f4d35aa14d2ea234d2cb8c4d261554d260fb,
  0x531d328530fa3652cf82152be1f652a2ba4522e25452281b851e614f51e60df51caa1051ca48151afc8c51a4a9a51951495173387514d2b85137c8d50bf0a550b444150a7a4d4f6f2d74f65a554f55bb24f3548b,
  0x55f780955b8af65568a87550598955058f754cd9e754c717354c715454bf02454be49c54984ae547f2465462b66545d96e53fc21653cb08053a8263538d40f538447a5383920537918c5364240535b3955345073,
  0x5826a6d5806b5057ec48757d73ab579182f577da8a577da89577d8065734a77572ab6056f533656c198756c18f456ac2df5697c965694c5556872e05679984565b93f5648884564813156480f655faa9c55f7811,
  0x5a18c055a18b4e5a18a7e5a178665a0f3f45a0a2a259b829159ada82598bc545971bd859431605939b275931ab5592c14558f9b2658f3a3a58ebc3358da8e358c229d58bec3d58b8bc058793d958632c158409e1,
  0x5c972e85c879005c752e75c6499c5c5416b5c41ae25c2bc905bf6bb05b712295b653975b59b655b593995b5883e5b2da125b262205b1098d5aff45f5afa9fd5acfc1c5acb3145a7c4c05a514955a3b3225a3104d,
  0x5e4580d5e4580b5e450265e424a35e3bc015e3bb4f5dcd3eb5daa49f5d913e65d46bf05d3f3965d351805d2d22f5d1e9c35d1589a5d12bf15d0c3b55d044305ceea985cdd4a65cce9625cce8f15cc11e45c9c812,
  0x609e370608d947608d9226063ab4605f01d6058ac5603a96d603a8cf6034480601d2c26016a495ff099f5fe5a3e5fbbaa05f7b8585f7b84a5f31aad5f0ea625ee907b5ee39f85ed6afc5ea2ca85e852f05e78a8b,
  0x634bc43631ebd462b0c1b62ad0be629c1eb627f3a8627d2bb6276458625c18e624db84623dc2e621f22161f839461e9b7161aac14619cb1e61802db617b313616ebaa614cbdf613a8e6610eab360c449260a9319,
  0x65f63e165f501665e6aec65c697b65bb3d5657a170655588e64eea58647e0da64788eb64763f56430b11641ebbe641788a63d3ac8639b40d639b33a639b284638d8ac638d868636b166636b1326363b8f636233f,
  0x6b0027c6afd11c6abb4046abb34c6abb2806a420c66a4208969f2ad569bc82c69860a86986087692db8d68a09be68941d3688a9fc687c0b7685003f6839bb867d20ba67c32fe679ac5e67923c666ed20966bda27,
  0x6e7f3426e7f2756de6b326dc3a016d71b236d6fa596d542d96d0d23f6cf044a6cdb0406c92aeb6c773d26c588ce6c45ca26c441086c1c1ce6b752f76b613b66b4bad16b3e2c36b39c186b39a796b399aa6b12991,
  0x70e7cb870e5aef70bb37e709130d708f4ac7080406708027d70801b1705a897703c3a9700bbdb6fdfb076f9ec376f8cb036f55c826f52a576f25a676f1da8f6f0eb176f039cf6eeb19b6eeb12b6e918386e7f412,
  0x73cb24c7365bc27357b587327a03730137572be3cd72b815972698f3724e975723f3cc720b47071cbcaa71bc32d71af16471a7c1371a7a7171a79b971a422571a1379719dcad71799ac7175882717587a711f9d7,
  0x75f006375da0ae75d21f5758c2ac757c123757c1017579b0a756db9b755f4a77547b3075352137522c24750db2a74d831274d02b974ca28174bd8b274ad4b474844b17483a4a747d20d7445c507443a3274108c5,
  0x785e497785cbe7784888d7848878784886a78351d177f68d377d80ad77b83dd7782bc3770c99a770c92c76bf09976bf06276a41fa769cb9c769521f763da04761e143761e12176070b3760705d75f6b0575f007e,
  0x7a5f0ee7a4e21b7a220327a108237a0fb887a079b37a068a37a068957a0485b7a0213879b3a5079ab85179a0cb6796f065796d9cb79431a179278cb792786d79140b178fccbf78da0fc78bd3f678b04c1787500e,
  0x7e2d34a7e171767e1711e7df54b07debc627dd7a447dd00b47dd00617d8f9c77d6a88c7d6a86e7d463fd7cf2b6a7ce8b0c7c6b2b67c0232e7bb1a937b772d87b248027b241ef7b241de7b2407c7b20c697b1fad3,
  0x7ff7c087ff7a7f7ff79af7fcfa3c7fb9a867fb62cc7f8da1a7f78b617f732417f5d8277f57a947f3b8047f274367f1d9df7f174b57ef6acd7ea72b27e8c1567e7631a7e5a98b7e5a8f5
]

private def fiberData24 : List ℕ := [
  0x26b36601d2bdf01d225201cf2b60176bea0162a7c013bc18013ba79013b9aa0133bfc012a39e011dbe400cc20200c510600c01e200ab4290088bf1007f327006894e005529c002bbee001746c0012152000bc91,
  0x539c1f0517ad30515c41051439305038c504e0c9e04c52c604b2355044d230043ca5803f615903e8b6703a143203601a1034e156033b37c033a2d0032a18e031e222030e19102ff07802fb20d02f8c92027a3ce,
  0x7c2cac07bec19074303307018a8070188706f598a06f596706f4be706c2448069d983068d2510687bd80687bab066d8c9062cb47062c9a90621cae061621005ff2f205ec2ac05dfb2505bab0a05779b70550093,
  0xa0144309cfa4a09a191309a18ec097d353094ac69092387d092385f092020a091830608e72fb08c685308c684708c10e60871124087110508708040851a05083ec5b0815aca0809be907fdace07ef1e507c3bec,
  0xc834610c532bf0c461490c3e87f0c3bb650c152630c0ba170bf69770bf69530be59500be58db0be58da0be58010bcdcbb0b6d97f0b481840b1d2ee0b129790b0e3310ada42b0ad50810ac84000a5a0ef0a2b81c,
  0xe7aad10e5eb340e3ba6b0e1f4030e1f34d0e033180def8ae0db7bda0d7824b0d69c930d4ccb10d4c38c0d4a8840d3fc6d0cef3d30cdc3380cdc1b60cbe2c90ca68c00c921930c9215e0c8c2a50c8a8360c853e6,
  0x110d49910d409d10b64a61099c5f106ea64106c2e4100349a0ffa8650f8a11c0f808020f71a5f0f6b9310f6b8f60f4c13d0f4c0d50ef2b540ef03ed0edd4040edd34c0edd2800eb1b5d0ea68a20ea68750e801e4,
  0x134c9a5132caec12cc47712b540812b527f12b51af12ac25d12a531012968bb12968911291b9112881a4127a0bf127a0901262ca41260c4f122780f122780a119f92d1196aa711964101196344119627311511ea,
  0x157517a157511d1575111157503f15739ee156fa921566c2c154a9f5153fb7d1522c8814e41cf148c83914763c1146e129144e8341436caf142f31c13e241213e234213e227513a62b7139a4141356352134cb49,
  0x195cbe11944a86194248c192843119170c4189a2d91892814183ba9418263ca17e1aab17df36417d3c6a17b925a1772837176e03d173fbc316f48ad16d33dd16b424516a31f91659a6915fa9d115e5bbb157d96b,
  0x1afb8fb1ae31f01ae13a01ad888d1ad886a1aafa681aabc5e1aa307e1aa30631a9d8731a9c8801a969db1a653b41a18bbd1a12c521a123971a0e22b1a042cd19ffadb19f441c19e637819718bd1971872196b81e,
  0x1e3511a1e351191e350e11e350dd1e350121e0a4971df4a381ddabde1d424371cf62811ce22281c9531f1c839941c839041c76b741c15c801c0016f1c000d41bd94251bc785c1b382b41b0c9821b0c9121afb955,
  0x20d412e20994b8208fbbf203aa2720399d61ff11151fca3d11f972eb1f7cbd61f402b11f3da2f1f2b48b1f153241efe9411ee4b791ebb90c1ead8c71ead8851e9d3291e94a2a1e8b2dd1e3a83c1e3941a1e358ea,
  0x2370c152365bf42350c5c23382d722f68d722f681f22e0c7a229c8c2229c8a42267c2322621f422554952243b4522331e721f72a221a930c2192453214d332214c36a213b2fd20f80b420f806120f143620e2006,
  0x2608a26260049625c605825c604a25c21dd25a1cb7257f88f2572bfa255fa08255c93325413db24ffc9824d8ba124c8b2b246b36c246ac60240c11b23e596e23c8bb623c2bad23a9038239916d23990cf2395a4e,
  0x28c78d928a6a132858b1a282c81d27f7b9f27e61ce27d21c427c838d27c3c2d27aa1f32793c47278ba32278a9c22764290272db8626eb1ff26df12026dbbd426dabeb269313b26930d0268d4b6267ec282659b46,
  0x2bca9782bca8e52bad2352b738112b738092b250a52b064272b0239d2af7a0c2ae48bc2ae48af2aa7be82a9da4c2a883cc2a62b512a2d8642a21b5c298d9c029622a92962203294d91f2947928294335628f42d6,
  0x2e500452e4d0412e2a1962e2a1022de49402d223c62d064422cf23c92cec3582cd92ef2ccf3812cae8eb2ca6b7f2c9e1cc2c92bfb2c86b952c6bbbc2c4790d2c1b8282c073e52bffafa2bfb17d2bfb1482bd823c,
  0x3096a9d308a990308a9363087c81303430d2fdd4682fda0b82fda0b02fc832a2fb0c9b2faf4a12f954c32f5d2622f5a3302f593e32f589602f4195a2ecc31b2ebc8162eb59702ea49f72e9301a2e5e3f82e5935b,
  0x339104d33529a2330dc8232c997c32be14632be0e8327124432694b532693a3324890b32488d6323e28a32359233235901321836e3213ca031e746331e03a7317d30f314fb5a314285b3119c6730be47130b8bc7,
  0x368189c36784b43618a3936169fd360d28b35ff0c335ff0a035f093e35eba0935d80a135c645d358ca1c358223a357ac3c353d4593521165349bc9f3495b83346e34a343b2ad341b2f5341122333f03fe33ab9cb,
  0x38971c63888b2c3847199384296a383fa8e382c32338058a7380588337faa1437bbc0637bba7d37bb9b1375fc54375eba83755ae3375587b374b47b36f38c136d4ada36c3a5e36be09936be06236b6be036b2373,
  0x3bc74b93bc6ba63b651173b62a533b5fc303b1f8ca3b1f8693af222e3ac6b6b3a174a839fe9c739a0a013998455398045639639663963932393594c393591439119ca39072a038d32b938cc0a638bbc8538aa9b8,
  0x3e2bb223dcf8de3db2c263da700c3d5b2e83d5993f3d47c903d410b13d2b9093d2b8d13d2b8493d022893cfe8703caabae3ca59423ca58e93ca2bcb3c8540c3c8533d3c852853c5338b3c3a2e93c12bc53bee236,
  0x3fd706c3fbab3f3fb841b3fa60b73f8fbba3f4299c3f41aba3f403763f3e10a3f39ca93f0948a3efa0f23eef1c53eb1b503e9003b3e86c493e7a3be3e75b773e72b843e6fa1f3e5980d3e5980b3e42a153e3b255,
  0x420744a41f98f941b695841b68fd41a9a7741a39fb4194850419484c41610b3416105d4159c224135b164131bcd40f492a40db1c140c81fc40951264095103404218140421163feb88a3fe81e03fdab573fd70ab,
  0x449f26a44834b044802a44479b624467bc244608ac44608684438a6e44389bc443021b4426013441323f440e02b43f7bfd43ca2074374c1643749a6436d87c434c81943488ce431a3a442cd41142cd27242cd1bb,
  0x4713b4847139a846e80b546af37246aa36846a8a5b46a33984673465463fc73463182046203b945f23f045d4c7245cc2f445c027b458588e456b031455da41452c96c44e8a8f44dcc2e44d394f44d38df44be0ba,
  0x49d7371499daf349539e849333f2491f3e2490380048fb2c248c93f7489cb6f489941d486f218482ea604805cbd48012af47f628247eb81747d882a47c22ed479c1cd4777ba547678884748394473c3f5473128d,
  0x4cc086b4c9633b4c961b54c5fc754c5f26d4c482504bc60274bc1c054bc1b4e4bc1a7e4b954574b8443d4b720924b698ee4b2144c4adf1da4ab7b894a8fc664a7ba984a7b9b34a3ab084a183d04a0815f4a01b2d,
  0x4ef00324ecfac54ebe3854eb6bd74ead99b4ead92b4e8f2cb4e88b2f4e839e14e77c3a4e64a964e59a2c4e4419a4e4412c4e16c334e168574e168464e0180e4d8f8a94d8d2b54d6a38a4d4b8d34d4b84e4d4b844,
  0x510990050e803050e48aa50e3a0f50934865085bb1503b3d2501c052501c04350171d74fea4624fdc9754fd6a674fb702c4fb11894fb10f74f72bb34f722ea4f700fa4f672b04f3a8544f3a84b4f3a4214f05a95,
  0x54141bd54139ed540f82353cf15153c020653afb70539e88b5398176539811e53070e752cbae1528324d5276b825269b5e5263a1d5254c74522c48751f8c2a51ef1be51b1cb3519403e514e1bf513b89b5119c50,
  0x56219dc5610bac560e4ba55e885155c3b7555b310f55b30ed55a4ac055941c8556731d55620225552a2055400245532b02551ea2d54f7c6e54f699d54e1a1154aab88546c972546147e54603af54602255459cbe,
  0x59511ef585038e5836cbc57fb24f57eaa7857ea9ab57e2b8757c248957ac41357ac27157ac1b9579a8075749bb25728a9f570fc515702c3556f113c56cc47d56a4b35568f94a568ba00567c973567c954565c961,
  0x5aed0085ae2b135ad640a5ac48c85aa8b4b5a8b8105a814075a811ae5a63a665a3140d5a3133a5a312845a2a9955a2a95c5a17a705a179ba5a0728c59fdb0059f29ac59e713559e331559d716359d70f0597a3aa,
  0x5d98a465d43a3d5d362cc5d280565d280425d171d95d0844e5cfa46f5c919fe5c6d4345c612045c6015b5c601275c58af95be94a55bc12f65bbdc585b834a25b6d4785b54c8e5b29ae65b194aa5b03b095afd19f,
  0x60d243860b401b60ac0b66055ad85ff298c5fe29345fc14835fb5ac15fa42cf5f748d25f6b9625f6b8f15eeca425ec71c35e929745e9294b5e929105e928e45e928cc5e2d2165e189715e08c9d5e050e25db4bf3,
  0x62e494d62daac762c689662bd47f628e243627030b626c340622f08c622f06e622383a621832061ed2a161dec4061b5af0618e026618615d61861256185803617d396616f17b614a2df612d44661022a360e5399,
  0x64f98f564ec89e64ec87664cd45a64cc07464c88a364c889564c3c1e64acaf764a22196465a3463ed2a663d1b0563bc85963baa9b63b310e6373c396351bd5632118663210e06320c3f630fad4630b8556308312,
  0x67573b7671b8be66e725466c2bf9669799266711886671169666a479666809f666809466588b96658871662f07766259086616b5965af040659a9ad65902936571bb06568a29653a8cb653a86d6517cc464f998b,
  0x69a639b699a3a9696918569690dc692647c690a304690a02968f83146874a5668722ae684295768428fe683fa336831a4068252b3680dbc067f39c967d096867d093067cc99767c894567b92b267b6b8067aaac3,
  0x6c9ea596c902d56c8648f6c5a18f6c5a1376c0a89a6bcfb1e6bcbcc16bb3c456b9b8976b7faf86af53196a9c4b26a74ca76a44a876a2cb436a2ca6f6a1318d69f2b2669dd99e69d208669d207969aa9f869a9afe,
  0x6eaa8486e1d8156de4cad6dd72246dc8ae26dc4a9e6dc0c8d6d903396d902836d6c2de6d608d86d55c0b6d55b3e6d3fa316d38a376d30a486d2282f6d1c3f66d1c0cd6d102f16d06c0e6cf5b6d6ce402d6cc639a,
  0x70c59f6709526c70722c4706b49c701505a6fde0e36fb64706f8ccbf6f7f0256f77a5c6f73c4d6f6e17e6f6e1446f611986f3a3b86f25c446f123616f0f0826f0f07a6f053b56eea9076ecf2656eb53016eaa84f,
  0x739bcc073974ab738aac8732d91872d138f72cc1de72ba138726a1e37266b03724e23e722c0f37213aaa720eb33720629a71bc12f71bc0f8719c3697166980715f9f17150494713fc2f70fb30e70f21df70d43ff,
  0x75c712275b1ba275a02617579291755840275581b0753a9b275289d37527ae5751f187751f0f4751020e74f5b6074eb20b74c9bdc74832127475c847428c76741fc647418bc473ed80573ec2fc73d80fc73c0307,
  0x796637b7930b7e791f409791681878e339278cf25778ac4a378a746b78584207854a997821b177814ab877f233777eb21a77af9f2775cb36771c8607703066768d390767da217679164760633c76061b475c7147,
  0x7bb0a887b8a0357b33b2e7b17a977b0cad27b092bc7ad78987ad785e7ad4c4b7abccc27a7d3217a3ba767a2686f7a1c3c87a15b117a091ec7a0793979d840179d834f79a7bd979a61d079931e67970aff796d21e,
  0x7da7a747d5f1437d5f1217d4c2e07d149d87d073637cff9eb7cee3287cdf2a87cd42bb7cca8677cca1d57cc92e77cac8ff7ca39a37c8dbef7c6f39c7c521d47c361fa7c29c3b7c0dc3e7bd402e7bd223b7bce40f,
  0x7ffe4247ffd1a07fc5b5f7fae2bd7f7337a7f43a477f24c177f24a7a7f249a77f163cf7ef99d27edbadc7eccabe7eb71e97e6e93a7e320b27dcb8c67dcb8897db5a497db08217da7b41
]

private def fiberData25 : List ℕ := [
  0x246425023d38902189d401ee1f701cea5b01b947701aa02a0180997017caa4016c8da0166bb7015d988015d9690133b7f01122a700fe9ff00c79a200c64aa00b0ab2008200200664ae005341e004a2e00038c97,
  0x5199e904f844d04f6c4304e11ec04c4c8304adb93048cc53047dc09046cb00042ca480415abe04050c503faab003df1c103d283b03bf84903accc2038421d036446f030d3e50309c6c029039c024c974024c8e4,
  0x86a326083aaf907df0f307a8a47079f47607899340778804077805b076d971076535d07638de07038ef068926106682a9065087e0650863063796c0620c6505ff3f9059c9f80576824054680e0542ba30526baa,
  0xa5ba0e0a1f1e509f823c09f61d809e6bdf09d249a09c9ab409bd44b09b595b09b5927097249b0961cc1092885609288420928360092491309248ec090f1d7090d99c090c91b08f639e08b78d908b39c30888911,
  0xc383450c352960c313ad0c0f9a30c0f18e0bf62900be108d0be106a0b8020f0b7fa990b133b60b0f41f0b0d22b0b03b6d0ae31c00ad2ba70ab582e0ab53d60aa93490aa91a50aa03e60a9e94c0a9e9140a5d490,
  0xe172640e053750df7c060df7a7d0df79b10de51f50dd12250dba9f00da04a30d9a0210d8f9d20d17c8f0d0f4310cfe3e30cf18570cf18460cbba9d0c948cc0c7f38a0c62b8c0c611870c610f40c5f3c80c3cb23,
  0xfbd8a20fbd8750f9119a0f9112c0f8f1660f8f1320f7fc020f7f9b00f712fe0f5bb2b0f5bab80f4f38e0f4da380f2eb080f0c0fa0ef99ea0ee6c8b0ee10c00eddc620ec88990ec88620ec19000e602980e54b19,
  0x12844b1127f3ed127ac3a1209b1411d9ac811ce42311b922311a5a601168bcd114d16111382bb111ca18111aa401108c9510db36c10c425e109b367107331f104d83410191380fe6a530fd5a680fc8b1a0fc6392,
  0x14973071481a57146ab5a1458288144c1fe1441405144134e144127e143c950143c8db140db7413c703813ab074139e3bc1354c4a1353b02132da7c13204a61318073130b2cf12f4a8d12c83eb12abbf612a30fc,
  0x171a13c16d410a169214b16921101687036165f287165e35b163e43d1637325161e42215fe23315ba9e3159436a1555908154bca0153884f1538848151f3a6151e89d14e929c14e70ad14b7b3814b79b614a50a9,
  0x197fbb1194523418f82ff18dd87d18dd85f18c68ac18c686818bfa50187d36b185d328183517818350e51823b46181dbe017e7b0917cfbcb1794afa1750496174ebba1749af5174197d17419481726c0717269ae,
  0x1cb7ae91ca516b1c858c31c858a01c5e9791c5c3e11c530c41c4f3391c4f2831c1ba8b1c063d31bb1aac1b93c411b5ac681ab93e21ab8b241ab724e1a619b71a3990e1a0fae719f693519eabe719b0c0119b0b4f,
  0x1ecf4b51ea312d1e8e4111e8e2721e8e1bb1e8939b1e4e34a1e451ee1e31c2a1e0542c1df99721df625c1deb81a1d9c97e1d9c9441d8d4211d551551d550fb1d3bab61d374781d353651d3317c1d2719b1d2712b,
  0x2159906214f066214116f21410d42120c73211894121049cc20e4c7d20cd35f20bc2b920b7331208ca3b207acc0206d3f02013ada1ff4c451ff29d31fdd8261fcfae61faaac51fa1b0b1f7e0811f39c571efd2ba,
  0x244392223c221123aca9723941ad2393b302380301237d42e2378bff230921622fbab522dfa3a22952ef2282801227ca652270a12221f931221f8f62207be921be80021ba3c621ac865218fa91217b1d6216c83e,
  0x269141c26791fa264426a263abf326382aa2620ac025f590725e40f225b314d255407825522c92535a8125270312524952251d30e251192924f40b824f40b024a384024a0159248b962248b8f1246a23d2443947,
  0x2932843291a30c28eb2a6287516e2868c1928669f62862cab27ff99f27e803927d9a4227be8ab27be86c2780a2a2761b972721a8e27202ca271e451270f28c26d412a26cb45226c389826c385e26b145026ab208,
  0x2bb78582bb784a2bb2c262b333962aafc3c2aaa2622a949192a948e12a4c3c72a4944e2a262272a0fc6a2a0d1fd29e1bd529ca293298d139297e2202957355294f8aa29460c72946085293d924293d9052932852,
  0x2e0526d2dd81422dd80e92dd6ca22d59a522d158962ce403a2cc1ad42cbb3b52cb7ba12cb311a2cb30dd2c94a012c93b472c939a92c814162c811a62c688d32c3c8352c0324a2bf0a942bde0bf2bde0902bc2499,
  0x2f891a72f7fc1d2f5a42d2f59ad52f4f2fd2f3b3372f3691f2f3491c2f0db4b2ef21ed2ef119d2ed43dd2ed214e2ebea412eaf3562eaf24d2e91abc2e761bf2e5c2102e434122e433422e432752e3a0be2e271c9,
  0x3134403313434d312e9fc312cacb31033bf308fc473075b9d3074cb6306cc46304e29a302f982302f912302885a300b418300b279300b1aa30093c230059152fc61c62fbdb402fafbd72fa84742f894172f8927a,
  0x3357cbf332e1de332a9be331248e32cb1db32a838632a147b3282380327810d32698ba32263f2322549f320fad9320982c31fbc48319c16d319c0cf31991e6316db7b313e341313e2743135413313527131351b9,
  0x355438535408ae34a321c348f841348f10f348f0ed346297a346291d34488843439329342521f3419c39341823234122a0341038234071a433f1b5c33d81c433a1c803393282338b28f33781703375ca9336d311,
  0x374ecbc3740ba83734829372600f372600a370341436d946936d1a7b36d0b7e36af1d93667c5a365613336329c836319e1362b42b362937636233ae360ca70360c9ba35ff36635fdacc35c389c35b04a8356a0ff,
  0x39e699139be118399e163399e0f0398ec89397419239133ec390b0b6390abb938ee99438ee90438e62bd38d3bfe38cb0d238c236f38ac151387c88f386fc44386d17b380aa4437e429b37be4b837aa3343750928,
  0x3c6dc383c3c1563be44613bbfac73b654c43b4808e3b214ad3b17a763ae980d3ae980b3ae4c6d3ac62a23ac58173ac22ad3a8603d3a7d35e3a5d94a3a5a88b3a55adc3a302463a20bc33a1db533a150ca3a15069,
  0x3e99ad03e7909a3e55a0c3e5239a3df000c3de44563d739963d739023d721ce3d672033d63c353d5b9833d570b73d5426c3d50ab73d314873cea48d3cd898d3ccea153cc2a543cc19173c90b053c86aaf3c7186f,
  0x410589340e401640d837740c548c40c281540bdb7a40bc09b40af3cc4071ac4406096a4056333403f98c402b3f4400615840060fd3fe28b53fb0b8f3f650333f3c0553f2e22c3f0f2353ef61cb3ec5a023eb382d,
  0x42d000342ac4a74268b5742601ef4255a6e42559bc4252a5942521734252154423d33542308b94230871422a8ea4222a094219c59420eab141e0c2041dac0f41cc22d41ca4b941b14b2417fae5412247c410bae2,
  0x44b0b614480820445a39f445290b44528d644488884442845443431c4432c2f44163c94413491440c175440530343ff2d143d689e43d687643a1ba243a0c86439baee438b867434197f4300a1a42f738142e2c70,
  0x47b6af747a020647951e2478b181478b1164752993475295e4729c33471c41b46ed18646ed0e046c92fb469db52464e13f4646add460226345ffa1345c3a3f4561bc4451db624509a4944fd25144c881b44b7010,
  0x4bf28324bc799e4b58b874af10234a4247f4a2fcb04a220cd4a2025549fa9e749c8aae49b78304999bea4969864495295f4923145490731648f43d4489f2ce4882bd248552df485424f48389d048319dd48101f3,
  0x4e38ac14e17a374dec8284dd28e34d75bee4d631844d3c3c54d2cae44d0f4644cf5bca4cefa784cef9ab4ce5bab4cc58184cc11264cc11034cbb3db4cb6ba94c67aa54c2cb734c1887f4c0b3914c0332e4bf58e2,
  0x50b49f150a64665075bb4505c8b4505c8615029b7c4ff21c54fc51984f960a84f960874f4bb0a4ef29d54ebca284ebaa2f4eb7b3b4eb79b54eb58924e97a8a4e883204e87c3b4e65ba54e6101d4e548824e5487a,
  0x536933c53691b4536647e5337a9f5331cb352d8bf55296a66526aa04525bbfc525b2075249bbb524298952428f7522502f51f497651f491e51ee1cf51c0c0c51c0b3d51c0a8551a298551a28dc510ac6050babc0,
  0x56ccb0f55ff2d755fc93d55fc8d555ae0c9558537855741cd556a9f4553ec4c5509c7954e038b54df33254de48454a545854a18bd54a187254370a75437083542b9b3541d388540b46b540716453e7b5053cab72,
  0x590912f59090f858ba1df5892850589284c588f45b58492f858434a4582d3da582042958112245805adb57c645e57c38b357c385d57ba25657aa90c576f1bd5757a005754ab35751c105751b445751a735713bfd,
  0x5ace26b5acc1da5aca8375abacbe5aba24c5aaeb0d5aaa0b25a8c1905a8c1365a5cb945a52a055a1029559dfc2459be2f359a003c59873b8596a2395947afc5913c635913c5d59138865913879590d923590d901,
  0x5d84b1b5d149e45d0db065d0732f5cd1b835cca3125cb1ad65c7fc005c6d21b5c472c25c43b185c413d15c25ae15bfa88a5bf1a9e5beaa455be73cf5bce3435bce26f5b2dabf5b162175b160805ae015a5ad586b,
  0x603b07760168bb60168915fcbaa35fadb155f9db905f833d05f812de5f4a81f5f48b175f260ce5f24c675f1a9205f008975ec9bbe5ea49a05e570075e32cc35e2a2f25df48535df48475dcbca15dca84d5d91cba,
  0x63cb23e632cc9d630b957630b8fe6307977630795362c0b04622d40e6226c426224c9c621ab7d620640d620633a62062846183bef6170cbb60c43f860b50eb60af35960aa19560aa15c609198f609193760730a6,
  0x6609a2665f78e765e240865e227f65e21af65d4b8d65d140b65d133e659c02b655eb69653bb70651a3ce650ea43650d81c65001c264b81eb648641a646ba0b645f36e643c9e06436b27642aaab63fb94363fb921,
  0x69f7a0d69cd1b869c42306969c2869653dc69433a4693193b69318d068e0c5468d201268c0277688baa1682302268069f2679e860679d219674e027674745567160f966ec1ca66c58a5666b8516658a1e6619221,
  0x6c69c5c6c3432a6c0bbd96bfa2296bf6c756bdaac36bc08cb6bc086d6b67ad36b673b06b5f9b26b2fc886ad78e66ab9b3f6ab7c346a9818b6a980f56a94bbd6a882eb6a641ac6a599096a598d16a490c86a020b1,
  0x6e9a2676e813636e382d26e183e86e0c3f16de93b26dd60bc6dd60af6dc095d6dc09256d89b956d768d76d424046d4234c6d422806d398546d3984b6d374bd6d1fa5d6d0203f6cd3c496ca843f6c91a0a6c81070,
  0x724425872033c171f0a9271bd313719c999716889f7168894713facd711d3af710b98070f7b5870d0b1e708db68707c9406ffeb996ff83216ff1b366fc692e6fab4726f8b0c16f89aa86f144816f0e3716ef5aec,
  0x74f00c274f00a474df825749aae87437cb47434427741348273dea3173d647173d0c9473b924b73ab3fb739c46e739c32d735fc5f735638472fe14f72fe0df72fd48a72fb3b372f0c3e72df80672bea69729bb10,
  0x7728cac77169a1770547a76aec30769107c768598a7685967767daea76304a57618b6475f685c75f414975e70a175d2b1d75c2be4759649e7576cb7756016875601307554bd87552bde754e04e754e04474fac93,
  0x79e93fa79d1ac679283ac78da43678be44f78a80137896289786cc0a786a4af784ec92781e08c781e06e78083a077cd35177bc805778f2e3777fb48777f9a87769af4775d286775c8a3775c895774c81e774a25f,
  0x7cf2b797cf14987ce01e87cc79dc7cac8197c9032c7c4f2f07c3ac857c2b4327beba2e7be51467be50e87bd8a367bb68147b709f97af44407ae8af67ab72147a93b547a902d87a5b93a7a1c4377a05b987a05059,
  0x7fc13227f5d1c77f48bf77f3e13e7f010ee7ef72227ed08d87ec21657ebc8c67ebc8897ead07b7e9d1fb7e5825a7e368117e368097dc81d17dc54157dac2f17d768087d53aed7d07160
]

private def fiberData26 : List ℕ := [
  0x2791be026c31d025720602482a3024026402368b6022aa330217a95020cab401f842101b6290016e4c3016dc2501464320134a67012aa4a011224600ed9f000862ae00602f8002ea3c002d1a4001d373000fc63,
  0x5bc1cf05af47a059f08805869fb054db0d04fc3d704f93cd04f220f04eb0ba04c716404c28b404c286104bc92a04b71970443486041f025040336303bb13103bb0f6036bc3e03628d7033144202ecb8f02db45e,
  0x8d044808b90fa08b7a81089a2b6083910908390d10821c110821a7208219bb07e295107df98507df8dc07b28e307a22d7079d29d0739c4e06eabe106c008b0665aa8065780f065780a0609a6105efb6005d234b,
  0xc4f1de0c1b0990c1b0620bdf0ef0bd52680bae30c0b93cac0b5abac0b5201c0b164410b112140afb1cb0a1b3700a1396f0a138d40a020c509fb3d609dabc509b61db099986b09709c809508c9093cca60907336,
  0xeae1810eae1160eaaab80e5c3550e5a42b0e52a000e3dad50e1913f0e141d40df29f90da52290d9a1470d9a1220d961820d961120d45b940d334c00d1098e0cd21230cd21010cc93e60cc72760c992c70c65af6,
  0x11d62151182397114583a113c41d111442f10978191095a13108a36d1081bb61064b95105d00e0fe1c0a0fc69330fc32530fb812d0f7abe50f25c0f0f128b30f1285d0ef03cc0ebd0020ebb0010eb74330eb5065,
  0x145fa32142021f13ff44d13c1bab13b63a013aebd2136414f13640df1335ae513242c112fca8c12f8c9112cb15a12c798712c78f4126fc56126ba41126a854126a84b1254c7f124cc3c11feb2811fda5a11ea99e,
  0x1720106171139316ea36416b796c16a1baf169eb8416501681650130164fabd163d4a3161236c160b2d115fb33815fb1b615d015915c5cc415bcba615b21fe15b119615b1102156017214c8a4b14ac3231475c40,
  0x19ed3fe19db23419cecab19bf2d9193f0391937c1518f78bb18f789118ebc7518bf10d18b83e718a2bc3188749c1859c37181e46f181080717d3ac517d09d017ca38c17bd066176b9df17451791744bcb172389d,
  0x1bfbb921bfabc21bca4301bc1a171ba13a31b8a9a21b3e46c1b36b241b270c81b16ab71b09c731b01ba81aeea5d1ad549d1ad24681acc2fe1abd0ae1ab9b591aa9bf81a9507c1a691801a4eb891a498781a1dc4c,
  0x1e7e8921e6724e1e00ac21de24601dde4711ddb4c11dcf84e1dcf8441dba9e81d8aa9a1d8a1771d8a1531d8007f1d3490b1d348d61ced0d81ca3bf91c9c4641c979da1c824b91c5181d1c0cc041c0cb4c1c0ca80,
  0x20c8b2220af30720aea5b20a324d2092b10207fbce204ea78204e9ab20224bf200fbc0200d194200d1041fd58301fcf0bf1fcf0901f4845a1f4216b1ee8b1b1eda82f1eca30f1ebba301eb19581eb18fd1e94a3a,
  0x2396ad4239642223813ba23730402371b5a236a95b236a927232a3a22324b6e22e13162297c3a22608552207adb21d6bd921b41ed21ad1c221a2a032192b4721929a9216994b21699102164353211800c20ee224,
  0x255ec89254d26b25279f524e2aa424b5bc824ae2df24aa907247ecbe2479410247934424792732474c282471be2245f350244ec3624234ae2421b3323ff3b923e246523d349e23cebf023c3a4f239d15d239d125,
  0x279e12b2761049272b8772727b25271f492270e39f26d4ca126b9beb26adb3526a2a4926994192687458267328d266c457266baac2666b04264c3d8264ac0e26080c025c715f2594850259484c2579bdd255fb98,
  0x2990a5c2971cb32968835295ec82292423b28fd93928fa20928f32c928f30b128eeb7b28e99eb28d683e28bacb128a8be928a88be287da65283a31828272d327f28b727dd24327d990c27aba9e27a33da279e19b,
  0x2b9b3192b8f17a2b8f11d2b7e0032b7c1a32b721612b5e1b32b1332d2b089ac2aeac5c2ad13be2acb03c2ab24352aac42c2a8b1c52a7ebfd2a4cb082a47b882a0097129f410f29f40ed29e581629d6bd32993aec,
  0x2dbe8982dbe85e2da440c2da433d2da42852d7711b2d5aab32d41b202d2b38b2d0530e2cea2512caca892c9232e2c8fbf72c55c9f2c50af12c42c1f2c1b9e52bea1422bea0e92bdfcba2bc73262bb78262baaa22,
  0x2fcab7c2f8c9502f8c8db2f860a22f860752f7a2702f7a1ba2f728de2f30c882f18a922eff2502eebc812ed34312ec5bed2e891d92e7d4232e6387b2e5dc452df140b2df133e2de44b62ddd2f92dda8e22dd0c66,
  0x322e06a3213829320d160320780d320780b31f3b9631be05831be04a31a7a1a317613e313d89a313c2da313920e312949730c71d130a796d30a78cf307e82730584a93050be83021bb2301839d2ff29082fe53b7,
  0x34333e033f381433de0ab33de06c33a292933984393390a0733892a93384406338427d33841b13335b5d3331ae3332791333278ec32f6a6a32e61d732e4a5632932ff3290329325ecad325bb78323347d322e08d,
  0x36ebb9936ab2d0367d387367417f36708ce36663f3363a06436189fc35fbb3135d28d235cc98435b5bd4357cad23579a4435733413573274356297d356294834ed16534a200534801003457870344c188344c169,
  0x397bca5396944a3958c54393982e3925b7d39069dc38c008e38b99d2387f1e6387631738568a8385688737af3213796a37379541c377fa55371e22f371b966371b932370f47e36f6b8536ef8e636ee93d36ee8d5,
  0x3bebb5b3bd92423bb53f53b6d3343b360973b0eaf33b0592f3b058f83ae59c73a9736a3a92b033a8f23e3a8ea013a79ca43a662e03a64c623a3898d3a2d2043a1a37e3a1322039e6bd039ccc6d399c3b0398eabc,
  0x3e15b813df72fa3df68523df68433de3c6b3dbeae23dba3793dab8803d570233d363053d341f33cf9b7f3cd02f73caa88a3ca622b3ca33fb3c518733c4603b3c37c763c171763c1711e3c04a593bfec723bf70aa,
  0x404234f403cb71402418a4024167400bb833fcf3ee3fca9433fca9213fbf2f03fb48743f9c9563f938203f8eac33f8a9c13f31b2f3f2a0063f03b9a3f0039e3ecd0243eb11a13e5b3723e4608f3e20a213e18b1f,
  0x431a2cf430e3ae42e02b042b9815429ec69424183d423e85141f921941cb91c41c230141680a6410fafd410d00440e63bd40e2c0840e2a7f40e29af40df99940d437440859244085905405d978405d8e54042401,
  0x45d14bd45aa16345aa0f045763394576283452fb6b44e801a44dec3f44d903844b59e04495c49448b128447d36744753a44417b8e4411011441100943aec7443aabc4439a917438947b437a96a43299d843249dd,
  0x48baa2c4872b27486d1e34843c5547ad2c8475a8b2474b1494741c3d471e04546faa4046dec7046b1a7c469e40046850ff465fa69463a8814636c184636a7946369aa46339c3462d1f746274af460dbb3460d115,
  0x4b7aa1e4b70c144b38b094b2bb694aebbca4acbc6e4aae3404a973004a958d34a9093a4a8914e4a781ca4a65b5f4a284a74a20ad84a100a549fe93849b2aaa499c84d4958aa1494f20848dea1148d044f48bc26d,
  0x4ddb4264da3b1e4d6d9354d69c804d44a0c4cfb8564cfb8424cde3144ccfb064ccc0f34cacab94c91cb44c4cabe4c422944c2faca4c1f9464c1f8e84c09b8d4bf99834beccb04ba314c4ba31144b9c43b4b8dc2d,
  0x4f0a8fc4ef98b84ef98b04ef18324eeba474ede4a24ecd0594eb9be44eb023d4ea41b84e7f3914e7b49a4e7118b4e710f54e6ea4c4e6817c4e4e1f64e410214e3fad64e1c31c4de30c44de10ca4de10694ddc44b,
  0x513cae751161ad50fb44450f1a8250caaef50c031250b32ce50aac9b5009bdb5007acd4ffa1904ffa1364ff49c64fc4a6e4fc49bc4f9f4204f9c1ec4f7dae84f6b4164f6b1a64f63bc14f5c2604f50c874f46037,
  0x5493b1a54353fc541fb86541737553e3c1a53e01e953d4c1753d4a7a53d49a753cf8a353cf895539830a538b45d533e263530109c52b699f528a3ff524393451dd97551d185b51b601b51b491f51aac1e51a79bf,
  0x58758e15850a9957e913b57e90d057e09a057d5adc57d488457b992057712b2571702a56f9a9c56cec2456cc3ad56bb2f2568f20a56210a156118b9561187155c23ec55b6288559e3a5556a3f4556034855601a8,
  0x5a442775a260e75a054025a051b059fb14d59f09d359c045159abb8a599ac5b59901115943a0d593446a5923b575910c2a58e62e658c6c2e58acc1258acb4258aca7558a52ea589998c58872ee58832525875919,
  0x5cc0c8a5cb73685ca82af5c661ff5c632fc5c329625c328f15c09b805bf03155be699a5be692c5bdcb305bc34835bb08c35bb08a05ba61f85b4704f5b470485b3a8175af005c5ada48d5ac802b5ac14b75a86a8b,
  0x5efe0965eee2ad5edaa385ed3b905ec8b0b5ec84a05ec0c275eb608c5eb606e5e9f4845e84ade5e54aed5e1c3435e1c26f5e113f25e0f3465e00b2c5de3c855dd02e45dc94985d9e9925d4a3d55d19b655d1490a,
  0x61c792661c790361b0bfa61a3c9061a30f2618f3c96153b6f6127c8b61158cd600209f60020945feba105fd78335fb6bef5fb62b15f993525f8d9525f8b4615f7ac505f74a7b5f6bb115f5f1ef5f5729f5f0abb4,
  0x63d7a2663c398f63c393763a0b54639933263913c66385aba6382223634e09e634e0766314cbc6307af562f18eb62e901f627c8cc6220231620832a61fc3c761f99b761f996e61f817361f815461ee88661ee879,
  0x657ac13657aa71657a9b9655dbf6654a40d654a33a654a2846533c52652e957652e8fe65289e265231fd65212f465100c76510085650dc3464a8ae9647fbb86474a97645f92e6457bdc643881e63f335e63dea98,
  0x67f0b4967f09a567d723f67d622e67c6bbc67b2ca8677ba6267632166758478674a4c2671906066822586679409665222a664bc46663422d662d1f466060ad65ef47965d0b3c65d09b465bd06765a91bd65a2205,
  0x6a803826a759556a758fb6a673f16a58b3b6a589b56a3db516a1f25e6a0eb9b69fa29369e002c69d3b7669a226c698fa35698045f6973bd168f72cb68a28b5689c0f96871c43686b313684941b683e0ac683e068,
  0x6c7ec296c5b3b16c45c036c45b4d6c12baa6c0c48f6bdbadd6bc50346bc08576bc08466ba21866ba20e06b861b26b81cb86b6b17b6b2fafb6b122666af10536af10476ae72256ade1416add3bf6ab739c6ab521d,
  0x6f3113c6f0e1d66f099ea6ee33a76ecca186e889e16e774bb6e6a1406e5dabf6e4d8a76e4d8836e451d56e410bd6e410726e272a56e1c28f6dd8a576dc30286da78936d652c66d1abe36d158086cfda8e6ccf212,
  0x71e394a71e2810717199d715e831711a8c17110a8770f3a2770d985a70b028a70ac3de706e0ee70530cb705306d7017c596ff69986fdd9746fdd8e46fcca0b6fc09f16f7ba5f6f473566f423a96f3f1936f3f15e,
  0x748587e74858637472c537471a287417aab73c011a73c00dd73b849373b79e4739c37a739506f735b48e72e082d72b5b587295c95727e21c726eaa0725299c724a0ea7238945722e189722e0f772219e7720490e,
  0x785aacc784c9cd7809c387804a4877e19cc77bebcf77a803f77910227706a8676db99176cd84176c333776a534576998a9767833f762023975ea8c675ea88975cca54754e477754e3a1752aac075202e174db9fa,
  0x7ae09ce7ac63027aaeb667a978367a8d4077a8d1ae7a370da7a36c477a25a9b7a1ab5c7a048c27a048a479ff4b279d7ac479898127938245793534a791c361791a97e791a944791700079101f278e7bb5788d32b,
  0x7d472a77d28caa7d04cb57cfd2eb7cee0827cee07a7c761c47c3c1c97c37c8c7c0d87d7c0d85f7bf7a967bed9ee7bb51957bb515c7b940137b6921b7b58c997b25c057b25b4e7b25a7e7b09aa27af0a367ae3118,
  0x7fcb2bb7fc7bbb7fb90d97fb68187f959707f8b3627f4a09b7f424967f2f3df7f16aa67f10a027efe4947eb6c7c7eab9c07e4e3777df22917dda8bc7dda8af7dd3c677dbb2b57d8cbea
]

private def fiberData27 : List ℕ := [
  0x1f516f01f50d401f433601f0a4201ea92001ce34901ce1a501ba03901afc90018538d017639c015ba380159217013e907013a2bc0132126013210300eaaa700de9c200c6b5600b7c9a009182c008c98400373d3,
  0x48e23e048a9150475a9f046409704490380402be903ee2a003e538103d70d803b2a41038e858038e84a03798c7037988503193690316bd402e738302a4b09027bc0c027bb3d027ba85024db45020aa8a01fca7b,
  0x76693b07668d0072cc8b06e188206e187a06c12130662389063dafd06242eb05f290e05df37c05c34a105c091705bdacf05ae2d7057d1d70542367052ea3b0519a0b050f92a04fb91104df9c104c538704aba93,
  0xadec420ab298f0ab29370aaf8010a63b060a01c5c09fb2d609d99c609c034709c01a909a7bff099c480099a2cd095a23d095a2050946ae80938b820909c68090308808e5af608d8b6a084510c084337307d7b75,
  0xe07b8b0e03c300d91a070d71c730d4a2570d48b250d3c3e70d383bc0d334000cb6a140ca32c50c529d40c2c3ca0c22b190c0429d0bf04180bf02790bf01aa0bdd30c0b8292e0b7f2fc0b3f1180b3219a0b3212c,
  0xf9d4560f934490f9240e0f76a610f681380f5cae20f15a080f078810f0389a0ef11e00eeb95f0ee00150edc9e70eda0f90ec78920ead3900e8c9fa0e6d9c90e62c030e62b4d0e60c4d0e50a2a0e2118d0e10078,
  0x11b426f11788ff1177b5411779c81177800116e47e11682bd115790d1102ae71101a1a10ebc4410d22e510cf87c10bfab31090a1210909c71083bad1056ae4104e3f6103ea03103a85a1038b9d10283ae1015a6a,
  0x14f88e414cc39114c9b2a1497cc0147e88b1477af7145fbac14562971442b7a1393234136504d133700812f7ba112ed21b12e33c112ce1f31294226127633f124fc8a123f30811d146311c9c7f11b6c4111b4343,
  0x18ce0e718ca3de18b18b11798295179106f177bbdb176a190176a136172236516faaf01660906162005516172cc161324a160a28f16018bb160189115f62f515dfa4d1570029154c31415492061523b6f14f8974,
  0x1bbb8941b8b2f81b892091b879521b849cf1b5f3761b3d4711b13c551b013531afa82a1addbfe1a3683519f783c19e70c219e70a419e328819bcbd219a8a44198f4be1978451196824b193e20c18f42e118ec445,
  0x1d438f71d24a771d1cac21d10a6e1d109bc1d004101d003441d002731cfebbe1c7da491c6a38a1c543c31c45c091c39a811c368cd1c0e47a1bee08f1be6b7b1bdd9a41bd60491bc3bf91bc0a281bbc0661bbb89f,
  0x1ed13ea1ec7bfa1e9b2151e8e4151e69bcd1e5b9f01e248ea1e0f1ef1dfb2011decc6a1de91d01de61711dd187e1dd18631daead21d9a2f31d91c501d7f0501d7f04c1d778741d4abc61d4a2f41d49a911d43989,
  0x20772ba2066c6e202dac8200c12d1ff04961feea3f1fc79ee1fc143d1fbb9661fbb9321fb607f1fa69761fa691e1f913ab1f5004e1f500441f4b20d1f3b9631f3b8f01f383131f22ae91f00adc1ee834b1edf2d5,
  0x236103a233b2b922a4a8b22a398822a3969229b819229118e228f3792264c4c2253c2f21a717b2196a042191385217ac9f21734a5215c3fd20e0aad20bf1dd20a31e4209e8262094022208dc4b207c3cf2078a96,
  0x259995b2599927257735f2542a10251b32b24f74b724e83b324caa3c24ad26c249c1d8247c93d247c8d5242325223cfa3023be37023bbc32239eb59239a05c2397b17238c986238c8e0237f35d237643f236589d,
  0x281935e27ee4b027b295627a5c72278f2b2272f3f52725b6426dd1ad26ae0cc26a488d26a486a268e437268a886268a879266114226610e926462ce263ccba2609c79260999925eda2c25dc45e25dacaf25d041f,
  0x2a2100229fa8ac29fa86829f412829d090a296b8162962941295b119295b0e1291c358291c1c5291c19e290ec9e290ab0b28e19f128c83dc28ae3842857c1e284a19d283b3c9282040d282033a2820284281b4bf,
  0x2c69a652c4a3212c301452c258b92c258712c1e9f22c120fc2be791b2bbda332b922682b8e38e2b6894f2b688df2b5920f2b5680e2b3da632b322622b233a32ade19c2abfba02aa1cb12a9a22b2a75b342a554b5,
  0x2f0b29a2ef82f22eba3462ea50c42ea1bf32e9d9502e9d8db2e504b62df282d2df0b6d2dde3cb2ddd2a52d7f2502d5c9a12d5c87b2d1ac582d154c12d0393c2cccb232cbe1f82cac4272c98c842c79c482c6aa39,
  0x316a85e311ec3e31180da31141eb30cd94630cd8e830a305b3096a9e3089405308934e308927e302f8ef30044292fdc88c2fdc86e2fce1612fc28652fabc132faba712fab9b92f823242f53b3b2f539b52f1f4bc,
  0x34188d9340a45933fcb8f33763b5334b9f6332f975332b962332b8f13327b9932f8c2d32ee15a32ea864329d3d532830bf3283090323b95931cf39a31c339831be25e31a9929318bb0331853dd316abfc316a898,
  0x3667c74364ab0035e615135cd8b335cd85d35a619735a1a8d357d0843577bdf35389943538904350148135003af34fcc1a34f8cc434f43f034eb27034eb1ba349ab38349a9b63466933343ca76342690f34268ed,
  0x389d1ea389c493388e3683870c0238709b03847c8c37c2c95377dc07377d9ae3772bfb37694ad3756a60375335b373bb1b373820a3732aab37281ca37238a3372389537201a337183bf36e6ac73681afe366a419,
  0x3b538243b271343af8a473ae6bd83a9fa873a8232e3a733a23a56bba3a4b24e3a02aaa39ea0eb39d1b0139c343c396c909396c8d13967a513951b57391f22738ea0bc38ea0af38dc91338dc8ec38c596a38baaef,
  0x3e0817d3e081483dd219f3d850d73d83a2d3d420b83d420b03d183933cc0a003c824a93c7781f3c4b8113c4b8093c4521f3c0d97a3c0d91d3c0baff3bf60333bf58be3bf52b83bd929c3bbb2893b83ae63b6816b,
  0x3fd12993fb406b3fb228c3f989983f7f4b33f71b9e3f3d3c03f339683f339303f13c2a3ef34b93ec09dc3eb9c343eaf8073e8c0b43e8c0613e8a27c3e6298c3e611a23e4402e3e362a43e2f1793e1e1473e1e122,
  0x43521bf433125a432703742dac0842daa7f42da9af42d5a40421131041d6b7241cb06041ac2e341a1afa415f335415107d415105f41342b74131025412d1b8410489340f2b5540b7298406f940401bb95400eb20,
  0x45ff27a45ff1a745d831c45c18e345c033745bbc7845998a9457943a45330b74531beb451cbbd45173b2451103b44dcc8344b99ac44b63b94470a43446e48e445e2c443f417843f40e543bb0ae439e81c439e1cb,
  0x47aeb4247aea754775316475825647541e94732b524732810472f96c471f13e471ec544718a4c470f2c346f80f246d421646bf09646be4a346b710b46b70d646911da468d2114659b31463a44046231ff45ff417,
  0x4a233bb4a09bb44a083184a01adf49f7add49f6c6049cf1f7490e30248e50c648e508948e301e48cb29448bf38048b3ad0487b14b487b11048630fa48449d548331d1480b339480b28347f918547f90dc47aec12,
  0x4c65b0f4c4f01a4c3a14a4c2ca6d4c27c614bef0574bef0464bd83074b880c34b880a04b7340b4b7333e4b6f2254b610c54afe2674aef8aa4ae235c4ad3b9f4ad289c4a7c37f4a66ad94a648184a4641b4a31c24,
  0x4f85a644f2f41c4f2c4264f2bc704f184914f04a6b4ee99874ee98f44ed69a04e9cc7b4e96cab4e710a84e710874e2332f4e083714dc48364db4a374d6b1cc4d052484d0417f4cf13744cb5af94c869804c7eb8c,
  0x51ae3e051a0820519f056519f042516cbe15166070515d25b514b44a51454bd511f32950ecbd750b09d350ac23250a482b50922ea5080a1d50348f35003c694fe52d44fc63124fb54994fb29c34fa14a74fa03e5,
  0x543c2cb54198ba53ca0c953c215853c20fd5388327534a4ae532fbb8532744e531fbe352df4a452dea1952cc01252a29db5294c465285b775279465526a0a2526a07552143f85212304521204f521204851ce1c4,
  0x573f8fb57308045710c9456db428566032c55fb94d55e380d55e380b55a295755a28fe55a11c0553abd155362ac5533841552d181552d11654fa8a654e5a2354dfa2054b1b6c54b139454a5ba45468a2f5452423,
  0x5a241935a2415e5a1b43b5a1521c59fec82598c4ac5956840591d3cc58c445f58ba1e858a7c7d58809ec58759ed586db0558448035836bc5581339657ac88e57a623157a23b057879e5575f2905744485573f955,
  0x5b9b92f5b9b8f85b951955b9515c5b93a8e5b6714c5b671145b5dc365b533ce5b45c645b0c0305af8a5f5af00525af00435add17e5add1445adc32d5ac9a555abc09e5abc0765ab90e25a739b35a650b55a4bc88,
  0x5fca3b75f902ed5eec4a25edd9245edd9055ed8b665eb6c665ea6b405ea2abe5e5c4225e483d95e4695d5e469255e1203e5dffb975de311f5dd6aec5dcb8d35d7a2025d79aa25d369915cf33ef5caaba65c302de,
  0x638a034631eb6262f80ab62f806c624536e621f48f6206173620615461ebb3c61eb9b461e83c461e497261bc93f617cc39614290861359e2612a492610937e60722b4606d4c26042497603a3b16035c435fe8964,
  0x659b2e065894756580431650f823650dc8d64ffbf164ff3a964e9ab164bf2ee64ba2366484c046484b4c6484a80642113164210f6641ec7c6412a826408af163ee3aa63c106763b8cb263b049863a8c33639ccaa,
  0x6884112682e9fe681522e680811a68080dd67e39be67e13d667df24f67d2183677e99b677e92b6770b1567562a9670bc6c66fc18a66fc16766ce9e366bf45b66553da665513a663dbc265fcc6b65de2b565d0bc8,
  0x6ba19b16b542fb6b17b786b0b18b6b0b0f56ad1c476aa93866a993516a68cb86a5f17c6a5cba56a51a546a189006a0e94e69c84c369c00b26991821697636168b93e868b70b668a696568a049b68882da6884182,
  0x6dde2696dc84116dc82726dc81bb6dc381d6dbd30e6d97a466d939f96d3b2666d283f26cffb9b6ced2a36cdc0516ccb03f6cb62246c814536c2cb606c16be66c090776ba93486ba91a86ba60326ba1c066ba1a7d,
  0x708782870822d37081adb707281470701f47011b4a6f9dca66f6f0c06f272216f2229b6f0c8a16ef82586ee41396eca91c6eb9a926e52c866e483926e4500f6e4500a6e3a4386e0e1496e044216e044206e04006,
  0x726283d72498d2723a3b67235a297210b1f71f3c6f71e7a3a71c7aae71c142571c141d71c1059719625d7194311718d943718d9217171aa67150a227116b0a70e913570c90c870c49b270be47770b88277088259,
  0x7454902744520e743d16e743bc357429b22741501b7411b6b73f5332737e45a737512373751017352013733a8457332ba772eb85372eb84772e6cbb72dfc9c72c81fd72aa160729d401729d34f728a341728a274,
  0x767244f76550c17651bec7649c2b7637b5076109b775d397775d395375cb47675a6b7d75a03887580b1e75381fc752a48775272867521b28750f0e674d7c6774b42bf748e80c74774b4746a235745ea537454996,
  0x7a112af7a058547a0584b79d730d79ce0ce7967bed793eaa1789408a78863e4786dc2c783f1d9783e9de780a1e177cfca877c9880778e40a778633377651707753992774b9cd76c4bd076919f576780997678062,
  0x7bc7b637bbd02f7b9dc527b89ac97b46a5c7b3a0737b272d87b03c577af39df7aef3a87ae9c2e7ad1c5d7abe0ca7abe0697aaa9d67a81c147a75aa87a712b07a5e0cb7a5e06d7a212b67a202787a201ab7a13245,
  0x7d8d8317d80aca7d76c9d7d53ac07d3e8a77d3e8837d298057cf20bd7cf20727ce72bb7cd8bc77cd31d27cb50177c8a31d7c8521e7c848ad7c673e27c550ee7c352d17c24b307c1a09b7c0c9bd7bf8b267bcb40f,
  0x7ff4b1a7fd93f47fc1bee7fbc9ce7f8e9e67f8e1fb7f71bf77f568a57f0d2c67ed3a187ecdc627eb6c6d7e70ac17e304167e301a67e1e16d7e1e0cf7dfb0de7df94897def4a07da035a
]

private def fiberData28 : List ℕ := [
  0x3314a30330be103294100329344032927302fe14302fe121029418b02940f5028a98002333af02002d301dcb7e01cfba101b000201942c90150c40014191c013d30c00f3b1a00e900300da9d6002a2cd0022c4c,
  0x559a400558bc30547029052f4c1051b83d051732804e909b04decaa04c63ac04ba3cd04aa1f3046548304453e704363700422cb8041ab6503fd37803d81e1037dcb0036ba91036301b035ec3f0357ba803529e5,
  0x7f2067078daff07551330753bff073a2f9072433606ea46006d8915069bc17069ba7a069b9a7068a377066c3ed066b950066b8db065bb43065ba6f064fc4e064219f0632b55060f82e05fc1e705d503505701ed,
  0xa8dbd50a773140a534880a4dc0f0a0ab2709f644109ec93b09ec8d009e803109df1cf09d3a2b09cca35098d2ef0989b830982a490939c48092026e09201bc091bcc409121a309072cb08ed3eb08cc3190844435,
  0xc9da090c9acb20c93be80c923150c7b3cb0c73c1d0c71b9e0c281d10c27a3d0c0331b0be93630bdf32f0ba39920ba038f0b8a09c0b709ff0b462b00aec08c0aec06e0aea1bf0ae01b80aadcba0aa1bf80a93340,
  0xe980620e908220e76b910e6fc610e67a5e0e5e9f20e3330d0e30b730e02c090de2aa10db93870da83220d6408e0d4e9830d3f2d70d300ca0d300690d208070d14ad90cbe3900cbd86b0cb031d0caf1420caf0e9,
  0x113d3f9111f1dc10f388410cd3ef10c014110a3c43107f151101ac891010a170ffb46e0fb747b0facb340fa642e0f72bd30f6ac5e0f694680f43af10f1e33c0f1e1b40f1b16f0f1b0d40ef72f20ebeca50e98099,
  0x146918914690f7141bb8613ad8ee13a1b8c138ebcc13852dc1330074132ea1512e194612e18e812d9c2312cb8f9127b81412702241246a3a1245b791234c7c12332c111fe48211d99a1115f111115689a1147346,
  0x16f74c216d813a16ca12e169243a169003a168520f166488b164b2d1164385a15f8bfd15d8b0715d236115cf30f15a00b51560a6b150faab150b43315062ae14f48a514e9ae414e599914e4a3f1485260147a48c,
  0x19639de19453b8193146918f7ad818c21e418a89c01898ac218969901896936185c2fb1856a0e1847295183b8b6183ab2e181a4b5180c347180c1a917c313917b98371775a77175aae61721a0a171413e170dab9,
  0x1b813371b6912a1b5d4a41b51cb41b484041b4834c1b482801b3a80e1b3395b1b339271b292c31b2337c1b21bb01ae32c01acfa1c1ac44951aab2c41a95b841a3202719bcae51991bdf19778e71968993196895e,
  0x1d81b3a1d81a841d3396a1d0c4a71d043a21cf5c221cdb0661cd1c451cbc95d1cbc9251c8e01f1c8aaf61c890b11c67c8b1c48c551c451f61c3a2b11c2e96d1c2e8cf1c2e8541c2e84b1bdf28d1bc323b1b890d3,
  0x1f8fa4c1f8d25f1f8a0261f7305c1f502121f232e31ef23941ed89451ed88de1ed88cc1e92a131e920701e610c51e3a4141e1dbca1e1bc0c1e1bb3d1e1ba851e14bd11def42b1dce15f1dca0b71db4a211d81c0d,
  0x21cd8a721cd88321b1bc4219e08d219e06a217b9f7214935420fb24320b5adb20b299520b295c20773dd20643d7203e1f820028aa200105220010431ffbba01ffb8cd1fd938d1f92c071f929ae1f910b41f91061,
  0x24c1a2224b31ce24b1c9624af0ae24a8a53249a011249a009245da5c244110f24410ed242e8772406b52238ba63235b023230cc3d22eb14d22ea90d22df3c2224b99d22498ac22498682242161222f32621d74bc,
  0x264abea2643949263a129261a87d261a85f2606b1125d5a5725cf19125bea6725afc20259f33b259f1b5257b850257b84c25762bc256cb922563bfb25488d2254726125402642536a11250d0ab250d06c24d5ca8,
  0x289889328578e3281513128150f62813bb227e42a327e045027d147d279618e2787a0c27763132769c9e271f926271f90327073c526fb9cc26deace269540b269533e266d416266d1a62662b242660351264c42c,
  0x2a9239d2a870242a4c0c92a132a72a06bd62a059602a00bc029fda3429fd2be29f1c3c29e39ee29ce05529b22322999201298da1a29740bf297409029503c9294fa8f29314ac28edafd28b6a4b28b234128b2274,
  0x2d2f06f2d2ca252d1587c2ce10c62ce10892cde9c22cd329b2cc7c662c5a3202c374ae2c360962be8c8f2bc2b0b2b9ec282b912662b8a9072b8916e2b8019c2b471402b23c422abca1e2aa49622aa48f12a9b3b9,
  0x30641c83046a4830250a33025095302239c3020a9330113f02fd80302fc90342f893b62f7e9382f14bc12f0fab42f033752ee58fa2ec521b2e88c6d2de62262dadbbc2d8718a2d871672d7c0f32d68c752d35470,
  0x3334c293323a52331eb1832f107f32e9b3032cd426329341e3269a2c322791932278e132021db31fd16531cc00831a9a9f316d4343155073313a113313a0ec31243ad30f0ca93082858308284a307fa4e306638e,
  0x3595b69357f282356a82c353497c3524a9c34e84b334cd9e334942b634914be3463a2e3450c083450a7f34509af34234653414086341407934091f933ce44a33cb10b33cb0d633cb04133a18d8339110c3390ad6,
  0x381186338102af37f789837f785e37d4b8037be238379d406379d27d379d1b1379b2e13797a00374e3a5371b46b36b40a236b4075369d924369d90536790ef3651b4836519a83608c1b35d9aaa35c2a5635b7453,
  0x3ad88a13a598653a55c573a143f339febae39f72a239e33e039caa6539b6229399920b39453a63938a9a39364c3391d4973919a8a38ef2f738dc97b38d496838d493038a1a59389d37a38891d53886aa4381187e,
  0x3db5c393da608a3da38043d984793d82c5d3d5c48a3d572bd3d4cb383d4c9b63d014643cfd3e43cf01843c9540e3c854983c382fa3c24b2c3bef26d3beab0a3ba089d3b938bd3b938723b4b34a3b441bd3b08a28,
  0x4088825406f2cf406d2ed40370c13ff5c873fe636a3fe594c3fe59143fc41dd3f29c803f032413f012363ec24563ec094f3ec08df3ebd2f53eb84923e963493e961a53e5d3893e5c45c3dde4593dddb053ddcc27,
  0x433944f42eab6042c5a3942bbb97429b0fc42971d3424a321421ac7341c197641c191e41b53de41a52a841a505741a50464195ae7416c1eb4153309414a9c5414142d413942f4137364411383840e1c36409c1fc,
  0x45a40a445801fb4573aa04549c034549b4d45380b945380714533396450a840450383344c905344c904744bbbdc44bac0044ad42a449f2b84439a3c43dd9174388ab2437c91a437c8dd4356cbd4351a31433e20d,
  0x4854b0348409e2483494b483491047c7b6e47a690a473f2cc473db98473321446d545146d094746d092246afb9f467e8004666888466501d465c16c465218d463eb0646328c845ee36b45cf95245bfb6f45a40c2,
  0x4b482584b342074af035d4acd4724ac60394a993934a98b744a82b1f4a7b8804a76c844a07a1f4a013e549fd2da49bea6c498bbd2497691849653ce48ea19648ea10248e345b48de10648b1a4a4876caf4876425,
  0x4d833bb4d6c4494d593d84d413ab4d293954cf23004cc6a984c968164c88a454c813b44c769c94c739594c35a7b4c283534c123fc4c10b3f4bd0abb4bb483e4bab3f74b76bf54b68a8b4b672f04b611824b61112,
  0x50118f04ffa8bc4ffa8af4f62a4d4f57c524f082c54ef99c44ec019b4ec012b4ebe01c4eb74154eb41854eb40dc4eb0a164e99b884e7a9be4e749584e748fd4e3ec994e35b174df3bd04ddbb254dca1944dca104,
  0x533a2b7532eb5c52c984e52c984452b644d52a98d75273c19524fb6c522acb9522295a520f856520f84252043b351f1c7151e49d4515b32a513233150e6c785088a2f504b9a250451e6502020250162e85011963,
  0x55bf169559fad0559fa47559f94a558ec93555b0b255561b7552d2a555102865509a03549f0815492b395492a83548b30e5462ca054354a6542faee5418b295408b0453e8cc053e692f53e68f8538b2dd535f1ad,
  0x5870aa9583d9f1582293f57f4a3357a7c3257a6cb657a54385797c675783aa6577d333577bc865728a46571098f571093756d037156c92e256b4a7c56ad288566e0c0565614e561d01a55ef25d55d0a5155bf188,
  0x5a11cbb5a114ad59d682159cf18759cf0f459aa04959913aa59900cb599006d595031e5936b9b592c166592c132592b08f590fbda5900b5058f932358efa5a58ef38158e701e58e588258e587a58d216b58ad3be,
  0x5c4cb825c34aca5c0bb4b5bf84635bdba875bd64135bd62715bd61b95bc949b5bc48a65bbda195bb8be25bb54215b9e49f5b86b165b6bc115b6ba725b6b9bb5b681ca5b573125b3b22a5b149715a66a8e5a2c8f2,
  0x5dc20125d9fa305d930da5d8f9815d8f9165d8d3e35d8cc7f5d838285d831f55d5202f5cfdc125cfdb425cfda755cd2a105cc31865cc317e5cc31445cc30e05cc303f5cb68135cb603c5cad2ea5c6eb5e5c5d060,
  0x609b1016014c945fdd9a45fd34ab5fb946f5fb02445fa94475f97a085f5d9285f1a9e05ef2c015ef2b4f5edc3fe5ea31705ea302a5e9d85b5e9cc9c5e2f8325e084855ddcc7e5dda8975dda3ec5dc21795dc2175,
  0x634e1ea634a3c6632b8646319be962af83b62843a46272205624e3f16249a546231c1c61f52f361828b861828b06180491617ebf2617ab68613fc3761252c86113bf66112ca26103bd960ce34560ad250609b123,
  0x663829665fe90965fe8d165cc80d65cc80b65cb2fc658d198657d11f65762ad6574332652589f65258946518262649f35964992d46498b85648e2996486a7664562b3643910e6436490640ac4463a4b66635ac31,
  0x69421ac68bdbba68b49fe68a721d685f9c7685a8516818b2b67d585967c0a4f6785a55675b156670a11b67062f866eb9b366df10066cbc5466bf29d667f0206675c776673aac667217466720e466454bf6641010,
  0x6cdfb5b6cd6c1a6cc44b76ca6c626c81bf46c400e66be00c76be00856bcb4b16bb1a906b81b766b5ebb56b5cbe66b122376afba5b6abaade6a50c816a408bb6a408916a3d8eb6a221ef6a19b5f6a00c9a69e897f,
  0x6e9538b6e8e48d6e64bfa6e571b26e5549d6e4f8be6e339356e2b0926e021d26df4c026df49b06df3c186df3a796df39aa6de79cb6dd8c1f6d589736d589546d39b026d351556d350fb6d21b086d1e8ba6d078ce,
  0x713bc0a710bb6d70ce04d70c5a8970bc362708f2c670888b3708885d7071b7b7063019704e22370188d9700c9f470009f06ffe0c36ffe0a06f6e46a6f6b3ee6f462c76f373bd6ef02426ed23a76ec7b996ec3294,
  0x73158017314c7672d002d72b61c372a1281728f83672813587276458725c93d725c8d5725c278725c1ab725a4247255018724a3567233ae971f61e871b535a71962d57195a2d716389e7163876714d2ba7149297,
  0x75b6c8e75909fa757c3017575bb174ec97a74ec91d74b935774b59df74a0197748a172748532d742e1d9741faf4740b84573a50e273681c673532d27346878733d8ff732398c73159787315977731595373158e5,
  0x78392eb7832c3b782126878101a077f50c477c880677bb1087743b10771999a771992c7701b7f76de9ec76c443e76c419e76ae1d7769ba18767f2df76570a876570877628017761b12075e643075be2fe75be29e,
  0x7a519fd7a1bc7a7a19a6a79fbc4b79ed00c79dba2779d1a0679a212d79842bf797e270797e1ba794d07b793a17d793a1487938a20791aab578e301578bd36778b2bd4788e80f788e80a787d0ad7851134784a3a9,
  0x7d7cbcf7d7abb77d390ea7d08c747c964057c9634e7c9627e7c16b1c7c07a047c011c17bdd45f7bd738a7bad2927b98b9a7b8bbc87b5637d7b471d87b3b4a17b009e97adf9d07adda3e7acac6c7abc3a37a7cc46,
  0x7fb33357fb1bdb7fad1647f5713c7f529da7f199577f198fe7f1702b7f091cd7ed304f7ed30487ecf2ec7ecb0057e9d45a7e9ca8c7e832e07e273c77e203727e1b3bf7d8b2697d818a9
]

private def fiberData29 : List ℕ := [
  0x1eb0dd01b8ba701b626b0171af20170c050170b4e0170a7e01682f40162498012d09c011a32701121b701032c200cd2a900ac307008c3d2008b8fa00893130087204005d2ac004ac69000707f00060bb0006091,
  0x4ca000045813e03c82930396cc00376c180376a7903769aa0373057037304603592d7034a859032d81d031f3040315c1603159a602a50ca02a506902932f60289b6d0235b4802359a802341f701f424e01eb11a,
  0x6f690a06822fe06664af065544c063997c062abba062581c061e9c7060f353060cb680608bdc06062d4060008805f91ed05f743c05bb2f105af020058e3540583b6a057787c055205c054e35904f091904f08e1,
  0x9ccbd409920e3097e38b096c098096c05e0962ace094081b09152c509031ec08f0b7808a2bda08991d7086d39208530b60829992081bc9507d39f507ca1fc07c9bc307bd95707bd8fe07909de07773fe077424a,
  0xcfba860cfa87e0cfa8630cb08b40cb08610c9c0f30c964010c9634f0c70a340c3a4470c1625e0c0f0350bd630a0bd3c2e0bd23880b7805a0b712100b4d2460af9a770acaa0f0ac42590a1747609e43ab09d8092,
  0xf71ada0f6faef0f4a4200f46b120f3125c0eddb900ec63490ec61a50ebd0370eadc960eab20b0e958490e903640e900b20e852560dfc22c0de5b1f0dbfae70dbc43f0dba8550db24bf0d9a04f0d9a0480d53ad5,
  0x11ae4a011a40da114c98f114c93711428c311428a01137c2d110c03f10d5b0d10ac0bc10ac0af109d9c8108ab5b106e38210619b3103532d102a160100690c0ff42370fee98d0faea260fa1afa0f80a9c0f7d0b1,
  0x14cb876145c8ea1443c7b1422a5814054b713f70ff13f33f513dc90913dc8d113d983613d8c4613ca9181318a4c12e389d12cfcad12b9c2112833c91274bb812504ae123a9a2122bbed11d2b7a11cf48b11c18f2,
  0x173026216fb3e3166817816680e51656c8116549661654932164f383163c188163c1691605926160590315ddc3a15d6a471589077155a12815288521528843150d3be150b0c6150b08914f7c5914f79ac14cb89e,
  0x19b93df19a844e191aad9191841418f936218f041118f027218f01bb18db05318db04718acae61876183186c2bc1859cb3183ac92182faa6182418c1810c5718020ad17b2a381767305175e1dc1750b6617482ea,
  0x1ba683c1b8da9b1b780661b229f61b1a2a51b19b8d1b189611b0619e1ac519b1ac512b1a9b4b01a9abbd1a880ac1a880681a85b5f1a81c3e1a7bc151a6aabd1a5bb3f1a2a2ba19f911119cc0bd19cc07219c7b70,
  0x1e9d0821e9d07a1e980c21e980a41e6ab361e5148c1e351e61e1c1eb1e03aff1dbb4b61d9d1d21d7d4991d540081d3ec4a1d18b981cbaa231caca2b1c9b1cc1c2b9971c261641bf83b01bf22db1bd13711bcb3c4,
  0x224021e2212bbc21d110f21d10ed219b3ff21781ef21643212160be520e140e20d4c3520d2bbf209fc3d2085b6b206e338206e1b6205d96d205d8cf1fe2a541fa44841f463601f3f3741f308021f04ca91ed585b,
  0x24a1235249d0d3246b48a245d9392443b582410b022400a8823f215223ee00323df9a123d585623d584223b5b252375a692348c492340ca722ffbf122d130822cb30f22c8bd622ab9ce22a422022968112296809,
  0x273b85d273832927233ae271bc52270538e26e8c5f26a9a2d26858ab268586c2682c0f262f41f2629b0e262715a260903425f6bb325f348d25a517e25a5144255e44f255232f252e22f24fcb1b24e520c24df4a4,
  0x29ec2af29c5bcc29c242f299ac37298133729603d1293fc1e291390b29138d628fba2e28bf16828bf13028b4391282b1c0281bab1281694f28168df27ed3f727e895927972d32779933275e839273dbc2273b8b3,
  0x2d084742ce6b2c2cb64902caf9e12c9ba3d2c9a0802c9308e2c86a512c60ba32c5a8172c4d9982be4a1c2bca9a02bbc2942b6c9d12b289d92b093a12b03a4f2aad8732aaa19d2aa28b82aa28b02a55ae329ee365,
  0x2ff5a3e2ff38012fc10c52fb22052faac532fa6b202f90a452f3a3752f2a1722eeeac72ee73c12eb347e2ea90fc2e859312e858f62e731da2e709352e5ba8b2e443462e213762d9e1582d9e0fd2d5a1f32d41c63,
  0x32d51f232be06532b14a5328a465326e2df324ec34323a218322b9793208bec31d634131d627431c212431c210531c1bd8318ab5531019b2310180e30f3ac630d3b4a30b739b303c232303ba91302898e3008a13,
  0x35f3bfb35e1a5f35c1a8f35a2cab3595b2e358c3e135811c4351ac9d34f6c5c34a51c134952b03412097340b08133fbb9f33e7aa0339cbc7338533c33851b433682123367c54335d26a3314404331434c3314280,
  0x37c62c137c1a1937ad17737ad15337ac0be37ab82837973f837962cb3796115378eb8f37693ef373c13c37221a3370082b36f9b3136e1b8436bba4036a9984368c8e236871ee3669140363496e363495135f3c97,
  0x3a9480d3a9480b3a068c139ff94639ff8e839f436e39c32a739aa09f39aa0943983b0b3960ca8393fc2a393c0c7393c0853915a553907c7038f117d38f114838eb22838e21fa3866a6838511c937f79e437d9ac0,
  0x3d179d43cce2093ca91953ca915c3c903933c81c783c4c2083c0a8313bde4673bd99e03bcc40d3bcc33a3bcc2843bcb9713bb2b263b5a49b3b500a93b2cc063b2ca7d3b2c9b13b21c3b3b16c683b118d93a9b2ae,
  0x3f909ff3f6fa3b3f56c6c3f3fc5b3ed890d3ec9a873ec2b793ea49863ea48e03e9b8123e67baa3e66ba83e52a393e49aee3e3e1bd3e1a1553e1a0fb3e12ca13dd68a53dcf3d03dc21e93d719d03d63a4b3d3b23c,
  0x415b42241522014146214413645d410e12e410c2e44102a9640e597a40e591d40ddba440c83c040a1491409b2bf408f8a7408f883406dc7a40648ba40572d240444833ffac6a3fd6b7d3fcc1133fcc0ec3f9c3b1,
  0x437b34b4309385430632442f782942e12b742dc43842d0b6342cf1f942be9fe42a547f42930ce4216400420f3f041bfa5241b001041ae9e241a510e41913dd418fca34188006418193b41818d04175af84166018,
  0x46168244612a4245ce08f4586bd74572ae24528c5e44e6bd544d317644d311e44c24b44492c4b447b41a444a838444380f444380a4424409441a37f43fc81643dabb2439a02a439489a439101f43842fc4381b0c,
  0x4a45b304a2b2e14a2744d4a15b724a1425d49bac9f498789b4942b2a48ebaa248c8b5748b6c82488acbe48863c5487b9e7483c33b483c1b5483183047a9bb5473097b470a9c546d3b5146d2c1b46a790046538cd,
  0x4cd6bd34c71bac4c609f84c4211f4c1fcc14bf19904bf19364bd22e84bd03524b744104b743444b742734b239f44b180a14ae54bc4ad63fd4ad63cf4ac50404ac01434ac01214ab82244aa54b54a9a9344a6aa6d,
  0x4f662654f4faa34f4ab8c4f44adc4f269e84f039db4ef0a444eeb3894eb6c554e9141d4e6b2954e540b94e540714e128074de203e4dda2a44d971204d79bd94d48a3a4d4883b4d40b2b4d2e0bf4d2e0904ceaacd,
  0x520d3ce51ff12351ff10151f731d51e545151c1aab51a21df515ca6651244325120af0511c16b511b0d85119b9450f613a50aa4895057c2b503246650052604fdea5a4fdc3504fbe2024fb7b064f992814f71ab3,
  0x553226f55030a654e9c6f54da08654da07954d50255471c5654530d2544994a5434b33541836c53dba3f53d73b4538831e5350a505307af352d6b2352a9a1d529396352938f0528f82d5257a825219021521245a,
  0x581d050581d04c58148c9580242557c84ba57b82dd579d81957968235757a27573d2ad572b2ec56f1b7756d73f456cd1d656c544856873a65664b9e560493d56048d556038c855ce48555c849355b63455532343,
  0x5a121c35a11a1b59fe27b59f5bcb59ba37b5966a035940c0c5940b3d5940a8558f9b9c58d798058cf9dd58c782258b19a458a987858a73f358a1af558921cd5872249584cbdb5842b115842899584286258362be,
  0x5b8446b5b752a15b724715b6e3a05b6ba995b641415b38b805b348645b2da535b232255b091735b091545af7a675ae84245acc8155a9b2315a96caa5a8480c5a7f3975a7f2c35a52bca5a4c1875a4c0f45a3c428,
  0x5d2c2765d17c0a5cda9ea5cd5c805c7f4875c7c1745c7c0e45c6c1d85c4d95f5c290de5c1a2415c0ac615bfd2ed5bdd9895bdd8f75bd41cf5bcc82c5bcc0c45bab0705ba52895b97a6e5b979bc5b93cb15b9286f,
  0x603747c5fcca0e5fb41915f96a335f7aa9f5f4f1e35f41a8a5f3e1995f0919c5effa155eb94025eb91b05eb2b695e829855e828dc5e809425e808e95e394585de3b8a5dc03e25dbe41c5d9f0145d8fc415d7fb5a,
  0x634f4b8634f248634e2e563312176326b09630416562ee98a62ee967629e2b8626a07d626a05f62588c0623049a61e99b8619a48f618247561480b5612bbe0611ebad61158966100a5760d729760c1b67609ac43,
  0x6644013663ebc8663dc9e65b5a0765a7340659e445657aafd655c387654f9456548c64652da5b651ac0b651ab3e64d52eb64d43b764b1488647c49c64649fd63de19f63c3386639218b63920f5637eb18635fbcd,
  0x6839301682dabb68289d568190aa68179be680140768011ae67f6ac867ecc2367ceb3467cba9267b9be467a7acc67573f6673c181673c116672d08b671e96f671e8d466b58a266b587566af86066a996a6680b5e,
  0x6a4d8056a2db9d6a2924d6a1906b6a06b7c69e5b1069d542669d38e669953e6697b91769733af6966c7769281cb691e14b691e11068cf1c668950ee689181e688412d6875c036875b4d6845b00683fb14683dca2,
  0x6c6c8cb6c6c86d6c1c35c6c011bf6bf20416bef3fa6be8ae06bc521f6bb83036b9636f6b5d2116b4d8456b4cb476b4c9a96b4684d6b3d0746b2ab1c6aeab166add20d6ad3c7d6abd8b76a8aad06a7c3f26a77af9,
  0x6e952de6e893e96e884946e7a4406e5a88d6e5a86a6e43bb66e2e9756e1d3326dfe4736df08d76dea9e56de98326de04336d932306d871626d870f16d1688a6d08ac46ce80276cc64366cc4c6d6cb987b6c81a16,
  0x708f4197081c86706d8ef70620847034315703127c7021cc4700ccc370062646fddc446fd994c6fd99146fb88a36fb88956fa7ab26f943736f838546f8384b6f79ab66f6c1386f2c2636ef91086ec4cbd6ebe4b2,
  0x73bf94773bf9227391a7073919ba73450e773263bb7325200731d3a972ea2aa729f42c72880eb727a15d727a12572768ae725520a71d5ad871cba61718fc7271668517111a36710db9a70ed97070dc2ca70a8429,
  0x767414d766699676669027640a29763b15b763b12776069ad7605c7975d829875bd26c7562067755eb3575211c2750510674d0a4374cbb3974cba8374c921a7467858746784a743d439742e3fc742344273e2b96,
  0x7897417789727a78971a778712d178701fb786c93f785f4bb785828c784dc27782f2e9780d2a877ef88c77ef86e77e53b977d6ba577741f0776b3617764a9a7749328773cb17772f81a770ab227707bea76ff28d,
  0x7b243eb7b1e4507af74627ad19d37ac5cc27a7f9ca7a3f94e7a240267a20a2a79fb3a279dc84e79dc84479cf95079cf8db79c992a796fb567928af7790d3ee78fa22278e7c8e78c8b9978c698278c691278c1431,
  0x7cd3a787cd39ab7ccbad67cc316c7cb62c97cb4b957c929077c88acf7c768047c41cb97c262907c1f91c7c184607c070a87c070877bfeab47bf22b97beeb5d7bea9947bea9047baa9297ba24ac7b618cc7b4a381,
  0x7eaba217eab8337ea94137ea92717ea91b97e6f83d7e5b29d7e42bde7e242067e0abc67e054127e053427e052757dd39497db72fb7dad3e77da502f7d9b1567d9397f7d620937d4bca67d4a2b57ceabe87ce0b19,
  0x7ff10f97fe94087fe927f7fe91af7fd437e7fb792f7fb78f87f93bf97f92c6e7f8782e7f7b29e7f46a8e7f399f17f0199a7f0192c7eec83a7eeb91b7eea1937eea15e7ee2b1a7eddc30
]

private def fiberData30 : List ℕ := [
  0x441a160427c9004241b803fab4003d01cc03a2c9e03678160360a580354386035318b03530f502df3d50266a4f02614a401eb03a015ea410133486013295001328db0103493004c321003fb1a003e18d002bc78,
  0x683c83067eab5067a3a1063f3da06051f905ebaa405d321a05c34a305bd261058d92e058cc32058b3c405724620565bff051eafc04e808e04d945a049048c048c468047e96f047e8d4046ec1f046e264046528c,
  0x961227094db0b08fe4b508a694708a692208943f60893b5c087929a083b250083624007cb3ba077f000076918a0769167074a45407412b7073e9e9073c4c2071124d06f19d606dfbe806deca606cda9506aaaa5,
  0xbfa36f0bf7b3c0bf79b40b4c1d20b11b740af235d0ae89c40ae7c150ab41780ab40e50a98a9c0a749000a6cb680a6c3870a540200a2181b09f91c309f5c3f09bfb25099d2490978c080978a7f09789af0969bee,
  0xe57b490e579a50e2c2fe0db90b90db90710db44220daebd10d6539d0d301e10d220490d15a440d111860d110e00cfa23d0cab1c50ca6ac00c8390c0c5d4bf0c451c10c278960c0c41b0c083980c080ca0c08069,
  0x108e231103c4b010363f9100ea8a0fd81cd0fc13690fb23b10fad8b40fad8610f941490f648a20f648750f500ac0f500680f342de0f223230eeb3ed0edf4000edc1520ed51560e858110e858090e68c3a0e65cb1,
  0x125d3901236a04121647f11ea24c11d7cc411d226b11c821f11c4aed11b3aa911b2b7d119e2fd119da2d119ca7b11992f81188391116cb26115d4b81131c4611129a01107c4310f825310d237910c9bcd10a13e0,
  0x14b1017149d0ea149a129147d94e145031814450b814450b0143487d143485f141622414133f214120ee13ea24613b639213a8b9413a7c691389bfb135d00f135d00a132921213053a2129c177129c1531293393,
  0x1780a32173da2e1719a3716fc99e16f731416b6a8f16b09f716aeab416ae023169ec471687c4416260ff161d931161d8f6161423c159b919159b8e1157e83f14e383014da0be14d69ea14c901e14be8bb14be891,
  0x1a7b0c11a60cab1a580451a369871a368f41a350361a078d81a0725e19e0ac219c334b19c01e51975b2b1942c7e1934269190b44918fc43618e117618e111e18c997e18c99441891a3a1844437183aa9e17e38c4,
  0x1c954731c80bb71c751231c751011c678281c5614d1c3fbc61bf2b2c1baf2a71b960661b752d81b5097d1b509481b453a61ada9c01ac936e1ac7ad01ac2b3b1ac29b51abd0071ab88511ab43d81a89bf31a82cad,
  0x1f0b9881f0b9691ecd8fa1ec5b461e91bc21e473b61e414581e3bb711e3ba6a1e27c251e04a0b1ded1df1de5b811dcec0b1dceb3e1dc71611d6c4041d6c34c1d6c2801d114bc1cc70bf1cc70901cbf8b21ca48b6,
  0x22253d6221e28e220a831220606f21ff93921e199821b5a5421793e7217780e216fb1d215f38521052cc2093990209393620753392075283207221d20682cb200da191ff50a61f799851f798dc1f76b451f68c9a,
  0x252944f25261e724fc42a24d788624d78792473add245a328244d470243e10b243e0d6240e2d523fe82623ef0e723aba0e23930c823908b3239085d237315d2373125232a3582322c6b22f794522d4be3225d16b,
  0x2760af9275800826f199926ce02f26c746126ab91c26a393d26a38d52679b56265495a262ac5d2606a0825e524825deab025cec3e25ceb5225ceabc25c69d825b02f2259018f2590137258b1da257cc1d2542375,
  0x2a6ec1e2a623272a389182a140e32a012b629f21f529c005229c004329bc89c29b6b6229af2f42996a33294d968294d93028fe0ce28eba0728c98d7282da8b2821058282104a27ff9f427a58ba27988c0277ac94,
  0x2cc19a92cb789a2cb09572cb08fe2ca6a422c593c82c518cd2c4f8822c4f87a2c15c0e2be30652b8733f2b71bc72b594822b559112b518f32b3d1fc2b228532b228472b0425d2af73b52aef98c2ac5bde2ab4bdf,
  0x2ff32942fdd2252fa09ec2f8a1092f8a0d12f8838d2f854342f6b8a32f6b8952f692a12f2d9602f0b20a2eb48972e983782e830372e660242d28beb2d143312ced3a52ce591a2ce58dd2cd69d52ccb1ac2cc1b47,
  0x32251f832223e531c432a31a2a7c318d32031720a131599ce3147223313b3f7313a89b312c1fe311e15f311a31c310bb0f30f397a30f391d30df9f13085107307d91b30761a2303d0bd303d07230373ab2fff268,
  0x34c78fc34ba3b334b51703470a393457cc1341219f341136733d332933b1cc033830b7336c40a334e451332a3633325c65331e1a3331c418331c279331c1aa32f71b232ed49f32c79803280b5b32742ce32681bd,
  0x375a9753718a5c370a17f36d529736c287b36730de3661cbb363c99c361d91736183d2361526635e60d335a3ae9359e189359e0f7354a9dd35371913534818352442034faac334f32f134df43d34d116234d10f1,
  0x3b3d3af3b2b1ff3b2782b3acdb7b3a9032e3a23a8139f43fc3972aab396e3cb392a445391c03c3908448390813338f8cba38d585a38ccbca386e3c9385c93f3826c27380b06737fcac937f8a2b37deba7379d430,
  0x3d419b13d171263d171033d08bf03cce88a3cac0253ca49343c93bb93bf02af3be58393bdd1bf3bcec803bc41653bb74a53bb61823bb61123ba58cb3ba586d3b8fa823b8f96e3b862bb3b6abfe3b5482c3b4e1ed,
  0x3fb52a33f638b53f103883f0c3643f0aa3e3ef746c3ef61fa3ef4c923ee142b3ea80843e8b2bd3e2ba093db884e3db88443d9c8c63d9c8893d98b543d88b353d8008b3d693173d661633d660f03d41c063d41a7d,
  0x41b9bec41b6b51419e021419c33241850f2414acbd413ab0240f9aea40d480140bb12440bb10540972d34072a98406e9d44067b6d4066814405ac5e404f9f0404ebb840493604048252403b12a400eb973ff1b61,
  0x43b1a9b439d414438099643809024373806432f3f842f783d42de22142c944a42b6a4342a9cac429cc02429c9b0429201f4250c854247ad9423e313423abf541fc17c41f8c2c41dab9f41ca08041c390e41c02ee,
  0x46cbc9546a50bc46a50af46a092846514aa46123fd45d01f245963954542213453e396453bc2444ad833449c8ae44932b344791d344723ad4461aaa44529ee445201d440aa1043ef1cf43eec4b43df48f43be03b,
  0x49620994962062495f9064955aa04950c7b49259be48a3ae248a31ca4877c8e486448a48414a14809c5b48070f948018a547da89d47a92e847614af475a290475908d475906a473f1a4471d4ae4711b6a46ef0da,
  0x4b39a6d4b1000d4b1000b4b0614c4b061144aecc334ae109f4ae10944acb3094ab22454aa4a344a61ab24a2ec9c4a22ae34a1ab0049f182949e596449c037c49ae26c49ad9e249acb8349863b44968301496285c,
  0x4d361424d360e94d2d2ad4d2a94f4d2a8df4d248e64d1eb9a4ceb0984ceb05e4c931514c91b764c7f3a94c7cc7a4c6c19a4c6c12c4c6b4b94bdb00c4b9f3044b92bbb4b790504b7904c4b7704d4b423724b3bc8b,
  0x4fecc994fe8b1e4fd6ad24f9f02d4f840924f6db4a4f6b4c34f263994ee11e44eab4574e7a0324e5547c4e2e10a4e0b3414e0b2744db7c214db42704db41ba4da72674da31c64d4f9944d4f9044d46a914d46a88,
  0x522541951cc8c551994be5190a20516393a515a11f514b9c851419c9513fbe4512b908511e0e251188c950f041650f01a650ed20f50e120650c5bd450baa3050b437a50a3bfa50939c7508c00250642f5503db8a,
  0x55562f355501d0553f98355179de54febe954f601a54e22fb54caac654ad0ef54544815411013540803553ba3a053a40cc53560645316a2a530ac1c52b2bc55291bea528ab825274c50526d3d35247b555226855,
  0x57cbc1257cbb4257cba7557a7a175785a99570bb1b56faa9d56b74a7569f3aa569087056748d2566b1c2564c3ae563c315562f94b562f910561a1cb55ddba455a79d755a2992559040755901ae558609e5586076,
  0x5a7fa7e5a6b2e75a482f05a37c385a350eb5a0c8aa59f816a59dec1159dea7259de9bb59c919d598e33659859815985916595c1b3595328d594e8345941bbf59300d9591aab158f815558f80fb58e5c87588336b,
  0x5bce90d5bc313c5bb9ca85bb6b035bb020d5ba8b2f5b98b9c5b9438c5b8eb385b8e9b65b68c175b68a7a5b689a75b1aaa85b182fa5b16b705af50885aec82e5ae9a015a99a355a902c75a8e2ca5a7fc055a7fb4e,
  0x5e348b15e0a8775e053dc5df5b5f5dee1ad5dd53bc5dce2c85db507e5db50635da00ab5da006c5d8d2c55d8a0225d6c4795d55a865d49b735d3ca895d292295d274635cc21955cc215c5cb623b5c94a605c4cacf,
  0x61400f86128a4b6113477611235360f4a5760f2c6d60db3f460b737e60078035ff2b075f9d1205f8f4415f8924e5f513bd5f172005ec939b5ec09dc5eb49e65eafb105e6d3d95e6d3125e56b505e521eb5e362ef,
  0x635b140633b308633abd762ea46762b899762b2c55626115962589f66250bc3623d9156222a22620a0a7620a08361f02d661ebc4261d6c8d61bec1361bea7161be9b961b6c7661a5c98616488f61594a2614012f,
  0x65848a065844236548971653ec0965373e1652c9db6525c4c65201e364f8b2d64f7b4364f7a6f64b5b8b64a793e649eb8e649642f6489b656486453644b87c63da30d63bc1fb6381a62637ba02636b2ae635d2ff,
  0x67af42d6785c97677aa656767a766749a92673c1356739ae6672ecb26725ae566fb9d166beaec66b881066ad45c66a7ada66a54606645cb7664185b65d435e65cf05465cf04b65c647565b0840658726365848c3,
  0x6a7e4846a4c4566a3c23f6a132dc6a0c22669ef3be69c70a969933dd6986a5a696c2f66958464694f041693d40c693d33d693d28569132db68f5be268ee1e868da49168d507f68c73b268c5b7f687fb806836293,
  0x6e30a146d974296d909e06d428786d1646a6cd0aba6caf1ef6caa9846c8db166c893066c301726c0b2eb6bada476b962876b86ad46b6e49b6b6c3c16b5c0596b35b246af108c6af106e6ad23cc6ab935a6aa4019,
  0x70542c4704c1fd701a4b6701884f70188486ffb4a96fde96d6fde8cf6fa639e6f9610f6f960ed6f8fbf16f782516f2fb846f0e4266f02c356ef70746eedbdb6ee3aa26eb7b0e6e72b196e65a776e5a2966e4043b,
  0x7213a0c7209b0c71d8a0371b206b71a398e718822f717993b71798d071638ad715a2f77141a6e71419bc712f857712f8467110141710995b710992770fd94370fd92170c9acd70c1c89709b1b7708a16c706b3ac,
  0x74dc45274b80157467b4874679a8745f30574382b974222ac73fc81c73e0c7273dea3873c2cb373b625b737308172ee3b072e191372e18ec72b419b72b412b72a38c772a3885729f2e472659f37254b1f723a873,
  0x76d10c276d10a476ce83876c840d76c833a76c828476b02a676ae44e7661c9d76472287646b7776402117630bce7611193761115e76020057600c5f75b91a175b2c6f7546966754693275152d1750836c74df14a,
  0x799e056799e042798bb37796e3a87960179795a3ef793e401793e34f7920abf790513878d309378c84667815b667810b347809a5977db23677a6c74779da1877934287783bd07772ac1773fa05770c35976d4bcf,
  0x7bfaa1c7bec2157bda2be7bd5be67bce97b7babcb47ba1ae17b6292d7b16c0f7ae9c6e7a83c107a83b447a83a737a74ad77a748607a6ac717a4d4037a4d34d7a133a37a0b3c07a05c3179f7a5f79e301279dcb30,
  0x7e9b0877e9841a7e7583e7e5cb117e09b897e07c3c7dcea1b7dbba1e7db21d97db1a9f7da31467da30e87d9a47d7d8444d7d27b337cf2a4a7cef82a7cc722c7ca9b577ca98277c76b0a7c502557c36ab87c31459,
  0x7fec2e07fdbc407fc04887f940047f902df7f6e3227f5742e7f511737f511547f3f4967f392787f391ab7f2038f7f169587f168fd7f15ca07eff2567ecac397eab9747eab8e47e9b0a8
]

private def fiberData31 : List ℕ := [
  0x2bd16102b7ae902a0b4002630640253b660245a55023c4210217213020902d02063d901b6b9a019312e017436a013f43800f93f000f6a6000ef18700ef0f400c237400aa3eb005cacb0040440000a3890001816,
  0x5dd23905cc2c305bb447059fafa059f1e305931de058690d053443b051d2d90510b0804c79f204c421804aa8ad04378be042893a03ff29e03bbcc303a4c7a0378c5b032f20a032c15b032c12703243dc032014a,
  0x76e8b1076d390072cc89072539b06fa38d06bf2a706b00b806b00b006aa34806aa1a806a914d06a62f1069c9fa06851f9067f4be067ca14065fb790659c590652065061d93b061d8d0060db6705fe99e05e5b7f,
  0xa53a530a473100a019fc09db1ed09d7c0d09d7b3a09d7a84098a9ef09898d909804b7095738b0927392091817108b7aae08af1f6089e030087b972086da88086220d0844afc0824b51080fbd107c1a98077e360,
  0xcb195a0c9f8ab0c9f86c0c6b1550c6b0fb0c32b590c244370c20ac70c1f4ac0c030de0bf803f0ba99f30b9c07d0b9c05f0b740070b678eb0b013b70ad89c30abea660aa2c1b0a8a44e0a7bb530a643be0a61bd8,
  0xf692a90f560020f53bc80f4a4110f4a2720f4a1bb0f423760f24be60f194000ed3c3c0e9147c0e65b6b0e4e8230e39ae80e37a270e0017c0dcb3650d70be70d5ec300d4b3c00d2d35c0cfebe90ce28410cbc96b,
  0x1194432119089e1190876116c1a2113a2e71132bd41125433107b1c6106c06b105a0c7105a085103104d0ff42e20fdac810fc0b0e0fbea040fb51bd0fac9cb0f9d2560f96bd30f880560f880420f721490f6ec3a,
  0x140da2c13dca2313be3ab138ec23137ea861368aaa1363aad135ca941340939133229d132631512f51a312e54c112c38b512bb26512631841251c62123caf0121818912180f711f526811d832011d687811a7a8e,
  0x15da18f15da13715d844515ca16e15be8b315be85d155211915520e1151e996151e902151ca63151ab2a151903615121d5150281914c614c14c611414bda3c149c9b3149c2ed14991e2144c945144ab801438bde,
  0x198fb9718ea4a618df0bf18df09018683c91839ba217c22bb17ae0f3179d33f177003d174fcc41724c2c16f51e716ec0a216ec07516d19ad168d477167009c166082816352c116321bf16209e915f248215eb0d3,
  0x1b6590a1b641e61b5fadf1b5783c1b578181b4d8b21b353ee1b0813f1afd4781ae19cf1abdb291aa99601a993c61a7c3131a6dba81a629581a628fd1a4b4241a41bc71a302e019e82b219b08ee19afbf4199e4b5,
  0x1dfa0e41dee1801dda0511da22d41d2f2f71d198961d1100e1cfc8aa1cc10251cb24161cb21a61c920a91c78caa1c564931c473f31c3e1641c1a4511bea30c1bd54631bc7c5e1bbf0381ba68971b8c2441b72c48,
  0x1fb021d1fa1b6c1f814011f8134f1f6b4751f699131f698ec1f48ca71f45a0e1f4318c1f41bda1f40bc31f3b0771f2a2a61f07a021ebcc3d1e90cbf1e8f2971e8c9eb1e3ea9a1e31b001e0481d1e022bf1dfa174,
  0x222c261220545821f703421f540521f534e21f527e21899c8218380621823af20ec1f120d3be420bc3aa20baa1620b49cd209bb8f2089a01205d8c5204f973204f954204d8c2204d8a4204c43e20484841ffc37d,
  0x24a60ca24a606924901e8248411c244e99d23f645723cd23b23c900823c7a6b23b122a23aec9c23a5026239540b239533e239312a235994223598e923279c022f82e522f0b2122cda33226fb17226a2482256c98,
  0x2788304277e999272bc952715c5f26d3bea26b135f26760cb267606d266214e26619ff265b16f265b0d42651a8a25f511b25eb42025c544c25543c12538a8d2523bcf2515a1c24ee18524ee0dc24d141c24b9250,
  0x2a8411f2a6d08d2a6d06a2a670032a1a8ff29d298329aea352993c2e29770c329770a029258f9290d19a290d12c28c41a0289a988289a9692888bdf28731d7284b3332842c1e282109b281ebce280a86627c6257,
  0x2ce33072ce041a2cdfa8f2cdacae2c9746e2c68c7e2c61a072c1b3872c1b3632c1b2402c112b12be7bbc2bd2c442bceca22bccb562bba3ca2b800042b7805a2b70af62b26b862aa2af52a952c42a8ba222a88336,
  0x2f511112f3bb832f26b502f1c15d2f1c1252f12a582f008bb2f008912ee99622ee98f12e9425d2e41b062e3197f2de9bef2dce1242dce1052dcb8c62dcb8892d62ba72d5933c2d591b42d2382c2cfaca92cfa0d8,
  0x32fe1ae32ed26432d63e8324fc66323dbb0322d198321c099321c06231ddb7831872d331649c2311434630e1c9d30b919c30959d030902bd308e44f305f9f42ff9b0d2fd2a3a2fa388e2f93c562f64c352f59140,
  0x3566ac93544ade3541c72352009f35200943515adb351345c34f0c8334eb4b434cf13334839f0346103934578ea341f219341a1e133e916d33e90cf33be84933a7a2033a69e43396b7c3362b32330d9ea32fe407,
  0x381e131381e0f637e193837b3c143791209378f10c3755b1c3733bf7372fbb53728bcb37231dd36f218b36f20f536ec2ef36d63cc368dc9f368a362364abfa362a2e635f8a4e358120c3580aa8356e0a7356e083,
  0x3b1bcba3b019f73a7ec7d3a52c413a529763a5291e3a35a523a328bd3a3287239e4a4a39bb92039ac017399533839951b639391ce38fd3e338fcbb238bf2c038a3c1238a3b4238a3a75387cb1a3875837383b40e,
  0x3dfd9223dc4c963dc0c853db03b33d7f88f3cf493c3ce5b8c3cce3313ccc8553cb883b3cad27c3c9837e3c958983c9585e3c7e3843c6b0a83c6b0873c6301a3c4f8453c4ec523c429903c429363c241dc3b6b8e2,
  0x401faca401836e4014371401115740110fe400489a3ffa41d3fc52033fbd0ac3fbd0683f8525c3f7e05b3f700703f59c193f229703f08c9a3ee49263ee49033ee44743ec1c493eab3013e6bc8c3e28b273dfd947,
  0x4262c6c4249c42422b89d42204b341edaaf41c2c6a41b40cc41ab1c441a8b4541a4b7341a224141953fc418d8bc418d8af4186af44185a81417c88141754b8415d29c4143b0a40f427040f41ba40e43ae402322b,
  0x447a3814474c7b446e0c8446a1a1446421a44483a344419c543eebb843e735843b4c8b43adc31439517b43909e0437ba6d437302a433fb3042ffba942f8a7742c1c9b42ad3a4429fc4342948b6426bbe54264471,
  0x462542246162b54614a90460b19b460b12b45f923445ba31b458f4b2457432e456a822454a2b04548a0645438a64534aa244fe4b944f9a3d44d43ad44c8bf244c82d644bd42844b32e4448934744891a94484a25,
  0x487481348681c74844328481c1d6480102b47ca2a147a5893477eca5475d011475d009470136d46ec99346ec95e46d7a3e46c2b1446c1cb646a9c464691073468d1064685a5b46802f9465ab5746591ca4651c29,
  0x4b8cbcd4b8546b4b5f4864b43ab34b432c64b2ebf94ac3cad4ab91004aaf1f54a98b524a92c4d4a904994a6f1504a6f0db4a6197e4a619444a0f1be4a0eaac49d506049bfafd4966882496687a48c4bba48942ec,
  0x4d11b614cff3934cfe2b64ce60314cdd1294cc18ba4cbda454cb32e34cb2a174c933d04c5f8d74c3698e4c3480d4c3480b4c0b3964c0814b4c081104bf607b4bf54bb4bed4094bdb2ea4bd5b034bc2a434bb796c,
  0x4f5104e4f510444f4c1ac4f28b344f1e32f4f150154eda3ff4eb9b0b4eb23554ea29354e8dc654e88a4c4e1fa914e193d74df68ae4dec9fe4dda93e4d9c1954d9c15c4d65c554d5bc644d573ed4d481e54d45382,
  0x51b9b4a51b0c875190b02516a48d516208a515307f514600550e5be150de07e50de06350dc2bc50b42da50af010505390f50538ed503baa5503aa515005a874ff23a64fed37b4fcbacf4fc9cb04fafc0a4fac959,
  0x547cc7f542146d53fd9c953fb45053d5cbd53aa31f53943bd5373ad25340490531a1d252fd05452fd04b52fa90752d148a52a92b4528b2a4526a349526a1a552578e6524faf852370a3523709551e349751e33fd,
  0x5703480564ea0f5630369562fb1e560c05c560a9f8560932b560327b55f53b155cb3ec55bcad855b39d8556180c554e292553b9ec5508c7354d541854d527954d51aa54b996654b993254aa03554929435492921,
  0x5989a6a595dbf8595899f5953bdd594dbc459332285932acd58d908b58d8c3f58d11db58b6a54588aa4b582d87c57e890e57d9a95577098a5770967576c3c55766bb9574bc8f57372fe5729415571e12f571e0f8,
  0x5e954545e848a55e788fa5e46c175e46a7a5e469a75e0da115d4da465d15c045d15b4c5d15a805d029085cf3cc05c0635d5bf7c925bde8245b423255b413d55b102625a8e12d5a078585a0784a59ceca3599a26c,
  0x611bb1d610fa8260e8a1e60cb05760cb04660c2b7a5ff180f5ff180a5fec3775fe403a5fc81975fbc3125fb91d45fb7c885fa6b645fa43095fa2b355f9c1525f949b25f8e02f5f4525e5f1d83e5f1b2475f0181f,
  0x6399296636ec6f6350388633027662e104f62e104862c642562c0156629410962940d1628ac536277b3b62779b56255968625593062221a4621126761b632661a0305619f192618235a617998661798e0612329f,
  0x668d840667faf2664db18662b3e0660e460660782e65dac5a65b19da6597a8b6572934654dad0652b3956528c2d64f93c264ebab864e944a64d088c64d086e643e0da643633764252eb640d99163bc14663bc0e8,
  0x68539d168253116820408682027f68201af681532c67fca3067e605067e604c67e14af67d818167d811667d50c067d201c67c481467b8c91678a23767868a167859756715a0066ec25a66c303266a92ff669a0f2,
  0x6c12af36b7a2426b3b90b6b3b8d66afbc366ad62596ad48276ac68846abe3756a6601b6a6296a69e826969df21b699ba266978acc695f4696948141694448e68e833968e828368d611868ad092687f1d96875224,
  0x6dcc3bf6dc52dc6dbd8d26db2a386d910886d8b42a6d59b546d2bb5e6d2a2296ced1236ced1016ce83a06ce2a496cd32be6cc20126caf8cd6ca04946c8ba6e6c8b9bc6c68a2e6c65c2b6c4d2b76c4b2c86c13021,
  0x6ff13196fd5a156fcb0e36fb7a4d6fa98c16fa491a6fa48dd6f943fb6f6a0526f6a0436f56c0c6f56b3d6f56a856f2fc2f6ec44106ec43446ec42736e9935b6e3f1286e28b2d6e0a8336dff2b96df92ba6dd539e,
  0x722e0ef71fcca471fcbd671cd0b971cd07171b940f71a2c7971639157147bf670fd85370fd84770f423170f2a3270e34c270e332370da2fb70cda4f70cab2470af874708721f7082a2f702a1fd7018b707014bf1,
  0x751827175181b9750639d74d4a5f746b963746b8f0743781e74298807403b9173db2d773af2a0739895f734f8fc734418d730da0873049517303c6172f302972efca872bb38a72b02367286bac7268bbb7231b6f,
  0x77a8917779aa05778939c7779ad5775f22d775dc26774a4a177181ee7714476770241f76e206f76cccbc76918c4766e45d766c47075fb97775fb95375b9b6875ae29375aac6775701cc751e97d751e9487518413,
  0x799d1ab798f2127965b167963bf5796318279631127936820792e427791b1b778f1b8578e74ab78cb19478cb10478b829978b48c9789839f787c3987858a0b783b28977efc6877d3bb677c3ac577bbc3977b4b99,
  0x7bd40017bd1cb17bcda9b7bc40b47bc40617b9ca8c7b791b87b4f3227af62dd7ad814f7ad80df7abab947ab50007a493fe7a468597a2d0ce7a1749e7a042c279f08b779b91d379aec0279ae9b079a1ba5799d278,
  0x7e4b34b7e4abdb7e4a9787e4a8e57e3e97a7e3e91d7e2b4067e2b27d7e2b1b17e0544b7df81c17df3b8e7dca3d27d383727d35ca07cf23417cf22747c9b9797c3e0677c33aa37c172d17c02a217be8aee7bd43a1,
  0x7ff83b47ff10867ff10797fcf9657fcc93d7fcc8d57fb2ae17fae9fb7fa12ab7f4d4037f4d34d7eea3e27ee2a3f7ea01df7e9e30f7e9dace7e992107e8a3437e8a26f7e5c8e77e5bc34
]

private def fiberData32 : List ℕ := [
  0x3b2b00036b0ba0364b450332ad602fd89302aa85c027045c0262a4d022cbed021fab8021738001afad701ad1fa015b3140137bd2013432b013402500f99ac00953b00060bd8005744b003642100313660018a89,
  0x5a7a800563c890562454053810b05380d6053607e053606305102aa04d2b9404ba49004b83e104b7266049b1dc0469c7d0454b970408c4f040242603fc1c203ed93d03ed8d503d1abc03cd02703c981b03c5849,
  0x7c94a8077c45d0764b570760af0072c100071414607140e806b195806b18fd0696a2c06840ac0684068067816b067286f06679f606554a306200f3060794105e19c505d482005b609905b606205a7c0405a7b4c,
  0xa21ae10a1fbcb0a1e2a70a1239c09fa3e809de94c09de91409d84bc09b50c109a60d7097330209391c609300be0926bdd08ce3ee08b91a3089d8e6086c07b083f89d082ec8c082a00308231e3081fa43080a361,
  0xd7a4460d5fac60d2b1980cfa2200c75b180c66a9f0c4d40a0c4988a0c188b70bfaa280bc8b690bc3c240b9ac2b0b95b380b959b60b4d48b0b4502e0b00c440aef4bf0a79a220a74c580a5f99f0a4483f0a252db,
  0xf8c8340f842460f831640f7abbe0f6b8d90f5d8260f539d90f4e2c00f009330ee49550ee48fb0eb531f0eaaa2d0e99ca40e530b90e530710e391070deb0280ddf4870dbf3790db848d0db60f90da9bf40d9a000,
  0x115a494113f45b111e9bd110c8d2110321010ec93810e9c1610e99a610e33fe10cb37f10c143b109f32e109e8c7109e8851079469106a276106697810668e510594641057cae10269bf101597f1004b980f8da11,
  0x135aa591345252134196d13418cf133c4271328c6513063d112dd82f12d505b12c9a0f127834012719f0122b3b31205c1911e780511e19f411d743e11b804511b012d11ab12f11ab0f8119e85a119b2341160c23,
  0x16d88a916ad1561663c091658217164d23f162721416260e2155d1751531c5e152b99d14f841314f827114f81b914e491914e48e114c737a14c647514bc01214b4478148c4a01460bba1449a4b13f4212135d89c,
  0x19991701907b9a18fd0c418ee89a18d1a871897ba3187d98e1876c111876a7218769bb185c08d185c06a184214a18401b3181f23e17f5ada17ef1c317c326317a4873178736e1740bbd1730a9a17182351716306,
  0x1cbec6e1ca590e1c9b3851c4b16e1c2910c1c218291bdec991b791241b791051b3dafd1b32b291afea8b1ae9b5c1ae14aa1ac33921ac00021ab0ba01a872f71a779e01a461df1a339ec1a0d2e619b8a7c199da2b,
  0x1f6339e1f221de1f1dcb11efaabb1ef330f1eda3101ecc0bf1ecc0901ec61c91eb393e1e9346f1e6fb351e6516a1e56c6c1e3235d1dec8641dd8a6d1db6b531db583b1dac3ae1d96b1b1d584af1d528ee1d2c373,
  0x223c0352230cab222111a22210dd220842d22080bc22080af22043fd2166459215c3f521429fd213b12821329cd20b43a920a93b12076a062067bf7203d36d202b9fb201a1712014aa91fe2b341fb381e1f8a939,
  0x24b7c4d249324724622032459312243d30d24323d5242749f24174b223e4aed23c9c4023c998623c98e023c1b68236688b23601b72344aae233f35b231f17e231f144231dadf22ed3d922af31a22a1c14224302b,
  0x26f83e326f537426ba26426a501426a10cb26a106d266c1722641c5126162012609aec25f9b2425f994025f32c825edabf25d9cad25c621925bbac725b5a51258c39f25561c4254aba6250ea2924f701524df37e,
  0x2b182ef2af884d2a82c8a2a388172a00bf629ea95229d79ed29c244329b3a1a297846a294080828b0ac4286296f28628d428610332856497283f0b3283f05d27ffc3a27deabe27d3399273938b2738240270f4a2,
  0x2dc23df2db89d32d573082d30c202d168652cefa262cc3acb2cb2ac52ca63b22c9fbe52c981682c981302c7b1d02c4ec672c3c3592c280812c13c122c13b422c13a752bc22392b942a82b748fa2b61b032b262b1,
  0x31302bd31032b430ebad230ab03230a94563098c1d307a8e73053cc23051afc2fd61652fac4552faa9772faa9532f180cd2f0b4b62f0b3ca2ee74222edaaf32ead3bb2e3eb152e1637c2de39882de39692dd34ac,
  0x34401a233eb0c93389af4338889e338887632f24a632d93e032c23aa32bf9fe32910eb328a4b8327aa88322f0bd322f072322c821321194e31ed3f131ac0063181ca7317e819316ea57316743831611183132b0a,
  0x35b334735b31a935ad09635a095b35a0927359daa13595473356ba8f3566371355a30c3510037350e1d234e81e534ddc0b34ddb3e34dcc9834bfc1f34a4358349d43634979593493b563491346348224834542e2,
  0x37cd9e437a589837a585e379b3b7377f35a377423137642b3374e45f374700136dcbc736c6bf236b805236b804336b687436932b53653976365391e364b1b23635adc35dcbb435cb19035cb13635cb02335b4c45,
  0x396b089395b1b8394ea043924b213922a3838f6bc438e19cc38918c338918a03891293388695d3886925387b2093852a5b3851054385104b383bc863838a5e38352dd380f30137fe9f537e40da37d508c37d506e,
  0x3bbc9bc3bb44833b5b4633b5b0603b5828d3b3f81c3b3b2f23b2e87d3b2e85f3ab029d3a809063a7791b3a3d8fc3a3c2c339fb07739edb6039d795739d78fe39d709239d23dc39a2b163981ad93978831396b0c6,
  0x3e65c2c3e5137b3e25c683de695f3ddab2c3daf3753d8642e3d3a9e73d2c1813d2c1163d268783d1ec343d1c2503cf8b043cefae93ce6a023cce2583cc9c1e3c53c003c53bcf3becc0f3bdc10a3bd94793bbca6e,
  0x40cd9a440c9a4a40b68244090ade40879c8408426b405c3c040269a0402333c40231b440170d83fff1e23ff5a0e3fac3ea3f902ff3f88b673f6b4853f5d42f3f3824e3f1094b3f109103f0eac93ebc83d3ea68d3,
  0x43f229443e9bac43e799b43e792b43e23d643df43043ca87043a0c9e4388cc3437c31e42de43d42c20b1429c0b6423344e4224ad341fcc9241a618241a6112419aa7741993e2417eb0e417c8c8411d1d840d81ea,
  0x461a3e445f9aca45d9c1545d539045d418445b247f45990114599009457b99a457b92c4567326455e189455e0f7455a98a455a967453442a45234b944f813f44ca1a144c42c144abbcc447cba54432b52440a2a6,
  0x480d3ff480b0514807aee47e7a9c47d8b7647d6c4147c42ac476026c4750ad8471649c4711ad4470338a46fe35446ef33946ef28346e422e46d59dd469a82c4675a5c466fb72465d1ee463789f46378944631b8f,
  0x4a910f54a47a9549fb21549cbc2949a8c88498e0304971b13496e224496a23249528864952879494e4394941c53493e265492f0554925aeb490f08849024764876b6f486046b4851320484aaab48341e6480f381,
  0x4d05b9b4cfbc724c9281f4c802984c801734c801544c2d4774bf44b34bd23de4bb23374ba982a4ba09c04b6f9ff4b5ab054b401634b400f04af8b494af89a54aed1d64adc2994ab7cc14ab58414a9889b4a9118b,
  0x4e963934e8423c4e7400c4e7020a4e5e3c64e5ac084e5aa7f4e5a9af4e522ce4e29bf04e1bab64e16ca94e000b84e000b04deb8844de43e94ddbc1c4d9b9474d9b9224d640e34d35aa34d26c934d101624d100f1,
  0x4fd380e4f9bca14f9904e4f990444f72ae74f71c254f5bc1a4f519f24f291f34f253b54f219f84f064c04f03bd04efbc074efb9ae4ef1c054ef1b4e4ef1a7e4eecbfb4edfa374ecc4104ecc3444ecc2734ebc11f,
  0x51d99d75189233517331c51549cf514313151430f65138b435138a6f5127c7a511f482511c4a5509ec18509ea79509e9aa509e4bb503b987503b8f4500799c5000bd34ffda004ffb3eb4ffa4324fef9d14fd8261,
  0x54dd15a54dbaea54cb9155491c6d54878a1545097b54352fb5427ae853d91da53cca8e53b8a4153a9a8653694355365a8153442e4533822f52cacb452aa49152833fa522a059521d126521d103520130951f9ba8,
  0x57e80ae575a13b575a0d05755838573fa0d56e29eb56d01455669b895661192565a1ca56233f9561e97d561e9485609c0e55ef8ab55ef86c55c1cc455b921655b4c4855aaa1c55a3bda555a2b95553a7b550e470,
  0x5a3a2495a3936c5a0ca695998b23597cab0596144c59562675939961592ba8c5920bf358e88ce58de0f258bdb8e58b8aa058b688f58b115058b10db58749be5846365583a3115809205580037057f3b9657ea0c5,
  0x5cb78615c84be75c5e9cb5c532215c27b3b5c279b55bf94025bf91b05be428a5be13825bbc2d55bb19935bb195e5b8c3af5b320b25b27a685b072e55b06c315aa022a5a98b915a8aa3a5a661425a660e95a54291,
  0x5f5e27d5f5e1b15f080225ecd2f95ec8a4c5eadbb95e8e4b75e73a5d5e4e37d5e4dc845e1ac335df2c0c5df2b3d5df2a855dc92905d5ec425d490405d449795d3f0675d3d1f15d28b325cc017c5cbd9fc5cb78b4,
  0x62263c962142f161ffaf561e0b6461ad2ba616c36a616184f6161848615ac9d613531d6082cbd60759c7607080f607080a60252fe5fed97a5fed91d5fbf3c55fb40a25fb40755f8aaf85f69a565f5f1db5f5e406,
  0x64f523064b098564b08dc644a8c2644a8a4643718d643048f64252cc640931763e5b6363d032863cf05363cf04763b437763a08a863a0887634f120631783e62f6a2762aa244628bac26268c9b626837862468ff,
  0x679ca1d675f8ca675f86967468bb6746891672b25f6700a5366e83bc66beb8866aa3a4669a8aa6691191665724f6635245660549565f290965f28d165bc44965933bf65733c1654343c651446664fd4b564f91d5,
  0x69f69c169d4a6269c81e169be2256984a82697f47b697d35f696648e693c813693b1296918ba1690e8076867218685fae36859183684e0ef6843bf8680b07f680ac3f67f332267ea14367ea12167c50a667afa1b,
  0x6d6a91c6d4fc5a6d112546d1083c6cab8666c973db6c80c606c4bc626bb0b2a6ba7a3d6b5c83a6b3d4816af4cb06acc9956acc95c6a9e80d6a9e80b6a79c036a79b4d6a6ca136a684286a4d3ce6a4438d6a12960,
  0x711a87c710924270f306b70e0a7870e09ab70d4ba270c033f708c12a7080810703f47c6ff482d6f894966f82b516f821ad6f0fa926ec0be66ea14476e65acf6e06b276dedb6b6ddb1ef6dc11966dc11026d7892e,
  0x73d31517346ad1730d3c372fb2a572d181d72c3c7472beb8672b720c729ab2d72313ad722ba087215b417215a7472119e971ed8ea71ebbc271cd1f971c90367197336717d18f717d137716043771339ce7133297,
  0x755a197755714d754394974fc2b274f821e74f0b2574c914f74c90df74c711174bf33174aa1f77494bc87494a6a748b0b5747411774701667470132745da9b743ca9e743ba70743b9ba742cb83740c32f740293c,
  0x771c3b876e226076d1a0b76c7a07768a4ba767b0807669acd7664401766434f763d4be7611050761104c760d3fc7605b6275ee91375ee8ec75ae12375ae10175a82237567b4b7564aa275610de755f0a3755f095,
  0x78d034878d01a878cf35578b6c7178a1a5578a0b8c7883016786840d786833a7868284784c9d4780480477fdaad77eb19e77a4a3677a0aaf77983ec7788039778048077748a5774eaf6773bc9a77269947726904,
  0x7b63a7a7b639a77b371357b3701a7b26ab77afbb337ae30c07adfb077ad41747ad40e47aa341b7aa244a7a8ba3b7a3d9347a338977a113847a07999799505679950427961b5e793d3b6792f34a791abcd791216c,
  0x7d998ad7d8d8827d8d87a7d61afa7d472d07d2d0187d1893a7cec39d7ce93877cb61807c880a77c880837c703957c6d0cc7c5d10f7c5d0ed7c5618c7be32a47bb525a7ba710d7b96bd47b7fbd77b7ac577b63c17,
  0x7fd9c507fc93307fad3507f621087f402e07f238577f238467f093ef7ee83a77eda30b7eb647e7e9ab197e96c617e37bab7e284527dfc9e87de8a967dd221f7dc908e7dbb8587dbb84a
]

private def fiberData33 : List ℕ := [
  0x295849022530802132ba020d8a502001ef01e0a8b0172c3c01659c2015224000ffc3500fcb1a00f71fc00e644600bf281007cc27007887c0061a630060078003e03d003d406003d27d003d1b100111680011130,
  0x537a00052a021051ea0f04d583204ca2f30461c1b045135104263f004242b00422a6d03f647403b33eb03a41cb036086b0350afb033d0bf033d0900310a170306cb402cbc0b02cbb3e02c6bf402b6ad702983fa,
  0x73117407310e40727401072734f071f38a0712411071227207121bb06de3fe06d392d06369a4062936e0622b7b05f9bad05f3c6505c247c05c210c05b9229059195f05878190585ab1057b2090549aec0547033,
  0xa1bbf10a05074093a120090547b08f03ae08eb81708ba18808ba16908a48b308a485d089fc8d086d96c0806a0107d023d07bf08e07a40f207a03910796982079691207959c00772352076798a07679670767244,
  0xbd54ac0bd2c560bcd1610b88c600b7c2b30b6b3f90b639940b639040b503a60b482cd0b41ae80afca6c0af599d0aec4170aec27a0aec1a70adf9580adf8fd0ad62ef0ac34080ac327f0ac31af0aba2d10a40b8b,
  0xe3aafa0e2fb2c0e00c440ded01e0deab8c0dce33c0dce1b40d97cbe0d783d70d508880d148450cfe0c40cf4a380cce90b0cce8d60c9e2100c9907d0c9905f0c8da1f0c89bc40c6dabb0c5b3a90c4daad0c17b92,
  0x10f735810ed0ff10879a3106340e10592b2101982d0fc48a70fc48830fb9b8e0fafb9c0fa41a20f689110f443f20ef9c320ee902e0ed9c720e9d2030e9cc220e9bace0e889730e889540e4e9570e4e8fe0e3dc3d,
  0x12440841234b9a120bb5711fc15611e843911ba1db11b527811b51ab11a19381192450118d4b1116d4b311641241164105112d8bd112d872112a8ac112a868112433f111bc901109c051109b4e1109a7e1106af2,
  0x14892d81464a55145fbf3143d84114338eb14111fa140788d140786a13f435e13b8b1913b598913b58f713a109a1391859136f135134591b12f931e12d8b4912d89a512d63cf12cdac012beb1b12bdc6412b7952,
  0x17839f21759ad2170482216cbbb716a63ac166514e16158b416158611606b31159e9f3156a2a91562ac91554c2d15502fe15468bb1546891152e4431522ae41515a2314feb2d14d48c714d488514af20e14a32d4,
  0x1a161461a160e81a013381a011b619c3b8019afad019a105319a104719994151991054199104b198015918cfc3b18b89a018b7ac818ad9c4186fbbf186f34a186ab6418611bf17f6aa817b283f17ad92a178430b,
  0x1ca8cb71c942aa1c880ee1c509231c509011c268661c23a6e1c239bc1bcb2431bc6a021ba9b471ba99a91ba63701b1301a1ae4a871ada2ff1ab62941ab51b31a942141a6396b1a5d1ed1a548a81a548871a3aa36,
  0x1eaab981ea804d1e9dc1f1e76b101e6b13c1e623d31e51ac31e333c31e2e2921e2389c1e1d17c1daf2ae1d850c11d7c3961d6441e1d601eb1d3ec341d230181d1942a1cf0c041cf0b4c1cf0a801ce581f1ccdc0f,
  0x21178ba20e22a320d400720bc46220b6bfc20900cd206db0020659bd206485c2020ae11ff44261fe64771fdb1401fbe17e1fbe1441f713901f492491f2c8a91f0f29d1f00b361f00af71ef8aed1ebe0a31ebe095,
  0x234482a230c46a22ec9f122c643122b794a229fb2e229b07f228e08a223722d22293202226c09220dbc621ce09721ca29b21bb4a021b58c221b58a421a419521a415c21843b92154aa5214f3ec213d2b92136c6c,
  0x2750b9f273e9f72732c57269c463267b9ee2669a5f264a87725f74b225993142591ae22578c61255315d2553125254c81524faa2724c500224bdb9d24569df241442b239902f238d0aa23771dc2368296234f831,
  0x2959c8c2935cb8291eaf929178a2291787528e114228e10e928b0c1228b0b4228b0a7528aa98528aa8dc28a4c92285c8802844282283a97a283a91d27ff14f27ff0df27e53e427b920827a29fe2775828275d1cd,
  0x2c6fbe22c6848e2c382e72c370a12c0bc142bce0ae2b8d45d2b8a2c62b700b12b11bbd2af8a912af808f2ad9b732a5f8702a3f4af2a284802a282902a171862a170e02a06cbb29a8a2229a711c29a23bb2977aca,
  0x2d9993d2d998d52d848372d70b132d55a4c2d4fb1c2d4f10f2d4f0ed2d484b92d29bb82d27b4b2d24c892d148fa2cf21e52ce49992cde2372cd41072cab4ae2c9b0be2c962af2c93a982c92c162c929a62c82b0e,
  0x2f59adc2f59a1b2f599c32f58c8b2f5480e2f540002f1cb872efa2862ed0a502ec5af02eb41922ea6ca52e4f4852e4e3882e2b27c2e191782e190e52de04132de02712de01b92ddfb412ddfa742da78342d9f266,
  0x316f8f531670ea315c00831481c131302c23126324311346e310e33b310e1b530eb9d130cbb6030bfbe530b3b2230b316630b313230ae4493054c75301283c2fedb672fe31d82fdf30f2fc8c0a2fb13612fb0b1f,
  0x346729a34320fc3414b4034113cd33f4ba233d50cb33d506d339624133459d9331f4b03317bb632c988232c987a32b4025328d4483274c9432739713209a1d320090031fd21231e5a8f31cabc13187329316f98b,
  0x376349e3756c1a3754baf374e43a373dbba37112be3707b163706b1736e0c5836d204036c91293699ac4368dbdb366e11a366e0dd3643acc362dc2e35d048a35c3a3535ab493355344f35051ec34d0cba34a9972,
  0x3933908393130739299c83923a8e390fc4d3900bce38f88ce38d420d38c1c9b38b7164388ba11384a055382fa5938210b2381a41d37fc97637fc91e37ee99c37e7baa37c4a4b37b14bd37b139737afc45376f836,
  0x3af2bcc3ac8a973aadc5c3a988b73a809c73a7a30d3a472473a3e9e83a1e1c63a170c63a170893a0b2323a07b343a059e93a021703990098399005e3989bf8398280f398280a397d0273969424395818e393fa5a,
  0x3dd30163dbb22b3d900103d7e9653d7509b3d6fc783d668923d548503d5484c3d5100d3d5100b3d300293cdb4733ca93d43c9fc7a3c7a98c3c6baa73c6149a3bd1b783bc5ba83ba202c3b3f93f3b294413b14a54,
  0x40128ef400c963400c8f0400a1ca3ffd0233fe44713fbf3433fbf26f3f922203f7bacf3f782ac3f6887b3f40b6a3f3614d3f0d1433f0d1213eec2e93ee0c2c3ed109f3ed10943ebb9e33ea73813e9ab893e1747f,
  0x434c1034338a9e4333ab6430f93e43052f842f1c3342eec9c42891e142278a642089ac42018de41ef25241b54a241a0323419e0354132be040eba3040e638d40e438240d203a40a51d04069ca9401dbd1401b459,
  0x45a4ab8454cc96453ac954537451452d0c04514abd450ebbe4508b2545089e0450443e44f52dd44d5a5844b390d449c026443dc4b44293cb442611344260ec441ec4c441094143b34544399bdf438a321434c126,
  0x483447648334b6482515a47f730c47ec8d347c92a14787b54476b277474d3a04721bb046ec47d46e3cbf46e389946e386246cc13346b644746af289469ca6b46791ea464a096461d01445fe96045ea31d45e03b1,
  0x4a7dbd64a301b74a0295b4a0292749aa4ab4995b7949503d24946bd948f2c4e48e990a48cf0cc488fc0c488fb3d488fa85488e2d9488b011488b009487c8c5486c2574862c20486189e486187648493e94842b09,
  0x4c64c684c5a03e4c499174bfb05a4beaafd4be14024be11b04bd0a334ba14374b9325c4b783264b7323b4b721494b4f0514b394974b223a14aff45e4afd9794af3c4a4ac82cb4aba9ad4ab52db4a981be4a8c106,
  0x4f2f35a4e8235c4e634c14e583274e5791f4e3fa184dfa3624da019b4da012b4d849394d798814d57b7e4d462bf4d391834d242a44d1636f4d050644ccf9934ccf95e4cae0c84ca6a4d4c95be34c8339b4c7d1b8,
  0x51533d051412c5513135550e6af150b439450b137150a8998508b0e2508a1e650888b850888b0507999a507992c506a9d4502e004500aa424ffc20b4fe623f4fe31f64fa23f54f7516e4f62b934f462eb4f3b9dd,
  0x5449ba453fe1c553833c25357207533d1fb5333c105333b445333a7352dc39552cc4a352a318052814c2527e1f9527419652741025265af652363a7522017b5206a2651f8b0551cb0b6519c1ce51922245154bc5,
  0x57ceb5b57ccb0257c7ae357618205751a1c56a31de568a23c562a487561dc9155ed22855ccaee55bc14555a7bff558b339558b283554e4c3550bbfb550813454ff21e54f1bef54eab7654be38654598675458253,
  0x5b042615acd2605a99b125a7989d5a77be75a56a315a251555a250fb59f646759d184f59d1848595fb7a592a03958cb2a058c39c95872a765871b5d5863c9d5836b37580936657f501c57f1bc757ee36957d41f8,
  0x5ddca465dd92995db127b5d8304e5d830445d59cb55d561d65d482da5d0f12f5d0f0f85d04c425cf9b725cd59d55cc523a5cc3a4a5ca54985c4a2b45c353b45c2698d5c25be85c13bdc5c113c95bb00735b25b2f,
  0x615ebca614681261422566130c5f60e4a05607424f6060c6f6054ca460439da6039a395fe4aab5fe44535fcdb0a5f8b0bc5f8b0af5f8393a5f7ac865f5ac8f5f281905f281365f1e0ca5f1e0695ef92c15e9f838,
  0x64360ad642f987642f8f4642d9cf63e70c363e70a063e521a63d4813639f0b9639f071637e4aa635087e6350863631db3062f49e762e799e628b32a6272c2f62358936227ca161cf3a5617880561771816177116,
  0x65e39aa65d9b7465d08ab65d086c65b7a3465af21565a5ad3658a3de658294c6582914657726a657327065731ba6565a06655d3b3652a29c650ebea6507ba364d711564bfc9f64ae0d26488a5d6465b28646332b,
  0x6889262688797f688743667ff00167b346967aaa936749ca8673440767341ae67339776733953670499f66f38e766b81cc6656856665684266551a16647191663611866152e0660fa486609c1c65e3c1865e3a79,
  0x6ae8c6d6ac4b456ac14406a9b3566a842d56a4c1316a4c0f66a43c996a200d86a1342169fcb6b69ebc7069e4ae569db35f69d2bab69c024e695da6469540f9692c4236917ab768dcc5568d485868d484a68d3b59,
  0x6e0a39e6defa0c6d61b756d224bc6d158e36cf79d36cdac796cb8bfd6cb8b6c6ca4ab56c734006c690066c4ebf66c2eca66c2c16d6c2c0cf6ba2a256b858f36b71c296b5d3da6b420306b36b6d6b06b016aeac52,
  0x6fa2cc46f8825e6f7bcc06f73b7f6f5b2886f1b4286f174846f0b0c96f0a8036f061e46ef1c256ed900c6eb69626eb68f16e8e1846e7e1d76e479196e478e16e438526e438436e37bd86e313ed6e232a66e1b81d,
  0x72a7b77725498f72549377233c817202c5b71eb22c71e943f71c92f471c094771c0922718010971800d1717bb357162c6b713d1e271222df70bac6670328867032879700ab156fde93b6fde8d06fba37c6fa6311,
  0x756c306755a8da7522a457515204747d482744ec03744eb4d744d96f744d8d4743221374279517414a3e73fa19773a928c73579d273564387341ae67301383730102472f1a8d72e892e72de9f472dcb4672ce175,
  0x789222e786cc887857318782516a781c08c781c06e780d8d9780a950780a8db77f005b77db35377c528a77b73507713bee76eb20a76b8bc076b7aea766d221765a2de762a1b2760a3f7760336575e83b27570a5b,
  0x7b7681b7b4f8657b4e17d7b4e1487b1622f7b0d8577b0d8467b0c08b7afabbc7af22517ae83b57ad13337ac206f7aa43037a4eb0479e62c779e51ff79de384798fcad797847e79342bc791612878a3b4878a39a8,
  0x7da34197d9b1fd7d8bb7d7d8a2a27d6882b7d65a9f7d583857d4cc5a7d123e67ce8c307cba40d7cba33a7cba2847cb12197cab83b7ca8afc7c4d3d57c4990e7bf7b637bbe0607bb69f07b9f3e17b8d3dd7b811f5,
  0x7ff92167fea38f7fdc8d77fc9ad67fbaa697fb92957f880e67f76b327f0594b7f059107ee42657e828b57e7bbc87e5fa2a7e592677e534a77e193997dfaaf57dadc837da8a687da6b68
]

private def fiberData34 : List ℕ := [
  0x2d4b8a02c78be02a297a02a291d028633202599e20256353024bb2002460b502091cc01f02fd0197aa8017e22901533fc011834901181a500ef27b00a90a1009588b0053c8c0051ad4004faf50019ae9000131b,
  0x51c157051c0fe04fd2cb04ef96404a0c76047fa96046fa90043f9a1043736f0434b390434a830423982042391203fa1e403e945e03d640a03cc23703cc03103b2abc039abaf03864ac0357bcf0331be902de497,
  0x7b3219079e26a07670a70767083075eaf9075c346073b00e06fa80706d420606acb3f06a1a3d0691b71066d2b4062eae006041c405fe8fc05f7ab60599c3205959b80592ac405618ae053fbcb053e309053003d,
  0xa6d41a0a5a9630a5a8f00a2e02709f047a0997257096617809660e50964c67093d988093d96909339970903a0408f6b2b08b6a93089538c088029c087c06b0873bab084a3c10821c19081caa508141ee07f8111,
  0xd3226e0d321bc0d258320d2105b0d0e2390cb9b610ca08d20c7e8130c372080c15af30bf3b100be71e00b43a380b3a0bd0b3a0720b249460b248e80aee17c0ae6bf40ac0adb0a9f2a40a9aba30a9406f0a86045,
  0x10b3381108fa1e1079395101f94b101f9100fe21000fdb4830fd23360fcb81b0f6d1e90f35a8b0f2418d0f209d10f173780f10ba60ee938e0e841e60e641660e641320dd9ab00dc20820dc207a0da54ab0d6a4a5,
  0x130c12e12e69a212e215d12e2125125c8511240398123abfd121b979120a2d91208c2812001f311db3f511d43b611b6801117a20e114e211112e9cd1120323111d8b3111d85d110f465110321b10f010810dacb7,
  0x157f890154b8301540b68152e410152e344152e273152e181152e116152309b14ad48814a29591485aa91462ae31442c2013f70d313f6a9513ea31813c92d0138129b136e899136e8621365a6013429ce1330c7c,
  0x17572fc1750a1a1750983170f42c16f93f016f6bba16f320c16d2b1316b12c516af1dc1688b6c166cab916592a01656b2c1632cc416203c61612b4b16010c515d0cbe15ca1ec15ad45c15a20331592067157f8bf,
  0x1a623911a5b1771a5b1531a5187d1a5185f1a2cba419f5a6c19c093e19119f619051d018e788418caa8f18c8c3118a3c2d1892ca8189108018731a318644291816a0d18103ad17fb3db17b781417693b917632d6,
  0x1cee1441c8825c1c54b931c22cb11bf82e11bf74481bd8a811bc48c91bb64111bb62721bb61bb1bb38a31bb38951bb34561b790e61b29bec1b1624b1afeac71aef1b71aed3fb1add0551ad34af1aba2641a693ed,
  0x205698f2056937204f459200004e20000441fb7c451fa48f21f9d3551f8e8eb1f3cb331f3a4911f223f61ea18b71e9dc371e7d3da1e742541e739fa1db88c31db88a01db3be71d8a24f1d62ca11d20a3a1cee17e,
  0x22873222242363222e2d721ff49b219bc742176036216a4bb215cb60215428c213d81c21388ba20ec44020cdc4e20a644a20a08bc20a08af209ec5a209e2aa2096c242083975207ecb82065a47205b09e205b076,
  0x24932bf248aa612479c462453ae62423976242391e240e28723ee3ef23d924c23c9a2f23a381523a092423a0905238110b23810d6237940223791b0234fa352313227230baca2308aaf22fa2d122e4356229ab83,
  0x26e8a2e26e206426dda6b26d7ac326d5b8526b1bbf26a696a26a335426a09ff26748962662b5225f642325f502825dd39425b39d3258fab525839ac2541a6624e187324dcbbe24c881124c880924bb29924b2350,
  0x2993240296594129444152928b2f28e8b1c28de16e28d51722890c012890b4f288c30b288c17d288c148287d33b287d1b52845834282dc98280bc41280803e27fe19d278b3e4274db6b2741bd5270328a26efa4a,
  0x2c8b8522c8b8432c731ca2c31a342c228032c213142c1989a2bda3152ba43962b6dcb32b6b36a2b4a8082b1f2c12aff9152ac2a032abc1072a94c2f2a9137d2a74a502a1e3c32a1943529eca5f29af02c29a21a4,
  0x2efb8df2ef51a02ef124e2eed1872eed0f42ed5bb72eccbbd2eb8cbc2e84a2a2e7c22b2e7025d2e4245d2e1d85a2e0b9c12daa0292d88a582cf8add2ce93592ccec542ccdb1e2cc6b652cc32462ca58492c9144d,
  0x31aaa163193303318d341318d274311827031181ba31031d930d845130bdca630a63ff3086ca3308018930800f730711c230513c9303fbd9302d04d300d8c82fd928d2f869612f691be2f53ab32f4d3e32efb94f,
  0x33cd88733a4244338c859337e0c2337e0a4336fb38336f9b6334981e333f01f3337aba3329ae4331f92f331f8f83317c863303850330384c32bf25132b73e832908f9328b10e31ed32931ea16831ea13031e4192,
  0x3581b4d357596c356b0c4355e818355b0cd354018035382f834ff07034fd46034cc33c34cc1b4347bafb34540b834540b03445a1534401473440122343a1203439c1f33e91c833d51d833d28e233ce43333cd8a8,
  0x375eb79375a2fa371a0e3370037a36fe8a536e731236c691a36c68dd36a810f36a80ed36930e73626b1a361089c36078c736078853601994360190435d6b4335d6a6f35c135e35a892335a8901358ac963581c03,
  0x3a02b2639e414a39a7b00399fa973939a48391fab7390d87838e619538e615c38adc0838ada7f38ad9af387a13338340ea3811c8d3800b0a3800a36380095137e187f37d29e737d09e837cbaf737b001d378e2cc,
  0x3cccb6e3c75a003c2d10a3be4af23bbe3e23b2722c3aff0403aef1193aef0e13ae7b843ae721c3ac235f3aa930d3a882883a878f33a7fba03a4303c3a1f4043a1f34c3a1f2803a17c3a3a1484f3a148483a0ac8b,
  0x3ed942b3eb388c3eb386e3eb24b43e9d2c93e901523e6aa3b3e5d80f3e5d80a3e41bf33dffa133def8543def84b3ddd3b13dd94923dcec3d3dc63ac3d9fb863d8213d3d820d53d64c123d64b423d64a753d3314e,
  0x40a81eb409809d4068b9e402c43b4012302400b1e53ffb9b23ff224d3fdc41e3fdac2a3fd3c503fce8c13fc228e3fae1173f8fade3f7f3253f5a14c3f5a1143f1ac063f1aa7d3f1a9b13eda40c3eda33d3eda285,
  0x436519c434301943322554331a49432f36242f8b0842f79db42ed47942b6a0142a48d94249098424905e420825b41f3be041db4c14196b66416f038414d493413a4ba412530c41143c440ee4b240ed46340c0b89,
  0x464030e462dc3c460023c45a43a945689d54562ace455995645501df4533c77451cbcd451ca184505c5b44ed9f144cd970448a9d74485230447f2bd446413f444fbbc442c962442c8f143f40fa43d59454369a63,
  0x494382648fd08d48fd06a48f7c2248f2b9a48ed3a548e513a480934047aa98e476ec6a476b2ac475a3f7474d8374736c6d47353354728138471493446ec8d846ce8b64698bb0465434846541a8464f126464f103,
  0x4c288ec4c2849d4b9cbcc4b8e83b4b881844b710d74b6b8cc4b6719e4b544c34b541904b541364b2612d4b193a24b159504b158db4b0c3174ae408f4aaf82f4aac30f4a91a324a10a6249e59d649b5be149a6971,
  0x4eeb39c4e832654e5f2df4e3fa534e0c4094df7b8f4deb1424deb0e94de80b14de003f4dc14994d9f2244d8fb344d4016f4d400d44d3b2824d302a34cff3884cf6c704ce6c9c4cb43674c8daeb4c4abaa4c28913,
  0x510b279510b1aa5109b2151093165107ca750f710c50a7097506ec665054af1504237f502f3e6501a99150174a450030ef4ff9c144ff79cb4fc2a764f9e0884f9cb7e4f888a64f5339f4f48ca24f44aef4f0ec6c,
  0x53288bb5328891530493952d794d52bf8ad529f996529f90252731bd526839b521913c52171ef51f548e51f100c51dc89251d91cf51d282a51c01fd517f9e3516d04151413d75134ad5512b0395112ae2510b418,
  0x54d6a4554b6a6d5481b645454489543d490540f199540d825540bae853e73dd53e13d653d9b0653c3b1f53bd3fe53b338753b01e15381b6d537eaed537b1dd5378ad253709f25345bc553438575343846532a42e,
  0x571daae5704cc256efa7856ef9ab56e048256e01b356d43d25695bde56821de566649e565c9ed56539f9562db5b562cac8561e32755fd3eb55c817455c80e455b6a9155ad39955a9462559b443554e3c854da3d4,
  0x5af63b45af0cb05ab12d85aa04645a578cb5a5786d5a513925a42b7c5a18c9a599d43058eb22558daa945881c9f586623f5843434582c853582c8475821a9d581237557f001657d92b257b18ee57aa21057a3b51,
  0x5d271d45d1faab5ce4bca5cdd02e5cd7c3f5cce4945cc84755cafb305c9918a5c991675c77ac05c6cc8f5c41c735c041985bfbab15bcdc1d5bc14815bb7aa25bb63315b961935b9615e5b894a05b3e0125b258a9,
  0x5fe2a595fd88de5fbdc7f5fba0215fa42675f9e19b5f9e12b5f7a2e75f7925a5f5e0a25f5e0755f0111c5e884385e4d4055e4d34e5e4d27e5e4aca95e30bae5e173d05dc04265d96a215d962435d2d07c5d2c85c,
  0x61c487e61c486361c33046199b4a61958da618e4bf6169b11614d960614c16561440c66144089612f21d611543e6110a5660e2ac660bd3b560b9bbb60ad106607f3c0606b2526012b70600fa9f600416b5fff25e,
  0x63621a7635f2f663442266343c21633932e632c2056315c7262fb3d362cbc3962bebc762b80b262a9c6e6266af06266289626224262553e56211a0b620f186620f0e061ec95b61ec92761e9c5261e12cd61c9369,
  0x658493b65848d06582bb8657abd865668656529c366508c7864db01764cfb2864b191b64771c5646ebf2646390964638d1644d46f6440bb3642a0356427c5863ec9fc63c4212638b149638295f6362417636227a,
  0x67a6074678641667861a6678347e677107b674aa9e674a9d2672c140672083a6672143667212166589ea6652ada66369c365e688e65e288165d032a65ba47d65a5337658ac0b658ab3e658808665880796585bea,
  0x6a2d16d6a2d0cf6a0c44b69c8c4469b7b0169b444969b120a69a7298697102d69568ce6943bdc691bba868fb38268e99c768d5bf868d4b9d68c591868bab8068333a7682cbee682a97f67ef1c667eb2b867e5207,
  0x6da8a146d8cac26d690b46d690616d3fb476d3f9a96d1e2be6cdbc1b6c9ebf96c72abb6c6d9c96c69aa66c37aad6bff3076bfe19a6bfe12c6bb9b726b890ab6b8906c6b298246ab91f46a8b4806a3f1586a3f0fd,
  0x70580f670351ad7030a1770158046ff0c136ff0a716ff09b96fa64476f79b5a6f372226f2a0aa6ed6aa76e668ac6e668686e4dc0f6e1f2ee6df74b56df61da6df14696ded4ad6de14b96dd19736dd19546dcd228,
  0x7353858735384a7326358731622d730a19f73062ec72fb2ff72e211f72b995572b98fb7275b1d723082372121f071f020f719eb2d718bc717135135712a9bf710e35c710dad370f3c577088a8670823c27058131,
  0x76624c07634c257614b2475fa9fe75c0b7b7598a927585810756d1f7750729a74ee35774908c0747daea747b3d1746a2417435bf17435390742b2dc740b17b73c987773b23b27393a09738f866738f3a17385c85,
  0x78dd9ae78dd98b78dd8f578bca1f7899c0d7899b3a7899a84787e2fe7841b057794856779484277663df7746a3e773a40e771282b7702233770098c76d249576bd44f76bb89376b04b676a937376a58b976a5871,
  0x7b054877afec007afd2a17ae88207ae6c1c7acd8ff7acb3197aae9f579fd20279d6a2079c212a79bd12979ab9fb79a389f79a3894798346b796080079573fa79419f8793f8067928805791244c78ddc6878ddc07,
  0x7e140dc7e0a4277dee0027dea0227ddd3457d989287d93b767d6108a7d2947b7d148607cf5acf7cecb8b7cea38d7ca54427c7eb777c72a7c7c5fa777c27c8a7c1f2237bd72e57bd490d7ba1b977b822f47b34caa,
  0x7fd1a697fcc01a7fadcbd7f6d4847f57b5d7f554617f4045f7f3f4557f170ca7f170697f152687ef43ce7edc4537eb41c07eb32317e9400d7e9400b7e7495a7e42cae7e3b3747e14185
]

private def fiberData35 : List ℕ := [
  0x2d088002c3419029dba4028f1fa0285c700270882027087a02651ec02354690196b060190b100174066015b987015b8f40137a32011632300d515f00b4bd50059aa6004dab20043001003dad1002838e001f9cc,
  0x4a09b1049995704998fe0493c44042830104121bd0404c5603f90c203f90a403ef81803ec05303ec04703e82c403e6a2903e59e403aeaa903849bf037320c0327c5e031b496030e2ca030d30e02fbc8002d09f8,
  0x69133d0691285068546806752c3066f29e06694150615aac05f11e505e09de0593224057c9840569923056990105403c3051225b04ea97e04ea94404dda9804c23b304ba46604b8c9f04aeca004a0c0604a0a7d,
  0xa0d82409e1281098ab320986915095738409439d6092db3308dcaf90898212086fb77086ccc1085c230084445c07fbbd8071e3e7070a4b006f420306ec99b06ec92b06e693f06c192606c190306a0b5f069140c,
  0xc0cafe0c09cc00c044080c0427f0c041af0be02590bdac670bce96c0bcd0230bc3b6b0bb1bad0ba0caa0b8431a0b71c520ae74200add2bc0ad10160a8199e0a803ca0a6e4120a6e3420a6e2750a5a2080a343fb,
  0xe2c8520e2c8430e1ac540e113950e111e30e108510dffad50dba1550dba0fb0d9f22d0d891fe0d5921d0d54b720d4ccbf0d493cf0d4623c0d0a47a0cb54b20cb38c50c929970c8a8bd0c8a8720c5a27b0c57ae4,
  0x108ea8410633761034995103495c100a4280ffd9170f8a0ad0f878c70f878850f6cbf30f613690f35a000f31c240f1d3db0f13af00f0923a0eda9620eda8f10eb282a0e58ab40e502650e428300e34cb80e30015,
  0x120bb6e11fd3a011d5cb411c28a111ab16311ab0f0119e461116ca8611641b2115e449115b8b4115b861111e0341116a55110f1e9110538910ff37c10f2b7b10c880d10c880b10a120a109e2ab108ec0d108eb3a,
  0x14eeae814e3bb114c2b65141c3181415aea13f92d613dac9913ad012139c129135427c1307935130129212f52a312ed2da12a905812a904a12a72c61299c0b1299b3e12991df1256928121abd9120d278120d1ab,
  0x17051fd16fe1e616ecc5516b486016b08b216ae3ce16aa30316542fd160f29d160f09615ed3b015e42dc15d1cc415c481d159209b158682b157c4a6157539a1554ab1150e940150cc97150b038150a9d314f10da,
  0x19003c918be3831879c101879b441879a73185d42f184a8a3184a8951846385183498317ca1dc17ae97817ae8e5178307c177da63177784e1777844176f9a4175d3931750c8317320e217119a1170f0c6170f089,
  0x1b71bed1b2e0e31b233b81b0c41b1b013cd1adbc3f1a93b381a939b61a78af81a5db7d1a379c51a32b131a1720d1a0340a19fcaa119ef25c19cf00e19cc13419a9881199b9331981a8b191aaf6191498e1900a61,
  0x1e1c1981e022361de43041dabbb41d8f8221d7ca531d6abd01d5f31d1d56a8a1d508051d2e32f1d092b91cf93081ce7a941cbc29c1c8d82f1c3c8701c19aad1bdc3161bc3b411bc3a741b90b511b858551b77b58,
  0x2083b09203a909203a8d120379a320331ef1fcf4641fa7bf21f90c841f8daae1f8487f1f619391f549461f548e81f310e61f00c251edaacb1ebb4031ebb34d1ea2aeb1e964921e7894c1e789141e65c7d1e4d431,
  0x23874722357814230942c230303322d036122c49d522ab30c22aa088226f13e224f8a7224f883222c3ec21ecbee21dfb6821ada6d219db20218d028218708c218706e2179b5321669f021333a821122ee20b6c4b,
  0x26043dd25c729125b3b8625a639825963b6258ba60257886b2547b79251d10c2503973250395424dda3424dc0b624d5c5a24ab8a5248ec3c24853f524709cf245a4bc240603223d910723c837823b7b3f238f38c,
  0x29809942980904297faf2297bc6c2942c4f292904128fa8de28e807d28e805f28e41062894b392894a832883176288311e28672cc27ce9f5279eac82789ba52773c3b272a276271bc8a269f9c82638b1e262d2dd,
  0x2cce92e2cb23b92caabbf2c9c2192c97c2e2c92ca32c33bcb2c258a62bdb84d2bb93bd2b824852b5494b2b549102b4e3172aff4872ae901f2a971f62a713672a6311b2a4f1e22a2908f29f815b29f812729c0100,
  0x3048ae12ff54302f8dca52f78a282f27b8f2f0d1492ec4ae22eaf3c62e8dbc72e83bf02e4d8ba2e464af2e3e45d2e3bb712e1cab32e0c9ad2e0a2402df99962df99022defc9a2d954422d6ba562d6a3522d35ba6,
  0x3366cb73355ab0334312f33430f8330d46a32c31c432af41732af27a32af1a7329ebfa32968d73260c37322e82131973a1318100f318100a316c03c3166c29313ca54313a46331332e330f41d8309b07b305d314,
  0x351988e350c8b3350c85d34f8a4d34f517434f50e434c210a34b637f347149d34642073442040342d9f93409ac733db21433d4aa433c9ac533b03a7339f13d339f0d5339296833929383392930338b10e338a037,
  0x37ddb2937d70a237d707537d5cc237ccadb37c7a8237ba82e378d8653739a2636f2bd236f244e36ee26436e4bb736b00d2366da1336391ff360c0023601a0b35ed44c35e597235b788635b78793598c903535222,
  0x3a0881339f01ea39ad23b39a6c6b3975a48396ea6b38de1c938d083b38c6c1838c6a7938c69aa389d19f38978eb3897380387f010387c24e386cbfe3860a2338592f5385612d3851be0383f98c382eb5737e124f,
  0x3ccd8093cc41a23cafa8c3c6f0063c0a9923c020e73bdd9883bdd9693bbfb2d3b9211c3b4d8313b1e3fc3b1d8923b0f32a3ae53b23a833d43a7fb3c3a7f9b43a7d82c3a563913a3d4a73a16a453a1413b3a140d0,
  0x3f5d8563f5d8423f2c2b73ef33b53e841c23e443e53e4390d3e390783e32bf63e2d9e13e2d4653e2d3703e2d0263e0449c3df719d3de8c593d77bef3d652ec3d529e83d4cb273d3787e3d378633d342443ccd811,
  0x413b457411a91a411a8dd411395940a10c44063143406312140602374055c0e40273ae4017c7e401318940130f740109474010922400d478400418d3ffb3e83fcc2f43fc38a93fbf34a3fb2c2a3fa792a3f8632b,
  0x4420a52440c97f4402be243eab0a43e326a436640243661b0435724c434abf1434431b433d0bb433d09143332a74316aed4302aaa42b4c7642a8a2e429bbac421723e41e3b3541dc8ee41a28a841a288741991cb,
  0x45aeae645a7b5d456dc6d456c88d456c86a456b21c455f2414548c984545394451314245130e94507c7144e3b9644d42c044a42d8449eb8b447fb02447b38d44790c144740274471a774470c0f443eb2644323e6,
  0x4959a4a4928050492804c491897a491891d4907c3648e289748643ea48340fa47f3c8247eb13a47d7a6e47d79bc47b9a9f47ada2f47703f8474e438470f20446f581b46d60c946b543e46184ac45c431945c32ce,
  0x4d08cae4cb69b34c568c04c2e1714c113374bfe89a4b3b4ba4b1c4c34b110294b0fb054afba0e4ac3b074ab9c1c4a5a2a04a2fade49e92cf49c52b649b818149b811649b328849a639f499b03f496b9fb4969ba3,
  0x4f438f94f28cab4f254264edcb4b4ed6cad4ed22684ea2a504e810454e7f25f4e5ac5b4e448ea4e3b4a84e17b884e148074df0c474db2ca14d831774d831534d78a974d37c624d2e8084d27bde4d20c6e4d1ca42,
  0x511136450caac250c4b9250bda4350b6b0f5092473508908b507cb54506bc395038aba5032c775021c055021b4e5021a7e4fc1cb54fa23754fa12694fa0b404f9e17d4f9e1484f861584f860fd4f63c1d4f589d0,
  0x53d387153c5390539a39b53930b1538d3a9535d16f535d0d4533bb4553389be5330af1532347b53142e75311bc852ec30d52d082051d31ac51cf0d851b92cd51b808451b38175190209517e21a513ea1b513ac3d,
  0x57121d75704c23568f8ef565c3d35650b5e56283cc56211fc5604a3855fdc4655ae2d0559b397556c3ba55062fa54d498654d48e054c3c1654c39a65485c095425c9b541504f54150485404b1153e3c4d53d38b9,
  0x59531d959501995949bc55944864594297c58ff4b958c228f58b9c4358b0c795870bbb583f185583f0dc58368bc58368af5823170580705957ee15257d946057990c357990a05788073577c8f3573e1085733312,
  0x5c0e4075c0e1ae5bf089c5bdd2205bb917b5b978395b73c145b2cb485b2c9a85aebbe15ae12bb5aafc345a96be95a688545a6884b5a4914f5a490df5a2db815a2c2e05a238cd59fb21f599aaa5597a201596c1c3,
  0x5dda1f45db82be5d9419a5d9412c5d87c4a5d853255d7bb215d793df5d743495d741a55d25b3b5d259b55d11b745d0b39e5cea94d5cd14a45c9f3c25c8a2185c849ca5c838fc5c502175c364b15c189665c18932,
  0x609d1e0609c2b8606f800606ec88605ec1e6051a8d603a36d6025a8e5ffd9795fcf42b5fc82a85fbe2bd5fb63bc5f592675f553995f3f25e5f3a2395f1a1da5f00c865ede3595ed5a275ebb8935e9aab55e7641f,
  0x62e5a1e62dba5d62ce14a62ad8be62a825a627a2f76279c3a625e9c0623bbf76231a11622f89f622f894620cb2461f9a5761e911f61b203d61a194561603566140ad9611fca260fd20260e71d460bc15160bc0aa,
  0x64db1c764b71e764b6b2264b2c5864afc5364af1ee649b32e64922936485c746422a666414b7363eab1563e72d463da40163da34f63d830063bf3f463b8aef63668ca636686963471dd633fae5630c44162f005a,
  0x674f422673e9806711b6066fa35c66cab6c66c9b3466b9bbe669a3af6696c81667a8b7666a2e96669a06665d3f9663a9b8660b96165c645065b948f65443506539c35651a4b6650e36664e641364e627164e61b9,
  0x69301d1692628769132bf690b03a6906924690690568ef80468ea8ae68cd82d688b14e68830bf68830906867a9568518cb685186d683585c683148d680e42d67f91d267c223167bd03e67b31c1677693c6758b1f,
  0x6af09116ae32216ad6af36acc4bd6ab947f6aa498b6aa48f56a9c1196a9c0e16a979ed6a93b8a6a81b6f6a7995d6a7992569d7a9b69d529969cb36269b943269b508a69aa32c697018f6970137695f8d96930a62,
  0x6d64b0b6d1b4896d1aa3f6d021936d0215e6cf6bc16ce5b636cd40ab6cd406c6ccfa906c853316c602af6c401f36c252256c22c956c1f1eb6bee89e6bee8766bb316a6b9c3466b7eb556b598746b250cc6afc2d2,
  0x704cc7c703b3ab7025a2c6ff71906ff71366ff13e36f8ca336f812706f811ba6f5ea6c6f473d66f409566f2d9136f2d8ec6ed33fd6ec2be46e9cc8e6e8e10b6e8e0d66e30a496e272896e0646f6da02fc6d658c8,
  0x72d43d7726681e726180c725c3c4723f42171f689871f685e71e7b5a71e71f771ce0ce71b20ff7159411715927271591bb7148491712081c7115c047115b4c7115a80710101970ea06770d41db706802570604bb,
  0x75e12df75b223d75a849475a52fb759f493758822a756f8b57563c00755b31c75353a274dbb7e74da1cd74b58d3747caff74513c0740016e73d405b73c5c1a73953aa734bb43734ba6f734316572f487772da48b,
  0x774939d773d09d773cc277722296771916b770b29a77032d776fc43376c334776c31a976ad84976a6b5b76912357661a2b7654bd1764f8ac764f86876404457622982762291276170577617046760ba157606b28,
  0x7a050db79cd4be79bc835799d11879950997995062797ba587963ac9793c1f279228f278e1b6a78d0a1078be48c78bb9f178a819c787bbff781b24b77da1c677c72c1778181a7780cb37780b9c776110f77610ed,
  0x7c2d4407c133da7bfaa477bd118a7bd11677bce8b87bce8b07bb315a7b9f1b77b4daa27b4d16d7b4d0cf7ad59317ad58f67ad0c757aac9a07a9ea467a8e3877a6ba517a58a0f7a559607a2fb7a7a072057a05150,
  0x7fb52167fa01417f8dca97f569ce7e344487e290367d943dc7d8fb307d881647d461207d28c5f7d25c517d193827d16beb7cea1917ccdb367cb39757ca30037ca149e7c3c2d37c3086f
]

private def fiberData36 : List ℕ := [
  0x314a5102d62e80269be002579ff024e0d202478600246ba40234036019584d017286f0122aa40102c1a00ca2ad00bd0ef00a6ba200a241300a227100a21b90096c2400703550069956006585a0054447003c3c6,
  0x68589e06858760677c8605ce87d05ce85f05bf3df05a7a5a0585b62055c190055c1360516a0b04fc90904fc8d104e301e040611b040080403ee03e03cd49203c7b8c03b99da038118903810f70376351034e802,
  0x8d3c2708be3d408bba9a08a43dc088f8ce0886c950867aa708433d70837cac083228b0804b8907f632b07d416307d40f007b307c07992fe078887307759cb0771050077104c0757b3f074347e0715310069c1f1,
  0xae5a330aad1bf0aa81c20a714b70a682320a54cbc0a4e9520a37ca00a353070a329700a29bdb0a212090a1b3af0a0b8ea0a0932509eb81509e819309e815e099b19d098aa2109670ae091783909034af08f99ac,
  0xcd3b4b0cc92a30cbb8240cb307f0c8b28a0c56ab60c2a48d0c263e90c10bb00c07c540bfec4e0bdc8780bd9b750bb9c570bb93040bac1e10b96b6c0b943090b8c2e90b358b80b358b00b2a0370afca480af51b7,
  0xf2149e0f1f8c70f1f8850edbb010ec12bc0eb59500eb58db0e7d8570e7d8460dd52e20dd03e80dbd0930db81c60d9802b0d9613c0d859c80d812380d5e8e70d293c10d1415f0ced1fe0ce89fa0cd78a30cd7895,
  0x117789d10f521d10f49e510eaa2c10a78971091828108e33b108e1b5108a0eb1081ae51058a23102b08d102b06a10112ed0fd54730f94c2e0f874c10f772ca0f6bb720f6939d0f482b80f2c0200f27a180f22c1b,
  0x13de2f713bd1f013aa20e13748f21356b53132f482132c2c9132817a132811d131381613100b113100a213100751303a1112b6ca212b2c83124f1de122bbfc11ecc8e11e144b11ba8a911b432a118014d117ac7a,
  0x15873ff15864ba156f42815609f71555316154d0101547afd1534a0415158bd151587214e730814decc314d821514c2b1114a90011484377147eb9414769fb145a1df143ba4a143a30c143697814368e513eab5c,
  0x17671171748bbf1745ae4173faae173886517331d616d19bd16c29d216b43cf16b245616ae36016881c3168810e162a197161909616139fc1608a0715fe20515fd1c415df2a815bd38815b519915b2a0815a009b,
  0x1a48b811a2c95d1a2c9251a0bc1519d8a4919aa94319aa921199290a19521841949a7819499ab194413318e5c2b18d0a4718cc1201879318186123d1858081183c47d18334bb180d8de180d46917e8b401784229,
  0x1c472651c3e9571c3e8fe1c30bb11bfeb581bfca221be225c1bdd2d01bcd42c1bca1381bbb2421bae4a41b984191b548001b4ea301b480f31b31b8b1b311ed1b1f19f1afa4321ab82881a93ba11a6c13b1a6c0d0,
  0x1d9c35f1d9a3361d8f3911d8449c1d762e31d6aa531d6a1861d6a0e01d45b821d3ec531d1a93d1d1a8d51d198191d00b8a1cfc9ce1cf54311cd01871cd00f41cb49a11ca13521c8237a1c6da311c5845d1c4a384,
  0x20baca920509cd2035b86201a9ca1fdc3331fce43d1fce3cc1f8c1e91f834401f7bb8d1f6e07b1f6245a1f561731f561541f500551f151791f0e39a1ef792e1ef20121eca2821eb643b1eacb5d1e8da341e393aa,
  0x23b0c1023b0b4423b0a73239888a235b36e23543bb22f912922a93592286a96224137822301c0222dc5921cd84121c308621c3079217391f211a98021023b22100ae020f720a20d2ae720d132020c981120c9809,
  0x2705982270591226c00c226c00a426a99062677a45266283d25e186625d2bda25c0345254921a2547474251e303250c3d3250c35e24f98b624ebab924e4bae24c646024bc368245c01d244c264242805923dd038,
  0x2a459832a1ca592a193632a1742329bf0cd29bd26929bba8e29a18c5299f3c52970b6a293f43728ea3c9289ea2b2891b1c284303b282e4c2282702e27fd88b27e91cf27db4c427ce28d27a8c7127a82f82766a54,
  0x2c580ed2c148ab2c1486c2c02bc82c010c62c010892bfb4212bf59072bf183f2be8b192be74a82bd52ea2bb2c8c2b85bb92b553982b551a02b4dc2f2afac082afaa7f2afa9af2af33642af1bf12ab0bc02a8043e,
  0x2e063052e044b52dc3bf72dafa6c2d969612d8d9a32d8524f2d8144c2d62aaa2d5eb762d3411a2d340dd2d29bf32d0abf82cfa8a12ce5c002cd7b002ccb1712ca6cb02c961e82c6da982c6a95a2c5eabe2c5810f,
  0x30899e630842d43078bf5306b3cb30532c1304c294301c864300aa6e300a9bc2fd2a3b2fcf2df2fb13d92f9eb652f7e16c2f3d4972f31c0a2ee80d92eda3352ea637e2e440fa2e348062e2f8bc2e2f8af2e08b79,
  0x32d4ae632c6cb432b616e32b43803275b14325e46b325d955325d8fb324396a3236c4f322c26231f5c75319c49a318497431848e4316d261314c96d314c8cf3134b0e30fc95b30fc92730d04bd30a2a4c309a02d,
  0x369c9b8367c975367b3ce364c1ee364bc1c362b8b9362b87135b03b43558b413558a74351b1b334f59f334a69f9346e3eb344f9f2343120c34293673403b0233d32c833c52af33a634733a61a93378ba0333ba1c,
  0x390b87a38a217d38a2148389e030389a3b5388dc42388c4bf38779be383912a3807c8738020cb380206d38011a237d4a68378f32c3770111374494c37449143738ade3718be63710b9c370f496370e37336c33a9,
  0x3b2fbd53b2bb873b0ec6f3afc37d3ade36b3ab61eb3aa40d33a7d13a3a423ad3a26b393a26a8339fc30b39efcae39ea0b539e136639ac31d39a7b7139984b3396c31a395f21439591ea392681c390e22f390b882,
  0x3e5a2263df440d3df433a3df42843d9fa9b3d86c013d86b4f3d724a53d71a583d1029c3d038583d0384a3cf91643cd6a603cbba7c3cb841d3cb72fc3c5131b3c0c9b23bed2553b8b4903b833c33b5820f3b464aa,
  0x40ffa6640e924640dd4a740cc2c04079b6d406aada406082540541924038976403891e401c8a7401c8833feabe13fe38e23fd4bf03fb401a3f81b9b3f810563f810423f3ab833ec518b3ec50f53eb108f3e6219c,
  0x437e023437d22e437b01b4363b3843639b6433791c4336c5242fbbc742d248542870804274abd423cab24229a03421437f41f384941db02741d1c5e41ba0d7417a1c941711264171103417033c41701b4412999e,
  0x45e4acb45e39f645de48845d0aba45c5c4145802934579c6745463a74510b4a44d148b44b846644b182144a20d8449a276446abe3444ec99443f1cc442b43a43d842043caaa143c7ca343c348a439a8a64397430,
  0x480acb9480698d47dfa3647a7ba3478809a476b9c5476000d476000b4736411473627247361bb4735045472aac24720852472084347192bb471213147120f647080ee46b494e46b100c46948fc468baf24600323,
  0x4a82bdd4a661884a661694a529d94a1300749d6ac749c40e6495d9e04957115493b3f24925c6a4905ad348b9a3548a5040489bb274880b56487bc7c48778ad486b2d1485b29d48450c9483a098483a05e481640f,
  0x4d7f3614cfca174cf32414ce0ad84ce03504c8d0b24c6db134c6b2814c41acc4c369964c369024bf32b14bd4c344bc83ca4b9d2404b890ba4b5745f4b3c8c34b3c8a04b29ac54b02c0c4b02b3d4b02a854afc2f5,
  0x4ffb27d4ffb1b14fef45c4fe92ec4fc1c914faf4094f6dafb4f4d8174f1ea704f1e9ba4ede4444eda9d54ece8e34ecaa4d4e3b2864e320c04e1e2ab4e0796b4df925f4de014a4dd72254dd68514dccbf64d8397c,
  0x52213425221275522025052184ad520ecb2519bb8e519721f5156a63514f1a4513004f513004850c140b50c133e50bc96f50bc8d450b02d550ad47850ac49b507d159507c874504e19850471455022ad74ffb406,
  0x53efc6c53d3a3a53c78c153c114253c10e953ac00e5373a06536f9c752ef11352ef0ec52c53f952b08a852b088752a99dc5278393527642a526eb70526407e52640635230acd522e04e522e0445227bfd5221412,
  0x568740e5681924568190556763245634c7b55e912f55e90f855e04a155db15855db0fd55b941755b927a55b91a7555ebac5552abf552e3e2550632f5501a4e54d847954cb1d85493b265487034541b20d540d128,
  0x58a52b3587b118584c97f5846c2658423955828c485810403581034d57c742d5760a6b574102a573e8be5721c46571840757181ae570cbea5707b8f56d23b756ce0b356ce05d56c5b4856c59a856bd92356bd901,
  0x5c0899b5c0892b5bd1a915ba94395b4bc025b4b9b05b1ba195ab64055ab634e5ab627e5a93bd05a4a24b5a48b0d5a4131f59e83fb59e222759dda5d59dc2b759d790c597d37b590933158f1aff58e5a8c58c8ba8,
  0x5e0c2015db5a285d9a8ff5d78c705d700ca5d700695d441d75d4418c5d3d8bf5d3d8905d232675d060535d060475cbc44a5cb3b325ca643c5c93c935c8cc255c8513e5c702a65c629665c629325c3126d5c2885c,
  0x61c419561c415c61a0b1e61853f46175bc2614739060bec3f60b893f608b9725fcc2435fa909c5fa79db5fa44435f8dc805f7dbe55f37bbc5f1fc365ef40845ee29815ee29165ed729e5e883b35e35c845e20b54,
  0x64d428f64c2bba64ac8316486ad2645d2db643616564162dd63ed42263e398563e38dc63bb47663a6a2063883a56385b9f634fc6e634f202633caf962edbec62dd088626a8ac626a868625e32d6221c8f61cd9f4,
  0x667441666741a66665c14665ba3c665a224665a194665a104663cb0f663ba3766263216619803661047265ef2d665ec89f65ec89465ec82665c00b465c006165ab951657a0c4655f349655f1a565053cd64d498e,
  0x684e03a684ccb868410a568233bd681824467e3c8967d12f667c208e67a42eb67a2a1b678c3d1677ebb8674a1356749b22674525e673b3e46735c4966faacf66f006b66d849f66c443866bc3296680a566675a3e,
  0x6b0446d6adbc336aa5c046aa5b4c6aa5a806a8db976a7d2956a74b156a1a03c69cfc6169a88926979cab6974a7b696297e696294469543d2692239e692229969222576917bed68e0b6968a9a2d687d8aa6870481,
  0x6cff80a6cee1686cee1306cebb576cbd35a6cb50996cb50626ca91626ca90f16ca5c356ca23996c7bc7f6c734636c5a35b6c1fb126be90226bd21d16bd12976bcfaef6bc108c6bc106e6ba9b376b8f2a06b181e2,
  0x70512ce70429f5700232e6fe39196fe38e16fad8136f97c506f272b06f0b1d36ef1bfe6ede9476ede9226ed825b6ed2a896e90c556e829916e7d0186e71af36e4fac36e154b16dc217b6d6bc1e6d5022a6cff80f,
  0x71f50b771dd1ad71b7c9471b5b17717abbe717a3ee7176b437176a6f71752a271543c4714a1d4712cc62711f21270f721070d738570bbafa70b714f70b70df70b51ec70ada1e7096a9f708692d706544d705f0da,
  0x74e346474b814974b094074ad3d674a349d7496418749627974961aa74272f473c0aac73b5adc73334c0733298f733293772df3de72cc03572c801f72b52a572a9b96729bc5b724b0bb724b0917218bab71f582c,
  0x7755c45774e10d76f29f876f0c687691af17672b4676701d076548057653c297650b06764c14b764c110761687075e40087554cb67548ba6753c029752c213750dab575042c674fdaf074ef36f74ed2ee74e4239,
  0x7a0196079eb94179bb9dd79ac85b7973a77795fa907954108790c2b479051e378b447778af37c78a4292789aa6a789113978681fd782e23f7816c58781428777e820077ca1e477c190b77c18d67780054778004b,
  0x7c6c3927c5119a7c5112c7c403fa7c262d97c233747c22c657c1d8cc7c028c87c022a97bfcac47bd68f97bbb8777b84ca67aeac987abc4517aac3e77a961007a802167a3d3b67a363287a209777a209537a1d832,
  0x7ffba527fcbc1f7f7d1c17f4b9ef7f471e77f45b307f271347e5b4be7e3d02f7deeb347dcf8677d81bd87d511467d510e87d0c8147d058337cbe98a7cbe9677cb3ae17cb23ef7c7730a
]

private def fiberData37 : List ℕ := [
  0x2a6c5f02a694202a68e902a23de026341d0214bf101e420c01db25f01abac3019e265019ac10019ab44019aa730170829016f85a0167b07015fbb201448be01082a500f39e100df82500a8ade0031ae70014a8d,
  0x524c5304d003704c208e0459b72042ec07042e9ae04133fd03bc46a039d42e039a35c038b2960389c180389a7903899aa0386a5e037b2e103533810347a50033a10b033a0d602f5b4a02c325902c24b202a6c7e,
  0x798c710784b24075a9fe072e323064d961064b119064b0e1062687d062685f060cc4b0605c3705e843405d403205ac9c205a441b059b9f5059741a054a166054a132054308b05370a80537087053347305262c4,
  0xa2b30209d84b409d4b980996cac094b195094b15c09440c70944085093f8c4090503c0904b8208f0a1708aa8f2089c941086b2b008152ff081131107e128907c11ad07b8ac807ae06007a99e207a78f9079ebfc,
  0xc230300bde2d40bd74b10bc43660bc148d0b980c30b980a00b614010b6134f0b5940b0b5933e0b021e80af9b0a0af68160af08b30af085d0ae22900ae02370addb5e0a9f0a70a9f0830a953f30a861b20a5cbd5,
  0xdf82560dee0ab0dee06c0de19490da53e90d9714f0d970df0d944870d84b180d68bd60d5206b0d271a30d08c6b0d07c130d07a710d079b90ceaa040ce1cb90cd88170ca52c90c9c2ad0c8714e0c563b80c351e3,
  0x10deca210a949d109b3f7109813e109420a108f3e21057c0e1037bab102c218100ec06100ea7d100e9b10fec3d00fb4c1e0fb12bf0fac16f0fac0d40f5ca270f4643e0eefa0d0ec1a5a0ea3a990e682e60e271d7,
  0x13fdb1e13e8c9c13bcc2d13b64a013a33e1139e223137b01d13790651358aec135821913334a512f2b97125dbef12532ea124c44311f9b8411ee18d11b1c0c11b1b3d11b1a85113914a11342ba10fc2e510f6c3a,
  0x16ecaca16c483516adb37162ea151606c171606a7a16069a715de42f15a38411562ac2150336b14d3c4814cc08d14cc06a14c419b14c412b149109914910621480834144eaef144120f142531d141698614168e0,
  0x189cb7d189590f18958ed188590d1870a2d184baf31832040182d3c91802baf17e79d517e0a2a17ad85517ad13517a6a9117a5c8017a433f177a18a177a1671742a42172f09e172f07617260a917232f016ff0d2,
  0x1a581f81a479511a3aa461a2f9d81a0b00219f2bf919f13d919edafe19d229a19c3aa319c02fb19b6c52199d1561986c09197540a196f0bd196f072192383619182dc190a43618f702b18eb9ce18d02bb18cc9c4,
  0x1cc111c1c970b71c6d2941c66a771c4d8ee1c430571c430461bd22df1bd03cd1bc23031bac43d1ba5b771b9830b1b924821b60a281b3d0931b1daf71b094301b000cd1aaf18b1aaf0f51a938c61a938891a8638b,
  0x1f479da1f403fe1f3bb8e1f041c81ef61c01ee02521ed5a001ebf3f41eb023e1e709551e708fb1e6a0aa1e4a8491e41b701e1221e1e083251dcc0e71da23901d8cc981d1b9501d1b8db1cc707f1cc119a1cc112c,
  0x21a3930216e2e821623aa215a4842145adb213a143213a12121363a6212a1f221182c1211710820fbaa2208f882208f87a203f2e32039bff20079e51fe7abe1f8f9c51f703c71f6d3891f5cb6e1f508501f5084c,
  0x247aa8f2463c6724314af238042423671df22d34a722d1a4a22c197522b047922913132250c54224f811224f809223d09f223d0942229ad7222646621f017321f015421e923b21b22a921af16c21aebc521a3968,
  0x270bba52707a1a26bb18e26ba0b826ba0b026a991f268fa472651b8c262fb5326211dc260842325d4be325ceb9d25c882e25b10c9259c109259c0d125829182566bb325521ed25203e024f548624e801b249dc7d,
  0x29f8a2f29f59cc29b99e629ac2a7298aad62967b83293e34b293848f29310c229310a428f1afa28be32228ab3c3287dc75285fa9e280e9de27cdc2027c2b4327c2a6f27a297a27a291d2762ad327212b9270cb80,
  0x2bfe0ec2bd3a9f2bcd0c12bc701f2bc44ab2b94a4e2b8d3102b7b8562b7b8422b78b602b4f3b02b4b9d32b0a9292ae02142ad33a22ac6c322aa699e2aa5ac52a9eb5b2a923a42a581d12a0c4912a0022e29fd0c5,
  0x2db6b052d9c3562d85c042d85b4c2d85a802d61bbf2d424352d1b20e2d0315f2cf6bae2cf33f22cbaad12c951f72c8aa312c7c3452c6a2542c5c0ef2c52a4c2c43b262c3d36c2c3c8842c3ba092c1e47b2bfe113,
  0x302eb49302e9a5302b18c2fdec452fcd46e2fc994d2fb689c2f8d3162f452382f3944f2f28bcf2f20aab2f1b00d2f1b00b2f019fa2ef9b992ee14222e951dd2e873292e72aed2e5288a2e1f36d2dd93682dd41a1,
  0x325b8d5321abee321208c321206e32100bb32100913201b0031db0d931d5c78313fc7f312db65310bb5130fe06630b5bea30b0490308b288308b21230790ac307906830773eb307411b30710b63057b62304fc33,
  0x34df3e834dba6a34cd1a034aeb9a34ad3be3456a7b34420923426c1634269a6342045d33cc97233bb31233a9421337d97f336922233663d8335b073331c924331c905330e286330519732a39c9327103d325b93d,
  0x36b6b5436b12f63688abd3680980364301236389913622373360333435f7b4635ec93135ec8f635cf96a35aa2ae35a8a3d3572039356e92a3565282352ec76352d1cf350db283507077350284d34f8ab434e9a4b,
  0x3a0bc8839ebbd739e18c039abc5539841ee3934cae391846138ef0a538a71b8386f89738512af382c495381344a381111137cba4537b427837b41ab37b323337903b7378e1a2378c450374f2b8371e9f036e2ca6,
  0x3c8dbca3c163043bf091a3bf08dd3be7c5a3be7ab23bc33743bbe4383b469a43b403db3b2793c3b08c4d3ae61463ae60e83ad743f3a7dc973a7d2ac3a54c723a368003a2fbe53a21bd33a1e2cb3a148263a0c400,
  0x3fc8bc83faac633f9cbb43f499d93ef912d3ed339f3ea81263ea81033e48cc13e193a93e0bcb73df41333db61883db61693d9b1473d9b1223d8f3c43d88bc23d461593d16a3a3d1401a3cc52343ca23d43c902f5,
  0x42831234283101426642942633bc424432e4224c3c41e735941e196e41c2c8e41b7361416a9bd40aca8e40a8bb940a23a3409f178409f0e54082998407f0014079b95404b17b401f90640123bb400b8da3fd4cbf,
  0x45ef80445eda5345e812f45e80f845e60d845d0464458e24d45183d144f63ad44c6a67446a306444822544384b643d5c4c43b497d43b4948439a17c438e0c8437ec59437b25c4378b52436530142dd00e42b1492,
  0x485c0bf485c090485513b48550d048408ea4832493480193447cd02847c420b47bf3ce474e01846ee98246ee91246ebba046d9c1c4677999466e19f4660b3c46609b44658b85464f270464f1ba46173084607b20,
  0x4afdcbc4abeb1a4ab10fa4aa2b354a9737a4a901ca4a764854a691764a6911e4a651774a651534a45a414a191e449ec9d449cc27c493d47c493409b48e4a3548d5ac048ae2a048a09e04895c2a488b003487b1ec,
  0x4db38744daeafc4d7829c4d5caee4d5221d4d39af24d30c6c4d04c5e4cf14944ce5b1c4cb39cd4c8b2d24c8899d4c29c414c161f44c0d10e4beb2054b9f0f34b8b1394b3c3094b3b9cb4b1e1f14b14c604b070ff,
  0x503626c5025ae9501c22b501ac96500d0bc500d0af500c0ae4fbc3364fb207e4fb20634f93ab14f57af94f55cc24f44ca84f4049f4f0707c4eeaa244ea81944ea81044ea52dd4df0be44dee1714dddbcc4dbf415,
  0x5366a69534b10a5332427531888f5310b2c52edb9c52a934852a91a85299a1b526e23c52563f05225938521500c5213854521384b52080235201ba851bb80551b6160517c4a1517b3b650c100850b731b50b6255,
  0x55cac39557b244556649a555910755568ad554644255341d6551e84f551e848551203354ee1b754e0a8b54c7bed54bcb765497207547a239542f338542f1b654253fb5417a1f539b070539a32a53993b5538a4b5,
  0x584f83a58444145836c2b582599c581f3da57fbb1957fb9f357eb49b57c4be7578e0e25768ad8575a1d05702a5156f1ae4566922c5659ad05643cba5630c56562ab39562aa8356148e355ecb2b55dc3f555cb140,
  0x5abeb695ab10215a911855a910dc5a324085a3227f5a321af59f822659b0b7b59a4b7f59a2cbe59958a65955b2f59504c4594947a5942bfa5916c1f58f82a1589e05c589b9bf58940885882355587c8275874298,
  0x5c9c0ca5c9c0695c9b0d35c42a1c5c3c0805bed2485beb9c35be1bc05bb8b585bb684e5bb68445b9bc815b9540f5b720b15b6cb275b5c82c5b4c3df5b4a8245b44a215b440205b1c29b5af0c5b5ae62035ac4acf,
  0x5faeaf85fa59925fa42d55f910d75f734465f038535f038475edc17e5edc1445e95cc05e801875e800f45e6e4475de62b55d8c25d5d8b1795d882c75d640b55d28b5a5d208e65d1128a5cee15d5cee1255cd4ada,
  0x62461846239ace621839462084a461fcb5761f493f61e4a6661d921661d8b7961d594b61d591061af03e61a199061a1936619916d61990cf61931ff60f343b60b382d60b0b4160b0a74608d8ce6067145604426b,
  0x64da9b364c13f66470b96645aacd642f193642f15e642689d63bdcbd639a25863994ad63849706382aaa635ba9d63560eb632017463200e4631b0a1631045c63048cc62f129262ce01462ac4bb6299260627fafd,
  0x676c9be6739295673925767299f966b1a816680444667eb92667a268666b2a8665c98366524836625c8b660712e65ec96465d7b8d65c3cb36548a97654232165211f66505a0264eaaa464dd41164dd27264dd1bb,
  0x6a12b7869ed41269ed34269ed27569d323069453676944cc3691c9ea68d1b1568c8cb068bfa9368bd16268bd0f1689d086689d079685dc74684833b68481b5684688167f32d967e806767a34b8677a0b9677a071,
  0x6d221e96cde2636cc50196ca90066c9c8516c608136c4c0ba6c249656c2183f6c212646c0a1636c0a0f06bc31c66bb901c6b8ba6e6b8b9bc6b4135d6b3816b6b102296af839b6ae23866a96bf86a8f9526a41333,
  0x707924970592b7704739e702da437008bc66fd7ba76fc71176fc68cb6fc686d6fa91eb6fa6b7e6f714496f3601e6ee81fb6e5700f6e5700a6e34c286e0818f6e081376dbe1966dbe1026d5c3176d483916d32059,
  0x734d84573402eb72f936372ecc4072cd85272cd84372b1b50728c2c672802a672239c171fbc3171bc94c71bc91471a89c771a30a371a30957189ca3716c403716c34d715222070d001570b31d27089c51707b1ef,
  0x7537b0d751c37574b820674a9ae074a840d74a833a74a8284749e46d749d426746d8647450314745015774500fe7437acc7437387741bc1973e326d73d7a0873a793a7395bdc738115873810fd737b499735624f,
  0x7710a8c76ff32d76fbbec76fb8b276b58a276b587576a4a76766e4aa7656c707639058763904a761c03b761a9db7617b8a761630c761346275f22f475e887875c40de758e82f756b85b75651ac755c3dd7554bbd,
  0x78f536a78e4b4078cb3a178b007b78862e27862c057862b4e7862a7e784a2b67849b717833abc7820a6177ed46977e88fc77d695b77d692777c3b0e77c033077a3c9e77942f1777009a772f2407726038771fa01,
  0x7bdaa877bc83d27bada627b94c777b9248a7b5f1007b0d3cb7af68b47af68617aeab317aca9157aa1c2c7a97ab37a820077a643ac7a61c8c7a1c02279dac4e799e9e7798d4a979600967959c57792fbe6791a31f,
  0x7e1695a7e131fc7dfdb7c7df206f7ddca137ddb2367dda2117db73647d9b2107d80c257d5e38f7d5b1817d5b1167d59bba7d571207d4a30f7d27c687d0ca3f7ca30317c199897c198f77bfec027bfe9b07be1010,
  0x7fd7bb17fca90c7fc0a5b7fba4657fb43c17f9a46f7f9a2327f801fd7f753477f751a97f68c587f4cb887f43b937f23b5f7f148987f1485e7ef7c897eee36f7e8602a7e84b327e37128
]

private def fiberData38 : List ℕ := [
  0x22eafc01c993801bcacf01b645c01b0b9a019c06f019b185019b0dc013ab3201142570102c150100bd300d015d00d012500cba0c00b91f800b4cb900ae21e00a247900991240099105007748400693820031324,
  0x4aca3504a8aa804a5015049cbee048ebbe0417aa60409b3103eeb4903ee9a503e535e03c1b7403279c10324193032415e0300a8f02f08be02eaa0b02b387d02b385f02a2133028eca80241b360239b600234c28,
  0x7554c2073b25b072fc8806ed4ac06e946e06cc26406c8a11068a057068a04606872810686b7206818e606619e506323d906083fb05c8a2e05b694705b692205b202205acc37056ecb305608320559ca9054b2ac,
  0x9b31a60975cbe0968248093b43909371e909312b1092786608f9ab308ea46d08e906408e430708bb14b08bb11008b4a410888354084b345084630908072b807f60de07f542707a4392077a150077a0db07738a9,
  0xc048d80bd72a30ba63d80ba13cd0b991260b991030b728000b5989c0b544210b2501f0b1208b0ae52fe0ab7ae60ab5bfd0aa10c80a304a60a2b2990a289720a069610a051460a050e809fc49d09f103409b3416,
  0xde62c70dd98ba0dafbcb0da2c710d91bd50d873200d6b86b0d5594f0d558df0d53a380d1226d0ccb2160cb1ae00c9b04f0c9b0480c7180d0c7180b0c6715b0c671270c60c440c5c2e90c59b060c310a10c2ea63,
  0x10f1c3e10e6a1a10bcc0310bcb4d10afbf71083bc2107bb75105e19b105e12b0ff9a8b0fe034b0fcd9400fcc3650fbdc7d0fa0ad50f3897f0f074490e7c8740e722000e332210e329fa0e1d21f0df79d00df240f,
  0x13cb2e313c836b13c5b8c13673f41341368133d3ff130aa6812dd1d812af42a1283c971281abe127f2fa126a48612609cf125e45e120421d11d2be511aab37118d959114f402114f1b01143aa71122965111888f,
  0x15ec17115ea10b15ea0d615c823015b297d15b294815a607b1590afb1537247152908d152906a1526a031505a0d1502166150213214a4b2314a29a0148829d14462e4143d3a4143622d142b38f13ef14d13d9400,
  0x192f8c01925a05191f9ee190a939189fb9518898ea18560cb185606d184426c183f4bf183c25117cd2ec17b989b17b00a517a5c68178fc8c1746bb2171ac6416f60031653c701652c5a1636396162cb10160490d,
  0x1c9b0211c6daff1c113781bf6a141be3b041bb28c51b821f71b6246b1b4a0b71b0a1fe1aee4091ab80da1a961ef1a8dbbc1a7dc521a671e11a3527719ea4b719e405019e404c19a42e11983c62194f9801933a86,
  0x1e79b521e691911e2b0581e2b04a1e17b221e0f3e81ddf19c1dd62131db702a1db30c91db0b561d9e8161d859d71d859781d858e51d41b731d321c41d0009e1d000761cf130e1ce74891ce0a5e1ca591a1ca58dd,
  0x20edaf920ce32920a615620a2a54209eaf72091cbb206d19e202b2b62022b15201db5d200ab941fc31c01fa3c551fa14231f7eb621f379f91f278ce1f212881f1c2df1ef815f1eac87e1eac8631ea79b71e8d873,
  0x23f1c8e23be40c23be33d23be28523654a423554752325af2230e31122a303c22a216c227645322759772275953224b9ad223dcad21ea96b21bd9e021b9cc321b609821b605e21aeb1221a8884211faef20f336d,
  0x271296d27128cf26ca44226b22a4265932525f1a4a25ca380256e83d2569a2c25542f025399e8253436c251d11724f217c24e2c9e24dc3b124c833c24c81b424b5298248b463246823b2455bc92441a4e2440beb,
  0x295f93d295f8d5293293b29328d02924b6628fa9ce28dd33928dd28328a69ca288d8aa285639928512972834c7a281227627fbbba27f3bb727e421527da96a27c68e22789369277803027239342721a4227142f4,
  0x2c4026e2c401bc2c222b22c1c80c2bde1982b9fb002b922d72b64bea2b5147c2b213032afd9a22abec722aa84612a5a1eb2a5812a2a43aea2a2f03b2a2cc582a1cb2629fda5f29d607829d32bb29bac6c299eba1,
  0x2f7527c2f6214c2f621142f20a222f0cc342eb43ab2e809c52e7f2cd2e0ba2b2d85a282d7ec172d7ea7a2d7e9a72d249e32d1b1582d1b0fd2cfd3462cf89d62ceaaae2cbc1902cbc1362c93a942c779bd2c5dbb8,
  0x324ac04324ab4c324aa803242ade32408b832408b03231151321d233320c83831d7065318e1be310a32a30f73e130cc44d3096302308ac3a305791930578e1305628d30490ae301f899301f8622f9304e2f93044,
  0x34588d9344b08e342542b340e1dc33c69df33a288a3363287335943f334514233450e93317c013317b4f331241233123423312275330130532fecb532db97b32ce02d32c518c32890ef327bbdb32662f332552af,
  0x3686af5366a918362b9d43625b0a36224a536161c636031ac35ec3b535ec16335ec0f035e636f35df26635cd262357aa3f354347f34f225534e822634d249134cec4c34bcc1334bca7134bc9b9347f98f347f937,
  0x38e54ba38ba81c388b9793882b333846b1f382d3b9380410938040d137efa6937eca963784a4b376c29c373c9153720188372016937028c337028a036ecb1b36ca14936c489636c0ba736a4b8e369ec503698a92,
  0x3c124813bee90f3bee8ed3bbd3f63bb84943b8c2ee3b633553b5e91b3b2d2e83b2b4763ae53903ac89643aa5b1439ec02e3965438395b108395a8bc395a8af393f955393f8fb392744b38f5ac538f42cb38e9457,
  0x3e4c3de3e2f1ed3e2519a3e2512c3dc00183d9f12f3d9f0f83d8016f3d800d43d32ab03d25bda3d1126a3cc63343ca54063ca527d3ca51b13c904543c824653c698863c698793c50b9b3c4ebf03c458973c22845,
  0x40183fa400f14e3ffea393ff7cb63fefba63fde1f63fc73193fc4bb63fac2a13f741e73f70ba03f3e0ac3f3e0683f3a89d3ee9c933eb63f83eaa3303e8e8bd3e8e8723e8a3a23e649f43e629733e629543e4e28c,
  0x421b807420e97041ffbec41bd4b141ac0d2417b962417b8f1416218a416216741334a3412cab44126410412634441262734122a3740f8bae40da1fc40d2bc440c8b4340c8a6f40c341f40b0209408546740523a9,
  0x446b2ba445ec564420405442034e442027e43f090043e799743d38814358a014344b584324c9b431634043068ad43039a442f937f42ea3ed42e9152429e8b5428e049425e21c425d91f425c30142449834227c51,
  0x4758aeb474f477474a00e47479d5471181a46fb88046f088c46f086e46ce18946ce0f746cbaf146cb3b446a83fc4690968469093046592c246118e345b5bc045a38fc455d35c452c45d44ce07044a9227448f429,
  0x4a1700549dba4449a2a434970b8349659de494b0c2494b0a44941920493d31a49348bf4934890492f2294916c2f491543248d607c489f8a8489f887489b49548604b048490f9484902b47c081347912a94759092,
  0x4c3a0a64bee3d24be6ac34bd34474bbdbe74bbacbd4b6c9844b502cc4b332704b331ba4b02a104ac89f34abdbe34ab03ef4a9ea674a928ca4a928694a630594a4d2ce4a482a54a444354a3898e4a23b084a231fb,
  0x4fd1a0e4f9130d4f6a23d4f420cd4f133fe4eff40a4eee4414ee4b284ec40274ea283f4e8e18d4e722b94e12c3d4dec2c44de13a34dba9da4d4c3d14d25c2c4d141bf4d0b12e4c95baf4c6ec9c4c449434c44921,
  0x529db1c5270223526481e5250b86524ec0d524eb3a524ea845237ba55224b165223aad51c8bcc517db97515d0d3514d32b513244f510e25250cb3f950c5b7650b22c85088c82505d4745041c454ff0b854fdab9c,
  0x556819d55559995550480554c3c155422d254be32c54b2a04548785c5458abc54401e254051e653bf3dd53b942553aea5d538a8ff537d1e4532c4465321abf531c16e52edc0852eda7f52ed9af52eb47e52e641e,
  0x58e43f558cac2458a342e587c82c586a1cd58232d4582120657a437957a003e571143b56c4055568d93f5668194566810456610205618b0f56113df560bb98560449256041d3560024655d838b55b903a557e2d0,
  0x5b294875b27c4e5b219b25b128eb5ae20415abe9065aacbe25aa9b645aa62c65a5e0b45a5e0615a4f1fd5a253575a23a175a0680159c61db595e8885941ae2594134859411a859293d0590b1f058ef4ab58e81c8,
  0x5d353f25d17bca5d05b615d002535cf2c1a5cb3b875cb31745cb30e45ca51d15c95add5c94c8a5c7f2895c7dc195c6a9135c6a8ec5c689d25c65b7a5c2c2245c13cb45c0c3aa5c04be95bb730b5b8a4b85b3ba2a,
  0x5f2926b5f15a4d5f029605edba585ed1b775ec2c695eb98ab5eb986c5e632e75e384435e2f3e65e251235e251015ddfbc55dc6a315d6523a5d62cc05d593885d533415d532745d50ab75d4925a5d480295d3629a,
  0x612d293611cc6f6111036610f3b360f001d6094259607f2fd603e260603313c60300a36030095601ab8d600a45f5ffa4aa5faa0315fa98265fa48cc5f9717a5f9711d5f6e41c5f6b47b5f52b8a5f4bad65f330e7,
  0x638d1aa636db9e63681c7636615a631ccc1631a2206300bcf62ffb1862eac9062cb9b362b19926287aab627ab716265b91620a41d620935061ddc3061a237e618380f618380a618246061810b661600356159a45,
  0x65002f864feb5f64f92c064f72b564e78bb64e789164d518264d511264c984064c42dc6499c1b648e810648ca956414945641190e63f39f263e8c3663e528e63dbb8163d126563bca2563972d8638d418638d279,
  0x6903be468df12d68b2496688148d68593ac67fd80267f2ca767e937b6752a566751928670081466d6b2766a8a496674291665ebad66161f166069c965ce10c65accbc659aa4f659593e6574bd76540bc66508b2f,
  0x6b1c1766b1c11e6b0531d6af1bd46a8e4406a52a3c6a339756a1335b6a0a9ec69fa2d969e9b5a69c499669c490269878336986bb0697c8046977466697140b697133e695bc59692f48f6927232692620f691e367,
  0x6da2caf6d7f02f6d6a1076d610b26d04c8b6ce6a196cd522f6ca7c5b6ca33c86ca246a6c830ee6c5a39f6c4a36e6c3824c6c2f0246c2bbbd6c158116c158096c06b896c05a9b6bf50196ba94226b9f1a36b862d1,
  0x6fa50536fa50476f8ba076f550c76f550856f38aed6f353516f32b3f6eed9416ec6b636eaeb136e782346e748516e5a8c66e5a8896e43a366e423bb6e2a4076e2a1ae6e11a7b6e0dac16df51296de640e6dd69b8,
  0x7253825723bbc372100a2721007571ea44a71e0bce719b0d7717cc147166b2e70e917e70e914470e714a70d205270d204370bb1d970b92db70a785b709726170624c4706084d7025c986ffd9956ffd95c6fc89ff,
  0x74e442d7484202747631e74748f27461aca7447c99744029073fa19f73cb1cb73c209f73c2094738e485738915773890fe7371b7d73248f372f623e72ecbbf72b328a72b235972ac8087282828725a3847259426,
  0x774e34a7706a7877069ab770425077041a176f62c97690067768f882768f87a766937c765311c763330c7626c3c75f743375dc01275ba10a75b739375824ae755bb47755b9a97543a1275159c275012aa74f3877,
  0x79dd1c379aa4a179a0bdc796929f79382da792b13578b403978b1abd78b101b7899017788609a788233878821b6785b4a0785933b78591b577fb00677ad13177ad0f677a61dd779d282779aaf6779a49f7791321,
  0x7c7220a7c6b1f57c190fa7c189cc7bfb4117bfb2727bfb1bb7bea2d37bcb4b27badc737b554207b2d3177b200937b01a9e7af00a77af00837ae28377ad33357abf8567abf8427aba8c17a818237a68a187a2cae5,
  0x7df984b7df73707df51817df51167df139d7dcebf37dc6ca27d6a1867d6a0e07d604487d16b2d7cf425c7cf218b7cf20f57cd4bf17cd31877cd30f47cc23537cb60b37cb605d7caf2407c9036a7c8793a7c8149a,
  0x7febc317fea8b97fea8717fde8607fd787f7fce05a7f95a087f933d67f8c2a27f88a1b7f85be07f844787f6c3c77f5e2a07f4a1117ea5ba87e7f4837e5d8b17e4d0c47e389ea7df9854
]

private def fiberData39 : List ℕ := [
  0x3208e40301c9602d328902ac9b7025ec73025cb9d024001601b541301b527101b51b901b512a01b4b5d01b424801af0c901a9b60019e3750156979010003600f342100e52da0090a2d008b0ef00370ee002c365,
  0x6524ad0619947061992205f597505e126605d138005abc3d056baf6053a1ef050d943050d92105032d504d9c7604aca3a048cc0e0487a9e04614270435c5c042d277041c28103f2cac03e3bb8032127c0320974,
  0x908cbe08fab7308e380e08721be08539de085241b083642308188d207f34c307ca3a607ae1c40799028076eaa7075ab09071caa3070f80606d003e06ab9d006ab29206a81e4067c1c6066fa97066c2f3065da4d,
  0xbdd94a0bdba8b0b8daac0b8c2490b40c050b40b4e0b40a7e0b26bce0ae545f0ac83f80aaf3880a3ea9b09e525709db45b09b0a5d09a040209a01b0097c3f0094f0c40945c3e094510f09450ed09441810944116,
  0xf1d21b0eb49860eb48e00e8ec900e8726e0e871bc0e612500e3747d0e2aa760e1d90c0dcf3770d83c7f0d83b940d66b290d23b4b0d1423c0cd5a230cad9e20ca016c0c903030c829dc0c720240c5d16e0bf52c3,
  0x1204ab011ba3cf119893f1164a54113c392113920c11372931135af210e72b510e091110d509b10c51e1109537910610c71061085102917e1029144100e37e0fe18c00fbf32a0f7c25b0f3e0270f3c84d0f3846f,
  0x14a739b14903511450b7a144f0c5144a82e142815f140dc381409c2513e108f13ce34913ce1a513ac19a13ac12c13a3ad7138db8b1375b93131cc83131629913151381298b83128a88d128a86a127025512699d5,
  0x170422116f488e16dbc1d1687b3b16879b51679c70166d9d3164ebde161691516021fd15f8b5415e6a6d15cf23515b138e15ab972157ba0215530ce1551b2015473c5153f8e3151127b14ea17614ea11e14e0960,
  0x18fe8d318fe41518e7a2818e3bb318c744e18b629418a3a8f189c0a2189c075188429f1860a11181a926181a9031801b9117e197a17e191d17be98817be969177e2dd177d331175a123175a1011719bc9170f0d7,
  0x1c154301bf14bc1bca42c1bc03ae1ba02c91b9ab391b9aa831b569171b132861ae7acb1ad1bf61a9faeb1a8fcb01a8988a1a49c5e1a24c341a1a2ce1a0f3861a024a519b992919ab98c19350b819350b0191ba60,
  0x1d9ec801d9d1ff1d9c49b1d9b1241d9b1051d993f71d79aec1d6d2c41d6c1d81d559f01d3b03c1d283c11d2440b1d2433e1cf4b6e1cebc481cbb9cb1cb43281caa3761c541351c52b6d1c4313a1c1a94f1c1a8df,
  0x2096a1d2067bdf203f8a52033858203384a1fcc9961fcc9021fb41c11f918001f57bf51f4c35c1f1c1711f18aed1f170261f0c15a1ebeae31e9c8101e9290e1e87acf1e329e81e29aca1e1a1991dcb3631db59f8,
  0x23271c3232006022c3353229a2462289bcd227e900225893122588f621a73172176c4a2173b2e215ebaf215bbe421590bf2159090212b952210a01821098a1210809e210807620f61da20c9bd020bcaff20a814e,
  0x24efa2524d9b3224bcb1524b8a6124b09b8249d03d2478a42247846d246e1392454c71241187d241185f23f805b23ce1d923c798b23c78f523c53e123b51f523a44bd23a2be3239e207238d2ab2353c402342431,
  0x2763a47274f4c127074372700b2726b905426b904b26934952683bd8267eb2626711d2266839f265e9ec264bc68260dcb5260291926028e125bfca825a7adc25668c325668a025434582538af425142cd2503c8c,
  0x28e20f828d79dd28ce0ba28cb85328cb84728b49c72897b6f2897970288e472287e9f42852831283db00283ab46282515728250fe280338427f6a1027eda1e27cdb9e27c7bc627b299227aa87027a5cb3278c42e,
  0x2b2516d2b250cf2b1b3ba2ae197b2aaa38c2a8c1c82a6d2e42a593042a4f12e2a1eafe2a0d05529ddb3729cf46029c83ee29c72fd29b69fa29ab1f7299f41a299da68296881e293831a290cb982907ab928e212f,
  0x2ddc1ce2d7d9c02d66b0a2d4b2a82d4a3e22d093662ce5a4c2cce9892cce8f72cc537f2cad10b2cad0d62c5b4c02c4ba0d2c2cb012c2acb22bd21e52bcc8a32bcc8952b8aab42b834142b6a3582b4b32f2b26ae1,
  0x312b36831210cd305445d3023c3530129912ff8c622fec4bf2feb0b52fbe3122fba8522fba8432f5d81a2f35baa2f1da912ee99b32ed9c6a2ed1a242e8e8bc2e8e8af2e4011c2e2eb9c2e2cab22df10cc2de5a39,
  0x33b2874336481c32fd26532d715632c937232c0c99329ebc7329a2443253820324da6c322f845322c390320ea6331ff2a931fd4c431f681531f5a1a31f598031d620831caa9531771e6316ec5431661ad315e0fa,
  0x3581062357b3da357aafa3559b1c3550b1835420353530c013530b4f350d182350d11234ce09834ce05e34b4453348781434819cc3461b413461a743460038344bbcc342784f342784834273ad341b49833e401d,
  0x381f2f737cf10837ada53372fc263703ba336fd09736f4b8f36ebad836cc85a36c3ac536a8bbf369f44c364f15d364f1253634355362f9ac362306b360ec8235d3ac135c284e35c284435b609f35b60943581099,
  0x3a8aab83a6f07f3a6690d39c82bd39808573980846396e2b639510f9393ea15392ebe5392a945391a412391a342391a275391884138f322f38f2b8138cf03f38a9c6338a5bf2389421338940653820850382084c,
  0x3d76c6b3d711933d7115e3d6b9953d6b95c3d1cbe03cfa9423cfa8e93cd80933c76c4f3c562583c50c9a3c3005c3c1d2433c0c8b23bd12ad3ba230e3b932063b8e9493b7fc223b623873b212ef3ab8bff3a9faf1,
  0x4057869403741f3fe2b6c3fcec9e3f9e3823edf02b3ecf0393eaebbc3e9540d3e9533a3e952843e859413e52ae73e4602c3e3db103e3a3bd3e378923e2e2b13e129333df80213df00a83df00873dad20e3d8099c,
  0x42d1a3d42b140c42b133d42b128542afbfa4283cb7425e23f42458d841f011f41d7c7841c4abb41a600f41a600a4172217416ac5a414d3344136be7411a22241120a640ebc1940cbad240c93e8409f47e40578ca,
  0x45460ea44be86f44b987744b0aaf4483c184483a7944839aa446b0b7442bb5f44158eb43ea99b43ea92b43d810643ce2fb43cc3d343b808843a09f24393067435018a4350167431a37843138b3431385d42fcc92,
  0x48a33bb4877432485c43b483893447cf45147801f9477044147661eb473dc5046f7a1f46ac2e04690b224682c244677256465eb5a463b28e4608af5460283045ffc8945b514645b50e8458325c457f3964550803,
  0x4b4518d4b44a514b3d9fc4b3b0044b059d14af09bf4ab7b8d4aaf2164a72af84a66c9d4a4f28c4a383354a034844953851494891849481e0493d47549288b4492886149273be492242d491498448e008148bcc67,
  0x4de3c934dc8b5e4db23a14d861cf4d7daa04d633ea4d54c284d48c8a4d3424e4d33b0b4d2313c4d181774d181534d0528a4cdf9944cdf9044cc38024c27ad44c224364c0bb244be537b4b8a4814b74ac64b631c9,
  0x50612e65033b144ff8c114ff8a724ff89bb4ff1c424fc62e54fbd0224fa53a94fa04b84f8b0084f829ee4f6d19e4f2a9984f21ade4f15bd24f08acc4f058c64f058894ee2b504e890174e6dca64e5d4614e59465,
  0x520d48e51e8b7c51cb48b51ba2ea519516a5176a03517327051731ba5158bf95157b3f51488f35142b89513bc06513ba7d513b9b15129a695127408512727f51271af50ff22a50f5aae50aa32350a89d650a635b,
  0x550723b54f04a3545a965540b9cd53fc48f53cbaf053c60a753c608353b88fc5381457535d1db53533b6534b31e532a29653073d552f7a5a52e521852c8237529d3fb525b3ac524f4665223a5f52148b95214871,
  0x57a81b657a3455578eab7573393b57338d05711abc56f715156f0b9756e042b56aa08656aa0795662a88564ba9a563d404563d34c563d2805600a27558d09d5589c495563b08554eb40552a37d552087b550d140,
  0x59ca39959be1a059931ea597fbb9596f3b45963183595c98e5946a875940464591d805591c25e590921458cd24f5881445587ac3a5868409585fb3c585f9b4585f4945815b36580b99f57fcafc57e88a957a8338,
  0x5cc002f5c971fe5c90b675c24ca75bf50075bf10ab5bf106c5bd9bdd5ba30c25ba30a45b873065b65c465b4797d5b479485b2515b5b251275b1aa2e5b141645b0e8e65ab31e75a74c2f5a0b93e59e696859e6930,
  0x5f353705f262d15ef7ba55ed71905ed71365eb18f25eae97c5e8c3fc5e6aa8d5e5631f5e240ff5dfc9855dfc8dc5de4ae25db107e5db10635db02645da18e25d9c1975d7696f5d768d45d120665cf6bc25cc4159,
  0x616ec916133439610bb8560f9bef60ebc3c60c3a52607bb2b60731736073154606644760362a66031b575fcd17f5fb02195f9da385f92a0a5f85a0b5f7f99d5f74cae5f6f8785f63aee5f4cbd65f3788c5f3786e,
  0x6384c2a6383ca26366ac8633f01963243616323a32631a4a062ef8c162e7c8d62e53a762da96162c794c62c791462bcae96293080628531d62672626261ac06248beb62149e961fe3fe61f21f661f0aa461c2025,
  0x661f3d7661f371661814d660634766061a965d2b2c65c1cb465c180165b54a1659cb166586c3f657bbb565490da65483c3653fb2d65222986518cbb65112a264ee20f64d9ca964a58296450bfd63b70cb63b706d,
  0x68d389c68cd1d768bbba468bac9c6874c296871c6c6851ad36846bd4681eb5267e20e767dbc7967c8bd167ae229673b2aa66db02d66d88bb66d889166d6a6766d43a2669918f6699137667e0236675bed662c0be,
  0x6b5bc596b468566b468426b462056b44a6a6b174976b0ac076b0a9ae6b04b196af99ed6ad409a6ab31a46a9aa906a3f3e969f39ca69f241c69c9259698cb43698ca6f698582a6981a316974a1269473b169152be,
  0x6ece1a76e724866e62bc46e62ae86e1cab36e1b0406e0c8966e030326d9283b6d840ae6d7fb6b6d7c40a6d75ba06d68b336cebb026ce40c86cc587c6c5c1666c5c1326c0a88b6c031206bffa826bf80d96b98049,
  0x71cda2071a9200718b8ac718b868716b3627155c0f714e4b67121bb2711a8b671159d470f6a9c70e5a3070b2395708c1287070caa7067c69704c30c704a2f96fe4a9d6fde4746ed18346ed04886ece4176ece27a,
  0x731e0bd731e072731d962731d8f1730fcc2730fc20730f4ab72fea0972e24af72af15572af0fb729b10a729347a728715072870db726e201722b9077225c437219313720bbf372014877200b1171d40aa71d2374,
  0x74e440074d21a174bdc1074bdb4474bda7374bac33749d00c748716b747d416747d1a67472aa5746da3e746cb597464059746400d746400b7451a407445444740017874000e573e42ba737147773244b9731e813,
  0x77448d576f9c5676f59a376df9e376b1a0476aab6976a0b8a768a30d7678b25766424b7645073762eb4a75fb23375f9a2675f618775f60f475f216375f20f075cc2d6757c2d07573037755bc03755bb4d753fbca,
  0x797c1df796e113796e0ec796a958796a8fd79681bd793bbab7938b4578e832178c908478c036a78aebf478accba78938b178571c5784dc4d783930777b92db779ab1b7799b56775c9c2775b41e774b91b774493d,
  0x7bab9107ba6bc87b9b2347b962417b712df7b483e67b33a1c7afc2bf7adfc7c7ad32457ad0b057ac43b07a8d83a7a8c11a7a8c0dd7a7122c7a5b12d7a458117a458097a3b26b7a1f9b27a0b22b79e601f79b6bdc,
  0x7e6239a7e0ebc07df93b77df7b0f7db1ac77d881f37d600127d5abcb7d421097d420d17d3e9fb7d2aaa17d1144b7d072d97d028337cfaa4a7c67c857c4e0827c4e07a7c1b1a27c0e3a87bfabdb7bcf0de7bab94b,
  0x7ff447b7ff11f17fe3b647fdfbf17f9eca47f62bd97f603307f532787f531ab7f484527f3a4b17f3701b7f3149f7f0ab487f0a9a87f068647f000ad7efaa367eecbec7ee42c27e7346e
]

private def fiberData40 : List ℕ := [
  0x21d3cf020a4140202a1601f897f01ca02a01bfa1b0184ae40182449017d09d01742ca016f2d7015380200f83f500e90a300e909500dd85600dd84200be04e00be044007bb38007b9b60073488006e32b002f3c8,
  0x42bc9b040335303e8afa03cd98203cd91203bb22b03b613a039d37f0370b7c035e2620355213034f3350335055032137002d138702b4a8702afbd3028323a02702cd0266973026695402654c40241ca4023c42d,
  0x5d648305ca4ba05b680405a918705a90f4056b30105688f30564ac2056183d0558b3c05589b405581f80558111050e10e04ffaa104fdc3704c8a1004990590499039048218e045dc27045d46304463b104432f7,
  0x8d613d08d60d508cea1208ca9c508b209a08aa0e608a30ca08a3069088fb7a083316608331320806a7607f999e07e12db07d0b17077f477076d82f0723b620722a590719b8506c728d06b8236066948f05f00ee,
  0xb849440b6c8920b61c780b3d07b0afd3af0ae92670ae53880ad00d80aaa43f0a27a990a218340a13c5609eda3309e73ea09e541709e527a09e51a709d9a9e09c89ac098032c0976ac7094bbd0090d9d808e0151,
  0xd191c40cffb030cf02d50cda9890cda8f70cd81c60cbe4430c86a340c733600c7136d0c3c0aa0c359ee0c2cb020c248280c1548b0bff2eb0bfa2510bf1a960bf188b0bf14950be3c6b0be346c0ba81fd0b8497e,
  0xfe50c80fe03c00fd83150fd046f0f9118d0f302ee0f0acb50efbaaa0edb0310eb4a6a0e8bacf0e790320e730a70e730830e5b4700e5a9ff0e27b0b0e05bc40dd60ea0dc43d90d7a24d0d60c890d5b96d0d5b8cf,
  0x119bbdd118dacb1179c581178cbc116e3b311631f1114a3b9112e41d111d28c10cb97710cb95310a9254106c95f10678031056b12105606010559c1105019710499b81038331102c124102c105102994b1029910,
  0x14b235c14a0be5146caf513dabca13d93ed13c44a0137f0ae1345897133628a131993c130905c1306243130507712e040212e01b0126ea93125e453121d29d120947b11f245911c905111c316e11b190f11b18ed,
  0x17851f3174db29172fb8216f836e16f79d916d80ba16b6b2716768b2166244c165715716570fe163e83515f31d515db16415a6b9115818e2153d96515399d6150d2bc14fe80114f317614f311e14c601114c6009,
  0x1978a3b1940bfd193b229192125d18ef85018ef84c18da8b718d7a6c188fba818708181862c5f1821107181e37117fbc4f17ed98417ed20b17d5c5d17d230717c903e17c23e817bf8fc17a28cc17953f0178eb05,
  0x1e762521e4a46e1e4527c1e069981de49751d65aea1d1dae71cb44c11c621a11c482941c2047c1bfba881bd9afe1b932ba1b17c211b0daf91af91e21af39e61a42b681a429d719d582219d008a19cf91a19cf8dd,
  0x2265494223bb26221793921ffc7621e83c221d92262167b95214036320cb9df20c5bc3209120d20652d42013bc71fe7c741fe422c1f95a2d1f673771f54bfa1f159791ed1ab51ec1adc1ea70de1e98b491e989a5,
  0x23cbbe623c596023aa1f0237944d23779942377904234399b234392b233848a2329b3b23299b52324bb622d4ca122c7c0822c7a7f22c79af22b51d222a8b7b229e3cc2280c052280b4e2280a7e227e058227e04a,
  0x2684b4f264581726414a825c89c225c31ca25b32ad258b3ac253085b252791f24fb8a524e3c4424e10bc24e10af24c896124a3484245da4a245bb862442b64242ea42241f09f241f094241b46223e232a23d4ac9,
  0x29b23a0294aa1128d4b0c2871aab286d9f5286a098286a05e2845b092842826283fa3e283f47a283b05a27fbaa527c8b0e27c2b2527bb865277487c276b80f276b80a27529c327431ed2733b0a26fd3542684c01,
  0x2cb02082c7a1f62c2ac932c0f0c32c0f0a02bcf95d2bcf9252ba6c252b9bc292b6828b2b530002b408202b333592aeab932ace21f2aa725c2a9d96b2a7b1712a6249a2a483a72a3e95a29f98f229e98d929c7cad,
  0x2fae8da2f993502f0d17c2f041ec2edb18f2edb1372ed42612ec23ff2eb896c2eb6b3f2eab3982e848c92e779832e0e8452e0ca212df00ff2db5ae32d57be12d51b962d514572d2a1bd2d1f4542d00a662cf79d3,
  0x31ec02731d922731cf35731bd43a31b6246319a410319a344319a273317da913165c2b31322b2311a14930b8a2e309511c3073a9730653a330563f8304d109304d0d13045a3f303b4a63036bd13005a022fe2351,
  0x349d066349b0493499c85348a92d345bb47345b9a9345b1a3344dc1f3418081339c23d33692d3333db73332f84f332f8483320991331926d32f200532f010032ee3fc32e493832d9ad2324c4363224cb831ecc81,
  0x370096f37008d436f246a36e546d36bd8d336a91ad36a61bf36620e735f4b4535e74c035e1b8e35d4a8135c296835c293035670cb356706d354a263353b4233531a0e351b9d134fb89e34fb87634c9a30349fc34,
  0x38a2c41389ec7f389b3b83863a4b384294c3842914382d2da3808b5b37f8be337de07337d9a2537d693e37c41fe379911737890eb3762223375dc0d375db3a375da84373e913373e8ec372c915371f45a370c9a4,
  0x3b01aa23a94b9e3a468d23a2fb163a2381e39e4a6039e18ce39d839c39cc35839a3be9398a8213966c063966a7d39669b13954bfe39308a6392081b391a4a9391138a38f828638f610c38c741c38c215038c20db,
  0x3e1b3e73df88743db9c513d749ea3d7118c3d6dc453d5cb813d5a1953d5a15c3d4dc4a3d0102c3d003413d002743caf2a63c814463c70b8b3bc58293b9c0be3b99ba23b969e83b8b4353b7e0c23b7e0a43b763a1,
  0x3fe19523f8aade3f832823f7c3c53f78c2a3f6db5d3f660543f6604b3f4d8c03f008673eff88d3eff86a3ef6b1f3edfc193eb6b783e8603f3e859dc3e749a23e6a2c03e581063e4f2bd3e46a703e469ba3e31008,
  0x4197128418f428416bbe2416436a41599964159902414007d414005f413a3ba4125ca3411d1cd410a461410840741081ae40a72f44095c864057257404ec1e40409a0403618040262be402504d401dbf73fe7337,
  0x4488c24446a9b243f4bd543bdb4643b69cc435e37e4346b79430e9eb42ea22f42bbaf142a12b0429c4b3427cc1b426a205425d24c4259a5f425089c420500e41fc92e41e8bbb41e3cb641da2ae41c293f41b71e7,
  0x4723030470c4aa46fb0cd46f5b7646b601346942a8468daef46821fa464acab4606a2045f6bdc45deb0445d0ace458b815457e2d0456aa474557c904547bee45412f045284a24513b6544bf0bd44bf07244ae25a,
  0x498b23549662ec493094149042f248e306b48d315548d30fb48a5361489810d48873084886134487dcb7487d97b4877290483f3f148214304815b69480489347ffcb447fe31447d7ae947511b347419cf473002b,
  0x4bb7a314bb42ed4b7cbf34b43bf44b033994a973394a972834a84ba54a7d8824a7d87a4a5e2034a540864a540794a4540c4a4533d4a452854a2a2154a029e549f88bf49f889049c407f49bb83b49aa19a49aa12c,
  0x4dd72a94dd43ad4dd38ad4dbc3d44db6a954d8c2644d468ac4d468684ce8cbe4c7e9d44c7ba8f4c4e3cd4c3ea484c2fc114c2fa724c2f9bb4bf7cc34bf7c754bf790b4bf78d64be71814be71164bc79404bc63bd,
  0x513c94d510c47350afc5e50948385042c2c50372a750173894fe4ba64fcc1c84fa3ad14f8d9204f760844f6824e4f4fb284f423944f3f2984eed35e4ea819c4e9d0b34e9d05d4e84aff4e5d9de4e3c3d64e27340,
  0x5334c335332a9f530e88c530e86e52ec04152b8b2252a74a5528a9725280b6f528011952800e1526c3675259c39520ba075207c425204a5651f131e51e746551c14b151bc040519f9f45185c8e517e43e513e491,
  0x55b20705597af8556bc9d55309fb552b21c552945c551ea5b550b32f54f09d054d306454b420f547bad6544ea2254468e3541fb2e540531b53dbba953c799f53a82c553a2192539abab5367006535681f533d8c5,
  0x586a03a584a929583f993583f95e580aab757de25557d5a69576bbf9576a4c25732c60573206f57300575730046571e3be571238f56f5c0a56a1a1d5692b83567d32056269c955e305255e304355d987e55d9863,
  0x5b2a0a85b2a0875ae640f5ae53365ada3555ad33a45ac83c65ab82c35aad82e5a9aa175a948a95a7d9335a600fa5a482655a3a3aa5a2fc0959f02e6597d8125966c8759339be592d20c58f68f958e145058a922a,
  0x5d573745d30ab95d2fa245d18c925d0402d5cef8ab5cef86c5cec12f5cec0f85cd42c85cb0c045cb0b4c5cb0a805cabb5f5ca02535c881fc5c858965c504475be23215baa31c5ba73f25b913345b8d0105b78a5e,
  0x5fb60c45fafb115f7fcb05f6a90a5f57b925f441185f3a2ac5f1d0235f02caf5ed03e05eab94e5eab0d75e5b11b5e4826b5e341085dff1355de01e95dcbb8c5dc0ae25dbcb9d5da3bb05d9797d5d979485d74b00,
  0x626d8b9626d8716267099626706262494bf6248bfb62028b862028b061bc2c161a8033619fa2861842196154bc161400c16127ab360bbcb96056b10602f94f602f8df602d4b25fffa9b5fef3195fc8b185fc63b7,
  0x6573ac465409c76532469651726e65171bc65084ae6502b3064e139064d19dd64b229264719da64609ce643c1ef642c2f3641bc6463d8b9a63c5825639420163922326366a9a6335c1a62d01e162c7b1a628fca7,
  0x680f0b5678fc68678b249676908f675cc9c675340066f2b9766f008e66e694366e692166cc0ef66ad4716685837666b03c6668c2e661db6666171236617101660c20065fc2d865e22e565c03d7659d190659d136,
  0x6a6e3486a6e1a86a573ae6a371426a370e96a323236a172896a150246994c26693b20a692bb1d6911206690417469040e468e715b68e712768c7c2f68c52b8687b185687b0dc6876c0e686a32468600166859a1a,
  0x6d208076d1901c6d108c76d108856cfc4726cf84226ce69886ce69696cb24316c9da376c453de6c2a18b6c2a0f56bf99586bf98fd6bf62416be7bbf6bb7ac66bb73806b9392a6b679e06b58c9e6af181a6a80adf,
  0x6f9539f6f8ec666f889596f8245b6f6e2a46f059db6ed99c06ec71786ec70e56e8b8b46e8b8616e693526e662bb6e549626e548f16e2fc036e2fb4d6e29aa06e094826e0328e6de03b56da930f6d679706d2a3da,
  0x720d1f771f487871ef45571e8c3871d121e71afa09717daaf7166bd87154999714b2b470e0afd70d52a370d21e370953ef70892dd706b332703641270363427036275702bb757019b6b6fee13b6fee0d06fc347d,
  0x73d632d73d5b4b73d118673d10e073c849973beb3373bc01973a141873a127973a11aa73780a2737807573558bb7355891732d2507325c15730ebce7307c8072bb39b7239bc97231a4f7218372721480c7213268,
  0x76829b7764589b763b43d76224bb76164967607c9775e6b6c75d6a4475b93b27576bdb752c9cb75111267511103750714675070e874f7a4574eeae074543d2743ac9874113b47410b8473f82e873e685373e6847,
  0x78ac4bd789b23c7886258787fb5a786fabf783a48d7818beb781714577f6b5677c997a77c991d77bb20477b948c77b493177b48f677a13f6779dc67778016377800f0775cbe4774a95677270b176c34527698bdf,
  0x7b914137b913137b912717b911b97b882407b7fc9f7b6e2387b662e17accacc7a910b67a51a187a24a787a249ab7a1801d7a128a17a0d00d7a0d00b79871f27945343794526f793e94a792da9c792316a78b03cb,
  0x7e358147e272397e0c8887ccb98a7ccb9677cbf4487cb49e47c9627b7c891477c891227c852147c78c327c75bec7c722fc7c6fb0d7c56c3c7c4f3067c2cc7e7c2899d7c0b43b7bc70807baead97baac0b7baab3e,
  0x80012777ffc9f97fee38d7fe1af67fda2b67fcbc207fb00367fa2b7d7f6bc797f50ab17f370c67f370897f344407f1eb4a7ee344e7edd4ac7ec944b7ebec167ebe9a67e60bbc7e36afb
]

private def fiberData41 : List ℕ := [
  0x2d6a8a02bb12602bb1030286aac026d950026d8db020e14901b4c590170834013bc55010299f00de17f00c93d200b39fa009a8a9007894600788e8005f9a40054a910053b9a0040bc8003dc96002745d000f2f5,
  0x51e96f051e8d404c9a1004bc93104bc8f604b9bf60494a5a048c4820448833043c3b8042e80303e4a3503be38203bc2c203811f80370401037034f036b9d603421f703264690305c4402eb92302eb90102de1c1,
  0x6f32ad06cf22606cda3006b629b06acac006a308c06a306e0634b02062e411062e272062e1bb060a49305f89ff05c989605bc27705a0cb3059fc200585c24055b027053d2f60539a7005399ba05362c605320f3,
  0xac2a460aa4c3c0a95b8e0a6299d0a5e43e0a48b530a179d20a0b1eb09bc01709a2828098923c09802ca09799d00954b14095417d0954148093c45e08bbb900899a640841afd0833c0a07a0c340795472079316b,
  0xdc54950dbac9a0db48380d9a0b80d9a0b00d9983d0d77ac30d660410d3b8050d0c0cd0cae3a20caa36e0c429e00c2943d0bf71dd0beeb5d0beeb2a0b7581b0b5d0860b5d0790b3d0f20b2086f0b0929f0adf2cf,
  0x10418cc104183b0fef4190fd50650fcf4080fcf27f0fcf1af0fc435a0f5db070f43c6b0f199790f052e60ee7c9f0ed19090ed18d10ea2a410e8eb6d0e81b610e4bcbf0e4a1ed0e0e0400e092e80de03200dda471,
  0x1272c48126f83f126a3f7124bc421245ba311fe8cb11fe86d11c325111aab3f11a6b59113a0ad111bc4c111b09a10bd95b10bd92710a93af1098ae7108a826105b03e104b982104b913104b912104b8ec104b82a,
  0x15ab9cb158bb1b157b30d1558bde151ca2e14d6a9614bda0714ac45c14abafa14ab96e1461a0913f7ac413c48b913c4871137531c1372c0213729b0133a26a12fcaa012e745f12e43d6129e00e1290453128ac09,
  0x18e919a18e912c18de88f18d5031189a25e18662d9184781d17ee244176922c1765add1754b92175414a173ca49170bc9d170615f16d92a8169d29816922df1691368168ab1d16371d9161b30c15c79b715ba82e,
  0x1b68b361b58b971b47c9b1ad52e41ad4c9e1ac5a2d1ac1b781a920511a8d1d81a242bd1a1499819c417719c415319c325519b7ca419aa99c19a9a88199287d199285f198793d19878d51942856194284218fdabe,
  0x1e119961e119021dba8121d9ebbb1d7e0571d7e0461d4e1ec1d2006b1cebad41cd60a61cd58731cc546f1c803831c7923b1c77b211c751641c6b05b1c5eb261c180211c173c91c149341c064a51bf8b281b77a60,
  0x207c190207c136206313a205caee20462b820338bb20338912022ad01ffc1921fe4b401f779631f778f01f3628e1f2d8701f1e9d41f1bab91f123881ed68841e7d0c31e7d0a01e71b111e58ca81e3f9f41e391f2,
  0x229fb4a229abcf2278bbd225a9fb222341522069c522060b121fbbfe21a6b93219332b2180422217e29a215ebf021542d2214b98c2146ad6212c47320fdbd320d6a0320c71c620b30d320a0a3e209c1c3208ab64,
  0x23ad99523ad95c239898d23943aa238c489238219923688aa2368312235845a2350a27234f032234697823468e523203da23109c8230803523058b222f1b6322eea3722e4a9c22d229022bc81622ae0bc22ae0af,
  0x2633b3b26339b5262f3082607b8625eb23825e545825de001259fc412566a0b253dbc124e88bf24e889024b4a922482cbd247d09c246303024089ee23ef8a223ef87523bc40423bc34c23bc28023af88d23af86a,
  0x2864c2b283e4002836b18283214728321222827afe280446827a2c6c27880a827880872743236272932e27082de26fe8f926f2af426e726726d3ba026bc8ee26bbc6d26b30a1269642e268b9182655242263cbd4,
  0x2a6815d2a681252a624332a4ecc12a3bb9e2a3b3962a2fb6c29f94b829f809d29e703a29c0c5229ab960299c837297c9e8297116129679082962b562962334290190e28dc26828b532228b4a54289437a28818d9,
  0x2c89ca92c233452c12bd52c0b1382be682d2be0ba92bbc4852bb88192bb61de2bae8642bae4472bad0252b912062b81b512b731002b6c1422b6c0e92b5f2162b44aaf2b0e1bd2b0447e2af94602ad5c752ad1a95,
  0x2fbfa822ed90992ed90622e51b292e0b3dc2dfe3752df3b912dc0cc32db319e2da42cd2da337c2d8e2a42d8c1682d8c1302d54aa72d419872d418f42d183e62cf4bb42cd1ab72ccc3472ccc1a92c978232c8b4b7,
  0x31c389731b023f31a845b316d1be315c0fa3151bb9314cc5131321a33104c173104a7a31049a7310121930ec49830c2b8130b8b9f30b584530a44ac3095aaa3076b4b307182c3057450300cab22fe99cc2fe935e,
  0x342d985342d8dc341d4a0341bae13419be033eb3e233dd82033dabac33c917033b141e337d9f5330ec2333060e632f387732f081032be454329932f328c317324b403324b34d324439832182ed31e646231c547c,
  0x36f5a0436ce18836ce16936a546636a0c8c367093f365b87f364ccbe363b41d362d38435f481a35d505035d504c35c8b0e3592bf53590a213584303352e3f2352e13c3528029351a2f234e9bc434b4b57347b263,
  0x39d0b8039bb24539b9bba3955c3a3943a2a3934ac1392ba7b392317a392311d38f48c738f488538f401f38b707c388cae038602a638072c737c5b9937a61fe37a60d23783a8f377f1b837581ef36f78a336f7895,
  0x3c159673bda89b3b9aab63b8194e3b7aa5d3b794a13b734463b389753b348c23b348a43b24b0f3b01a143afb8be3af8b9b3ae32053ac39cd3ac11943ac11043abb3df3a429fc3a0fc2739fcaba39e8bc539dc2fc,
  0x3de0be53ddf81c3dd6a3a3dacc1f3da8bd83da2bc33d9cc3f3d810de3d7ba283d6e3ad3d6e36a3d182f83d063003cfac323cf43ea3ceb1fd3cc92d33cbea123cb185c3c6d0e23c5f46a3c54a8b3c3c9d53c1598a,
  0x3f319b33f252bc3f01bef3ef84073ef81ae3ef7a3d3ee2abb3eddaa53eda9a03ed7a1c3eae9433eae9213e999733e999543e959573e958fe3e9424b3e861523e53a253e35ba53e32c903e30bb53e0f07e3e0f063,
  0x4152082415207a412e48e412a018412643b4122cb1411aaa1410fc10410fb44410fa7340e8b9440a449c4042bb04025906401a0043ff74a73ff20673fb52e23fac8933f8b22f3f6e0d83f5939c3f553323f4b481,
  0x440a15143f3c4f43e030543b393e43ab42f43a613343859c4436dae9431cca342d641442c948a42b39d7427fbe342754bc42388ca42388694237b66422047041f2be741f21f941e5aa241dd4c44198007419420f,
  0x46f0b5246c720e46ad4374697ae34690479468e13546831da464cb1545f8b1345e59e245de2b545ba46745b2243459a8e74563c744553b8944f2b7d44e632544d72e544c79174499a1344993db445bc844437220,
  0x4977bfa496a91b4936c40490543148fd40c48fd33d48fd28548e8b6748c588e48b3265488f29e488c31a4881bc04880445487aab1483c201481a18e481230647febf847e442a47b42ae4752a18474d88147049ad,
  0x4afa28d4aed09e4aed0764ab5aa94aab3dd4a989244a989054a8fad54a6b2fb4a66a4d4a4c14c4a4c1144a2690f4a268ed4a0884f4a0884849e88d749be8ce49a891949a88e149a80a749a8083499b14f499b0df,
  0x4d760b44d760614d599284d46bff4d1838c4d1825c4d0226e4d021bc4ced2f34ce1c7f4cde8da4ccd08b4ca13014c9ab8d4c8db584c78c834c773954c729804c02a814be6b604bd997b4b4820c4b431dc4b36c21,
  0x4fdcb724f6a0ff4f432524f33c0d4f33b3a4f33a844f0383c4eea8544eea84b4ee48a54edd8c94ec3a244e973a74e893384e891b64e6fbfb4e3cbeb4e36af94e361ea4e1cb714e0f8364dc8b8a4da328c4d7a8b5,
  0x51dd9d151dc3a651c795551c78fb5165be151321075127ba85126a15511cc9251101815110116510509f510509450f429950f0a6950e11e150c7cb650bf35b5095a02507d324505fb744ff78c04fefa5f4fee12a,
  0x5446a3253c54765396487538a098538a05e53883f1536aa4a5369c7a5366b7e53612cb5356c135356a7153569b953564b4533221a52bf19b52bf12b52a715952670fc523013b52300d0522c859520f3d15201261,
  0x570180856e481356cf40f56b123456a9c285693cc25684ad15659b415659a74563a4ab563742c5630b395630a8356280c1560ccaf55ff17c558c1715551cb955459f0553bc365506443548c2db547d31654539c2,
  0x59c596559ae892597c9ca5950a0d593a87459369a159260ae5919b2758e9cae58cb4ba58bcb4658af90b58af8d658ae25b586280f586280a584e32d57bcbae57b710c5763c86573c44e573c10a5716b6f570216a,
  0x5dad3bc5d7215a5d172c85cdb9e55cb835c5c609e95bf52a35b9916d5b990cf5b52c255b422315acd4395ac341c5ac34185ac32795ac31aa5a890155a56a785a569ab5a4e4aa5a471f35a210605a1caab59ecbb6,
  0x5f1939d5f0ec0b5f0eb3e5f072b05ea2c4a5ea28065e92ba15e83bee5e672235e48c975e2038f5e0a3355dfb84e5dfb8445df0a485ded92e5de94295dddc4d5ddc12d5dca2335dbb0bd5dbb0725db28525db2843,
  0x625b2bf62209d361dd21d61d42c561a511f619a2086168145614e87b614616c611fbf360f2a0a60d71b260d48c8608b2d8606ea59601108a60099c95f949bf5f90ace5f630ab5f6306c5f611665f611325f43cb0,
  0x649cb85648cb046482058648204a64453b7640235f63cf33763c181463b7c7b63a90026390a29638621163709cf63700806324461630cada62e486662dd41b62d23bf62cb88862b64636279bb26262aeb625fb1e,
  0x675b17e675b144675aa6c673298b67328f567049f666f82ef66efc8066e391c66d8b6266d6a4066d61c066ae4a26691b65668b0006667b6b66443ed663305565d2a976512b6964e821f64d6bf964cabce64baaea,
  0x6a1698f6a1693769c98ba69c89db69aa9e7699f05a69864b56972b1f694eb7b6938bfd692718969270f76922430690abc268ff24768ec940688ac6468742396856b5567dc8b367dc85d67cba6667b99e3677ac6e,
  0x6c1b2dc6c121206bd0c126bd0b426bd0a756bc83ca6bc61936bc615e6ba93706b6fa2b6b3a3506b329726b2f11a6b2f0dd6ae1bb36ac49836aabbab6aa31156a8b81e6a773766a6dab46a3912f6a390f86a30a86,
  0x6efc3306ef29296ea03f46e42a936e3a0b66e360786de81e46dd433c6dd41b46dcb0116dcb0096d821f16d79a576d2e1a26d2341a6cfeacc6cfe1df6cc8b776cb7be46ca432c6c8b9416c42bcd6c223b16c1ba6b,
  0x710c405710c34e710c27e70bc31970abc0e70948c4707449170714b270493a470312f1702fb7f702747d6fe32536fda3c66f9c9566f85bd96f744166f741a66f712946f25a626f1c4ad6f0d2ec6f01c8b6efc426,
  0x754929d752b98474dbaf074a982b7498a567487a6d7462b4974629a574481ac74258e3740eb3173b88c5739a94d72cf2b37293488726abec725c9ce7250406725027d72501b17191309714b348714b1a87137287,
  0x77c784977bf1c777b1bd077a7a4f776300c7751c777750449771817477180e4770d38b76c000d76c000b76a449476a321e769e1e6766f435766c14b766c11075fe21775b095875b08fd75a48ac75a48687557457,
  0x7a4304d7a342587a2e3877a26a4c7a1844b79ec17679ec11e79bdbd779bb19179b08c679b088979a02897991be9797dcc0796010d792fa22792821b791f49978d39397897b737888822787fa7c77f13cb77e02d7,
  0x7d678f17d130397cdbc787cceb237c7b4bb7c792c97c630eb7c488247c442f77c36b437c36a6f7c2f2007c01ca67bedbbe7be53337b7e3cc7b3f3797b3caff7b39b107b2e0ea7ac18b77a8ea767a8b8ef7a81456,
  0x7fcb1117f6702f7f5424e7f4948d7f25bfc7f003547edfa507ea83e87e7a4387e1430b7e04c8f7dfc1977debc2d7db84657db71867db70e07d993c77d90b0a7d7f0537d7f0477d67962
]

private def fiberData42 : List ℕ := [
  0x1b68dd01a9282019c327014f909014f8d10121c0e00da01900c48e300bf42400bcaa700b343900aac9600858060070a6300661f500630b600613ce0055c9b0054077004495f001697c00091d60007bd10006295,
  0x40e0af0401cb303e9a0103d7c5103b649f0384cab034eb6c034805a03373fa030ea5402e795802e78fd02940c302940a002933f50282cb70244ba3020db5e02008a101e2cb401c810c01bb90f01bb8ed01b691a,
  0x6301f606249680624930061cc65061022f060db7005e830b05e108b05c247005aa8aa05a1145059cc8605994380546a1b0539045051d406051d27d051d1b104f432504d321604c5207049c9510452a3b040e0bc,
  0x848a3407ff85007ff84c07fe42207ed97707ed95307c713507afc6a079c2e607853340778a8607768990776862076f8ad071d9a3071ac9206c21b806ad2a306a887d06a885f067a13a064f07e064f063064b023,
  0xa57b780a2931b0a18bf209f82a209e7bef09dcc0509dcb4e09dca7e09bd26909b126c099c9ad098c1e60956cb90952ab20948229090314309031210900adb08fe94008d24bd08a2b89089b01d088c0d90884c44,
  0xc6d9a00c614ae0c24b6b0c042670bff3490bff1a50be79930be795e0be32f90bcac8b0bb9a0a0b9c0570b9c0460b8ac7f0b7fa570b790cc0b668d80b603220b21bfe0af3c070af39ae0ae22f80ab9ba70a9e139,
  0xddd1940ddd1040dd12580dc60b80dc60b00dab8650d98c290d742600d5b83c0d592d80d191550d190fb0d169d10d1326e0d131bc0d050180cf73620cd82ac0cd68070cbe92f0cbe8f80cb3c6e0ca7ac20c79366,
  0x10f580f10f580a10f447710dda7b10d2b37109e938108c2dd10708f31028c47100d9da0fa21700f704550f5739a0f5523e0f2bbdd0f0a0300f06b120f043cd0ed44bc0e8ab2d0e72a1d0e332480de9be20de4380,
  0x129a43b12781a21274353127333c12731b4124b4421243a3012338b412338611230a81122626a121841d11f635811de37a11ccb3f114b8741146bea1133420112dc9811283041126b9e11241f811142101108929,
  0x161503b160023f154b4481532ac415283f31515c3a1497c871495bb1148f03714843bd14288921414365140c1ed1405b0f13ff0a513be2f71382c3c1373af6131119212dd32912da32012c8b8812bf9b212ae200,
  0x17922ea17851a41746c68173b18a173b167172e20d172527817251ab171739c1712a17170890d16fe1c716e513b16e50d016d1b9916c99f016600c716600851645982164591216371d216339d316259111622a9b,
  0x1a5fb611a4e9461a4e8e81a442ae1a3d88019df24a19dcbe819ccb4a19ad47a198a3fc198282f19822c91967c84193044b190041f18f215b18f212717ffb7b17f7c5b17f1aba17e817317e815417d847e17cbb7f,
  0x1c961971c8ea1c1c45a9d1c373da1c21ab51c09cbf1c0524f1beb4691be899c1b6126b1b5801e1b4a4c01b1c1ff1b1880d1b1880b1af192e1adc29c1ac7bbc1abc17e1abc1441ab10311aabbed1a99b5a1a973d7,
  0x1eb89601ead3831e9d9801e7b9ca1e700521e700431e681c61e618541e6184b1e5cbee1e56aa51e363e11e27a3d1dd899a1dd892c1d9e2331d910781d8c2ca1d7b2a01d763ca1d6b9be1cf29ce1cd024b1c9d3b6,
  0x21e245221c5c592193aee21852a4212899b212892b20ac1c92091adf207715720770fe20544af203831720234a220222022020b2b1fa1b9f1f994c31f60b431f60a6f1f4b3601efe19e1ee1a241ecbace1eca3d6,
  0x2418b13240d228240942e23e2af223882a1232a1c3230db8b230abd522f1afb22d62cb22d3b3622c141822c127922c11aa22b039322a72d322899e1227e1c422493eb2238b21221646322160ac22160682205ae9,
  0x26bd2bd2649c272648255263bab1262041b25bc33b25bc1b525b72a625a530c259b884259ac902581098258105e2570bc7256d4562560208252d0ae252097924eb9eb24e1b792483428246ba13245f4452446821,
  0x29a52a829a1b2c29892e328d401428be3e328bd3752895a45288c3f4288648d2885a22288022528764c22819915280e80127f240227f21b027e73de27e71bf27ccbb027c8226274b44d27299ea270289726fb2b9,
  0x2c6cbc82c2149d2bf5c792bdbc6d2bdab6a2bccbb32b78c932b49bfb2b1c29e2b0a9c22b004b52a9f1cb2a9d2982a988ff2a828be2a6f9072a58c672a5283f2a4a1c12a34a5d2a193ad2a15bc529b18ab29b186c,
  0x2ec1cb82e829172e38ad12e309652e2639d2dfec6c2dde3862dc11d52da6a232d71c012d71b4f2d4c12d2d3f0b32d3f05d2d1e15d2d1e1252d1d2972d0dbd42d07a152d048932ce08bd2ce08722c8380c2c76b5d,
  0x314544e313938e312a23a31291f230f0aef30dd0c530c846230909f4307893330542fe304d131304d0f630411c53028b5c30131d42fefbac2fcd3642fb2b052f50a1e2f3096a2f262392f100132ef241c2ed90e2,
  0x338fa7333491e5334314b3343110333fb41333fa74333121433054ad329f3f632922cd3281a32327905c325f404325f34c325f280324a820321d20f3204056320404231f245431acc99319cc583198a623198303,
  0x3547ab834f6a1134e8ad534e6ae034dfaab34b346134a13c634991963499102348293f347c029345d37e3453c173453a7a34539a73429c5d33fc43d33fbbe933d413d33d40d533a3c0333a3b4d338fc10338fb44,
  0x3829932380016d38000cf37fabba379398f3793937378c91b3784b3837849b63776128370fad936f22c836f003a36e5c0d36e5b3a36e5a84365d2fd365bc1e36248ee361c47635fa0c835d281b35991e4355208f,
  0x3a451743a450e43a313453a26c8c3a248de3a093bf39f212a39db22739a8b33399e36739872e7395290e393d2bf3922b0638eab56388314d387e40f387a376386a34b38610a8386108738359fe382eacf3829966,
  0x3c8549c3c780153c723cc3c562613c5593e3c2f2203c0324c3bdf1413bd91893bd90f73bd63903b7397b3b6ab2f3b4c2593b39bdf3b343d03b202663b0c4503b003313afabf03af63ec3a94c2c3a4790b3a478d6,
  0x3f012c53ed3b2a3ec18f93e8f8c43e80b303e5b8553e504b13e3b3773e1eca33e0a45e3dbb42b3d951d93d7932e3d784533d748353d6c3483d6c1a83d65aad3d4f9423d4f8e93d499d73d2c2af3d1b9f93cb3369,
  0x40c895c40c6a4940c0ca140bfa9440808b1405db1a40543d9404004e4040044403aa3140351004028126402810340049f73fd33cb3fcabc33fc30963fac29a3f9a8cb3f9a86d3f8b8b53f893ff3f679e23f0c028,
  0x437c8794318a68430e83442efa3c42e5abc42b526d4298a9f428f241428baf1422911f42233c4421b8cd420191942018e141eeab641ec04d41888c94186c2a416c976416c91e412fb9840f040b40f033e40c8995,
  0x45dbb4645c13b845a8c88459dc4a4588b074581a124568a464553816453c3a9451db3544fd48544e42e4449298c4473be04467b1544253a8441cb6f43e20d343e208243e207a43d5017439e30a4383833437c886,
  0x488d28848373d347ccb74479d113479d0ec479ca0b475e8104759203474a3c94743b84473c8a7473c883473a2f04738825471c947471c92247178404705c5a46c0b5146b245f465e43e463902d45f594f45f58df,
  0x4a51ad04a4f8bb4a4f8914a33ac04a2e0c14a212c14a0f33249f191849c409f49c40944988859498582c4970b09494c94e493606f490dc0c490db3d490da85490325048f5cc148ed84948d8c4148c48b748adb59,
  0x4cd03a54cb71c84c8d99d4c662364c2a47b4bec3c04bb61f34b8e9064b6f20c4b6249e4b613974b3daf44b3cbaf4b282bb4af51614aeda0e4ae90704ac5b264ac12434a9d00e4a9407f4a882eb4a68aed4a5e005,
  0x5091a214fa4a5a4f93bf84f3403e4f044004ec60b94ec60714e71a194e62b924e4847d4e3c89b4e002444df53dc4deabfd4dceb114dc994c4dc99144dab9ec4d773f14d64b194d5d9714d0ca8c4d074434cf589c,
  0x5350ba4532fa8e531daf552eb9fb52b047452a282b528e9b35267832525b9e0522818652280e052229f15214ade51f2a2a51e699051e693651e5a7c51cc3b451b6c6051a9466515a8a65155be45123a5e50b5318,
  0x5597a35555ead4555a86b5557c97554a42f553bada5538b01552a3ae55158da550aac654ac9cd54a10885491292548483d547225c545909d541c9ac53d943253be17853be0e553b783853ad350535f4aa535b44c,
  0x57ff24d57f41c057e4c6f57a72be579cad6578c89a576398b57638f5574aae25749a89573304f5733048572e21f56dc88e56b835456b5c8056472935644b1456339a15629c345626291560740a55dd3b955b09db,
  0x5acd17d5acd1485ab29fc5a87bf75a71a405a6122d5a2d9595a12ac3598aa2b597b433593fb7c593606059333ab591b9ee5918b5f59062dc58f5ae158f383658b801c589caec587118458680a9585a1fa5807446,
  0x5da14355d921855d920dc5d5a2fc5d3a0125d27c3f5cb09085c984735c93a765c7491c5c36bb75c314125c313425c312755be44645bbeaf35b3cc195b353c25b192d25b17ca45b142c75b06a875ae34ac5acf328,
  0x611702760f390a6058c086058a7f60589af603b0ce60323b25ff6c835f83b915f721565f6f9645f67c6b5f52b555f239de5efe9e35eef3105eaeb825e89ca95e5bc575e3f0515dff1cf5dd39235dd39015db2a5b,
  0x62e1a1a62cd381629f38a627e4a86274396626a991625dc49625309e62530766229a06620226461fec3761db81a61bcb4061b629661a3be761718c0616bbaa61691886169169615ec5c613fbe66127a5f6119c9a,
  0x65e98b265d42b365c10ba65b23a2658c06465468f265432516526cc4651b471650c18e64ff1cc6495149649406664600d7642b07b642187c6403a5363e985b63ccb7263c74ba63bc31663b42b063aa873636d265,
  0x68969dc68291fd681f08c681f06e681796e67e4c1167e4a7267e49bb67de37167da0d267cac2367858ea6736853673684767218fa6705ad766e6c1466e4cb666da42d668b4bb6679b8f666a8a3666a8956625ab4,
  0x6ca30a46c97ca06c8db9b6c602046c3aae86c374166c371a66c1548a6bd12cc6b9bb1c6b56bb56b2b8eb6aec3d86a3a02e69ae800696e9b7692e01f69178fc68fd98168fd91668f2c2168e930e68e5ba6689d920,
  0x6ee88bf6ee88906ecf96f6ecf8d46e5ba706e5b9ba6e281346e1e1626e1e0f16df5b006deb48e6dc199f6d8db246d59ae56d57ab76d5715a6d499d06d393c16d363a06cfc9506cfc8db6cd8a386ccea476ca30c2,
  0x740731d7406022732d478730b3a172511bd71d8cb071d5c317162b7d711b9e7710b20570cd31f708231e7044152701513c700598770058f46fe924e6fe328f6fd64266fd22776f85bbe6f832ff6f802566f7a36d,
  0x775336e7752c40773e394770ba1876f083976eb4b2765347c764ba99762996c75e318375af0ef75a88e6759f97575661df753b35b752548975183527502bcf74ad92474ad90574a4a8d749e4817459387744e430,
  0x7a4f0047a438247a3838d7a2eb737a05aaa79e728a79b648f798b38c7984c757934491792522c791c9ef7907ca779044be78ef16b78e441a78be81178be80978b2a09788f36378808267864aa977cb02a7785237,
  0x7c4d4157c2c8c67c2c8897c0918d7be13397be12837bdc9637bdc8f07bbf4367bba97f7b9f44f7b92a427b528817b518027b2e9e87b002527ae388d7ae386a7ab83db7ab3b087ab28037a958e77a921d87a8030d,
  0x7df09997dbeb477dbe9a97dbc4137dbc2717dbc1b97daa1e97d93c727d89c097d60b957d604a57d2a4257d048087cf3a2e7ceabbb7cd914a7ccca8b7cc74947cad4a67ca28ca7ca28697c90b687c8217a7c8211d,
  0x7ff63e57fb5b027fb11dd7faf0417f9ebf97f3ec827f161987f022907ef2bd27ef18677ef01727edab577ebdafa7eb6b237eaf0587eaf04a7e960a27e960757e4908a7e22b857e0c495
]

private def fiberData43 : List ℕ := [
  0x33d30e032e28702fe00d02fe00b02e4b7902e442b02dc26d0277b150259a1d0251873021d4a002182b6020e851020490d01e017301e015401d61d401bfb8301bdb2201a016e0143b970085ae00071c2300652bf,
  0x6a29ce06942b10655b5306309d905bd17f0593be8058c0bb058c0910555bd3054ebd8051da8a04fd9fb04e23ec04b91e9046e2ce044b349044b1a50433b2903fb31d03c89e803c48bd03c48720376a490363226,
  0x85807e0858063085514f08550df08549810854916084b07d084b05f07e80c507c090b07c08d6079282e07914810777b040772ad307722bc0758995075895c073cc64072f976072f91e06c7b9106af20506a526c,
  0xb49a220b3020e0b2cb130aea83b0ae14920adb9d50abb0780aa91de0a57c160a579a60a4f89d09ea3c009d70d309bc36109a2a3b0911467090015f08ba30b08a8c4608a08aa08918cc0891822088334708831a9,
  0xcd8a350cd6b2f0cd58930ca2b2e0c9f9860c9f8e00c910970c8e3f40c7e1470c7e1220c668490c3aaf50c3238c0c2032c0c101890c100f70c0331f0bdda280bd7af90b849bf0b7f8c80b6f8980b6f85e0b5f224,
  0xe633a00e54bdb0e53b500e4a9130e4a8ec0e47a990e30bf90dfb8b50defc930dee08b0de83190d9829c0d8f1e20d7ac450d5c4240d5944f0d512ae0d381c50d2fa8d0d2799a0d2792c0d1f8a60d1394d0cecc0a,
  0x108427510713be106147a10542ec10482ac102ba640ffba960ff5b9e0ff0a4d0fecc860feb2500fc5ac60f9297a0f9291d0f83b9a0f7d0810f5c8920f3ac4e0f1230c0ee91550ee90fb0eb38350eaea660e7047c,
  0x1327a23132294e131ea931319806128acb5123c1fa122d93e1212a421201a1211f499211eccb411ae4be11a8c371176396110b0021103b9910fac5910f289a10cf8a810cf88710a798f10a793710844121084342,
  0x15198bf151989014e4292149089614688b714652a814483ef1445acb1445a48144191914418e1140f1e3140a975140801613d12d613cfb1a13b8bda138e82a13839b2137e431137e3f5137e01a137b384135c99c,
  0x193bb9418ec037189c3c31892bf21877055182d36b18138fc18102ee180984e180984417eac9f17e8ba817cf2d217a2956178a9c9176cc82175b900175ab69170897016b91c01690015168b065165237115fd45a,
  0x1c0b4251bebac11bdc3651bd3a621bbe45e1b9b3a91b90b7f1b3e49a1af63581ae9b161ac2bcd1ab21491a9a19b1a9a12b1a8f2c21a5e4471a431cf19f61cc19aeb34199944c199598519958dc198cc30194d36d,
  0x1f281e01f180d91f132a11ee73e31ea91c11ea71081ea1b351e90ae71e5a1ca1e2ca1a1e1047d1d8d23f1d72c941d498b41d498611d3093f1cef45f1ca012a1c773a41c65ab51c52bd51c49a431c39ac31c2d83f,
  0x227381f2245326219c8b8219c8b02179a2c216120a21268cd211b1292110229210e9bd210b237210a1072084bc620834c2206b8ce2064421204e16420314291fe33061f8480c1f704891f4aac51f41b361f2c43b,
  0x2492bc9246a3b1242794024193d123fe2d423f80be23bfc7123a52eb2399c9d235e247235a90c233dc04233db4c233da8023364a623308fa232bab9230d2cf230329f22f80b622dd89f22dd89422d240e22cd3bc,
  0x27b6a3e276526b27619d327140a2271407527103c726f020126c946526bf1d226639f6265ca56262f8d7262ab4625e905825e904a25ca1a325a5aed259b3c5258e337257213d25720d52550bb524ef25924bcb30,
  0x2ab1b8a2a9e01c2a58aa92a54a0729fa94a29f239b29c72f329c439229b6c3329b53d429b413929429a2293d012291f96d291f8cf28e0ac928dcb7528a0a1e2898a4a286d8b1283b3af283984028051fe27fc917,
  0x2d0911c2d00ab32ca30342c7e1f22c751eb2c4dcc02c2fb562c1da8e2c061cd2bffb272be8ad72bc99822bc99122bb88c42ba4a0b2ba19ad2b8f8382b8f13c2b782a62b5bb1b2b391c72b24a042afa96c2ac7991,
  0x2f670f92f5fc542f4c3012f443ed2f3f95b2f3f9272f3cbfe2f2a4772f1fac42f03c532f003172ef8cba2ed82462eb9a202eafb1e2e9b4002e6404f2e640482e470c22e470a42e2f9b32de5cab2d6419e2d19364,
  0x3147c1d312bbb23110adc310caaa30e237b30dcca530d7b6c30d7b0f30d5a5b30ac10f30ac0ed308f23a305a882305a87a303542a30253a52fff00f2fff00a2ffeb072ff6a322fc94882f962e12f90ae92f8186b,
  0x337f3b0337013b33700d033540863354079330149732f721532d1c7932d100532b8a893295c853279aa5325c3593256845321b9c3320e02731eac0f31db40c31db33d31db28531c415731c40fe31c3472315b25c,
  0x3667c6b36269c8360293a35a84a9359922535648ab356486c355284135521f13511c9834dd01434cf88e34a62413498bea3456c143454941345233234499d1343ca53342b82b340faa233d022733b92613398ad8,
  0x39cea4f39b799739b28c039ab9e539454753913b28390c9cb38da39d38d34b038ae3b6385a8b2382fa5f37abca337904663760218374ea033731c8f371e8ba371b9dd36c9cc136c090e36b9159368eaf0367fc8c,
  0x3c55b2b3c4d8883c1b31c3c1a8ae3c090b93c090713b742ca3b5b9a13b511183b3f8a73b3f8833b2c47e3b07b8d3afa36e3af7a1b3ab92ab3aae2903aa6c703a93c603a403603a2cb1139f694539f646939d2004,
  0x3efea693efa8303ecea083ec89463ec88e83ea8a983e8e20c3e839093e838d13e75aea3e712e43e48c8b3e388133dc98f23db61f93db58033d694343d66a6e3d669bc3d463143d448da3cfbafa3ce728f3cc8381,
  0x413a052413a043412c1ec4122857412284640f316040ef19d407ea7c40654a74062bf340559b74045276401ca8640101e1400f09e400f0763fe69a43f9c83d3f988643f5d9243f5d9053f48bb93f19bae3f0e032,
  0x430427f43041af43013674300bc142ed2e342d183a42b607042b0c3e42a005442a004b429d935428a3fd4264877425599f422c86641cc2de41c43e741c287c41b4be941aa83c419130a415b25241540ee413b0ad,
  0x45afb4445afa73459618445210594506a584502aff44f748d44b7b5a44a6874447c833447217444720e44447bd64436440440ec3843f42dd43e837843e0bc24397277437282f4333a0943272e54305a394304408,
  0x486706d4860aa4484da38484b0ef4846372483792348379014809a1f47f33a647c989947c986247ba3f147b52da47990d24773a4c4700bd746f4afe469a92e4654994465490445fbac045d048445c238945afc10,
  0x4ade2ad4a5e1684a5e1304a3ec9b4a00a1949efc1949b9cbc49b6bcb49943eb497cb20494d88d494d86a493f449492dbd0490081748f21c448d897d48d894848d5b7048ce95d48ce9254880c784872c2848670cb,
  0x4db60854d932944d7d01e4d3e43f4d37c074d379ae4d2e3df4d08adf4d02c5b4cf34af4ce5b254cc298c4cb0af64c939ee4c3b35e4c342a34c2832d4bd84b14bd841a4bbe0eb4b6a9df4b491114b25c1c4afdabd,
  0x4fb891b4f993764f989784f988e54f7e35f4f75b5b4f66cb24f602c84f231be4f12bd24eec44b4ed32004ec3c1e4ec037d4ead2134e891e64e742344e409f44e1daa04e0f1db4e00c7b4dd148a4db92cd4db60c7,
  0x51b046d51759155170cac5146bb8513fbe1513c8bc513c8af51310205119bca511987b50f0c7450de46e5089b4a505db38505d9b6504b11a504b0dd50281f0500d08a4ff4bbb4febb824fc84134fc82714fc81b9,
  0x542bc6a5402b2453e3bcf53df40253df1b0537bbdd536dc22536841b532523152f949552b622e528cc73527e04d527749e5275008524e2b452382ba522a958522a8fd5203adb5201cb351f343551e146151cb2c7,
  0x56cc05b56c9138569209b568123c567eb86566fcc355f12fc55e9ae655e4c2755e0c2e55dd29d558a17c5574ba1553bad5551f270551f1ba55194ad551423354e9c2654d501154d5009547901d5453b8f5447202,
  0x59538d4592f1f7591b97e591b9445919179590eb4558cfaf1587b001585785c581835c5808a5d57f83ab57f425e57a20e2579e18d57902bb578b987578b8f4575c190575c1365707b8856f2b6f56e788f56d948e,
  0x5c271515bf41ea5bb82975b934625b814ae5b724bb5b53c445b2a0c95b253055b243fa5ad82f85ac00b35ac005d5ab53875aaa9fd5aa091f5a6fb625a1e4175a1e27a5a1e1a75a0c22f59b243659aa3cc595396f,
  0x5ef214b5ef21105ece4835ec1aef5ea1aa75e871715e588605e4530d5e3dba75dc41a05da94425d95a215d913405d903f75d44b085d1c3025d1282c5cf59525cd89265cd89035c9242d5c7a8195c559285c3e20d,
  0x6100c2c60d8bb760b83ee6079a6860634a2606322b601529b60143dc600137c5ffa9065ff7bc85ff42065fd82f75fbab635f913ce5f822445f7a2675f7624e5f7221c5f6f2635f6f0285f148255f092115f033e2,
  0x639b9aa639a351638fb1263304aa632047f62fc99662fc90262ecc0362ecb4d62de29162dbad062d2bd962c442f62a7c6f627ecb8626f2656268c87623a05a6223afd61cf8a161b52556188b936164cb6611f4c4,
  0x65c31c665aa49665a61ff6583036656b8a565698a3656989565672b8650503164d249c64c493164c48f664c444d64a82e2649523d64833ba647e2be6468b736424b436424a6f63e43e663d5b21639bc18639ba79,
  0x68779a86856965684ea95683330067e52d9679339867801346778a0f670d44866f64a466f129a66af0d866a73e06665826664f800664239f660c39065ff08c65ff06e65fd34165fd27465f1a8165d83c465d5451,
  0x6b564636b52a2a6b4945d6b45c056b45b4e6b45a7e6b2d0676b1c9f56ae79e46adeb7e6acc3776acc16b6aad4a86aa139c6a9d2106a2fb4b69a89d869473a2694229e693d35468e135768d8b5d68d341f6877b48,
  0x6da69f36d9b8566d9b8426d72a7b6d66a2d6d6540b6d6533e6d563396d562836d3c4916d344a16d239c26ce525a6ca4c206c9d98b6c9d8f56c7e1886c7e1696c5eb036c48b856c24b316b9c3746b728e76b6f1dc,
  0x70dea4b70a2824704443d701f8ca701f869701cc80700ec096fd84566fd218e6fb7a406fa5c326f9c0e36f781806f2f9ed6f163a36f0eb106ef58236ede8846ecc2f26e901ef6e8106f6e2b2fb6e044416de797b,
  0x731349973129b8731096373108f0729f1f8727909c727543a7272baa72513bd7248ab07242395723a03e722b0c6722b08971e112f71e10f871bb44371ba97271b12cc7189810712c2367123230711407f710fbf0,
  0x741f920740796173fd96273fd8f173f821473de14273de0e973c301873b4b5273a8b68738ea457377406737727d73771b173768c373768a07366c117366a7273669bb73579337336b3b73369b573288ea7313b7a,
  0x7619a16761846875e214375e212175de2b275da01b75c040175c034f75b032a75aa3f6759a3ad7597a5775779fc7569c57755b3f8754d02175100de750fb6a74f336674e03e4747ead1743645274339777433953,
  0x787d4b7786995078698db7816a6077e44767794850779484c778f998778c8c1778246c777bbac7712c0d7712b3a7712a8476f1a8b76c527876c51ab76a00a9769e309769396676939327644993764495e763f839,
  0x7b3eaaf7b0096a7affc507ad28ac7ad28687ab4af47aa92b77a981d77a794587a763de7a5028879e815a7996c90799525479521e7794c12d792db3c792d9b4792d00e790890a78f91d078e30ff78c2cbd788cb33,
  0x7e259147e178e67e0e82d7e01ae87dde8807ddab187dc4a8c7dc333f7d8dbfc7d433557d3f4b97d2f18a7d2f1677cd7a177cc03ff7c8cb8e7c8343c7c794557c2a1d67c014157bf34bf7b6fa827b6e3fb7b43323,
  0x7ff60f37ff43e57fbb1ac7f9e0537f9e0477f93c397f7145c7f600297f2cbbf7f23bb37f228077f191837ecc9997ec744a7e813b47e7ea517e6f3807e6738b7e64a6a7e4f1da7e2594c
]

private def fiberData44 : List ℕ := [
  0x1fa31401f214d01e83f401ccb0b01c61f00199bc10188c25017cbe8017b412017b342017b275015e3590151b7c012d3ee0102cab00ea19300ea15e00dd3ac00af97800af8e500a8ad400743f20047af500013ab,
  0x42b1ff03f8b0c03f12bb03cc24703cbc8903b980703b5ac5038b08e0375ca703758560375842036809b034103003219ea02e883102e323702b905b02b5b3802b59b602658f20262b1c0258afa0246c630215c6f,
  0x665343066526f0650bd406442fd063dc03063db4d05f322005f132a05ab43705a2c90056a2ea0550aab05492e804f50ad04e397204e2bbf04cd0ce049049704901d804871c204708290454893044e0c3044e0a0,
  0x977c010977b4f09561c6095231d0946c3f0897081087fc20087c9600873acb0867c410866c71085c8f30837c2b082b126082b1030827b12082642407feca507db43b07a5045079b3840774a4e0697c4a0689c73,
  0xc508110c508090bc83390bc82830b553dc0b3095a0b2da1f0b17abf0afd03e0af53e50ace3670aa123c0a9aaec0a7e97d0a7e9480a7e2760a311e40a1c9180a0e0b90a0e07109ef98a09ef96709799900979936,
  0x10653d810332b810161f510053e70ff32180fea9990fa120f0f65b600f123f80f11bd30f042900ef488b0eb7a020e8b3030da2add0d88c7e0d79b510d3dbbb0d1b4610d041870d040f40cdca780cdc9ab0c6ec4e,
  0x12cba0b129ecaf129ab5b1292aef1283235125ab5412359ef121e328121045811ea48311c8c69119f3fa1189038115d8771154ad21152b68114130611199811119916111701210d5c1710d5a7a10d59a7106f96c,
  0x15cd11c15c246d15638da1506c941500c1615009a614fe80014fd44914e994f14e98df14e743e14bdcb6149a4271467b581417c8e13c820413998b813998b013908a5137735e134b4441337c6a13364501323a67,
  0x17d949917d6b8917c985317c984717a337117a117417a10e41789b08176cb78175e852175e8431749a32174710e17323fe1729b641712054171204b16b1227166934716691a9164cb0015fd29815f89d315e007c,
  0x198f06b1989af8197547c19541821954112193485a190e406190e27d190e1b1190386518ed4a418df3a718d3014189f3c0184dc13184da71184d9b918330c218330a41827cbc18242b3180594a17fe9d017f6c54,
  0x1a8aac71a732171a72c351a724c21a6dba81a4929c1a4513c1a3b1dc1a380b61a36aaa1a2d8601a25bed1a17c301a178ca1a1786919fa27719c6be019b3b8519aa49a19aa09e19aa07619a6357199313b19930d0,
  0x1d7137f1d5c9c41d5ab341d293271d203701d183f51d10c511cf0a5f1cbf13f1ca31391ca00401c9b48f1c6eb8e1c563fc1c54c561c19c191bf30671bf02e01bda8171bbe25e1b53c2e1b4397f1aec8081ab2a5c,
  0x1fa82c01fa4bfd1fa12fc1fa0bc21f79ab41f742871f6a0c01f571641f2c0551eea28c1ed82fb1ece15d1ece1251ec81f31e941ce1e8b2491e6da941e520731e4cbf61e021b71ddb3c91dc68a71dc68831dc4c8d,
  0x21e693421e634a21aac452194be4216dab521481c5214797e2147944211d42d210916b20eecac20b51cd209d85c209b195209b15c208509a2065bdf20413ca201b3a4200f81b200940d200933a20092841fba32e,
  0x244ac5b24300c1242987f2416ace2405bc523f69da23db9702375b5c2327c00231ab5f231403a2311b1322ff8aa22fbc9e22cc9d222a8c8b22a38bf22a38902297aa222464222236c2f2227a912219834220c1f7,
  0x25e708625e707925ce28125c23c625b71d525b697b25b1c9d25a419825a343d25701d6256145c25590d8251a02e25121282509a1524eecba24e709f24e709424df9e824dbb6224d6472248eaa5245e2e62454bd1,
  0x28740b228673cc28572d32850a16284894628488e827cc39027b1bb227ac1f42754b22272598426f541026f534426f527326e801326c312f26c30f826bc0bc26bc0af26abad826a8302266da9e25f594325f5921,
  0x2bfe3c82babb312b8a0242b5425a2b50a5d2b138c92af92312aef3812adb9062ab92212ab03832aae8ae2a45ad62a14cc12a0445a29cc9d929a02db29934342933c1a29233b6290725b28d4a0528c9a9928be394,
  0x2e050e92db54112db52722db51bb2d8e9cb2d8d4772d8ca0a2d77be22d71c622d5194c2d519142d3d4182d3d2792d3d1aa2d30cb52d183cf2cfd1622cfd0f12ccdc762ca5c752c7e1612c4a4212c43bd62c1baa6,
  0x3186b77316422e3159c233159b613159897312c0c5311ec4330fc46c3074a013053a3d302d332300c2542fff3ea2fa73b42f8a3e32f89c592f411e02f371c72eba1792eafaa92e4d9fb2e43bb92e1fc522e05142,
  0x348ba4b347418634740e0346922f344233f343592033a321a339b84933944813383b98337f0ba3367223331090032da319327e0223265c4032300fa322c49f320c0a3320c09531ea9eb31dfa3831d54313192bf9,
  0x372202f36debc336d79a036c129f36be38f36a7cad36938a13674ae3361f4843616b7935ef44735e3a1c35d520035caa5235bf9e335bd99e3589a64356623f34ffc6834ea15f34da44834ca4bd34bd86f34a6ca1,
  0x395738b3949ade393d1a4392f36338eccb438aca9738794b0386bb09386392938548b3385485d3836af23836806382799c380ecae37c841f37af2403789acc376b150376b0db375dc0c375db3d375da85375896a,
  0x3bf682c3bed9113b58a6d3b573733b1e3f73b193333b038c43b0102b3af32e93ae4a7c3ac72c93ac61173ac582a3ac20213a902553a7c8eb3a6da4a3a602863a2f4a83a28b8c39e42f939b914139a8892398e084,
  0x3e919b23e6e9ca3e50c3a3e45ad93dd596f3dd58d43dbda093db7ac33d9b92e3d888993d888623d742b03d3d9b83d19b053cf80103ce5c0e3cce2af3cb32343c914263c7c4a33c7917c3c734673c66ad73c20487,
  0x417284c41313b0410f22a40f1b3c40f19b440dd22840c7233409b082409b07a408904e40890444077b1e400bb0a40019c33fe908c3fe906e3fca2c43fba22b3f7332d3f4a3873ed4a8a3ecfc073ecf9ae3ea2138,
  0x4493af3445c3b743dbc7b438110b43810d643230e7432015843200fd42fc98e42e320d42b6409428fb0442761884276169426d3764265b2b42358a8423588741e5bbc419a95941873a1417c26e417c1bc4172850,
  0x47681054759165475310a47240ff470083246e53f34676819465a80c4653b52462ec7845de44d456c2a7455b01a4554015454a3214537bfb453190d452c28b4517ada44fb24c44ef00f44ef00a44e6257449ebd0,
  0x4951018490e145490047048e143648dea1448d52f0487c2c2487b8054877c46485139b482bb154825346481a83b480cc1547fc48847ee03c47d4a8f47c832f47c28bb47c289147c249347ae2a147ac9f64768124,
  0x4cd22294c7e88f4c60a934c3bbe94c2900d4c2900b4bdb2ba4bceb254ba6beb4ba4bb54ba0a434b3b44f4ad936d4abb9ec4a901474a901224a7e1cf4a7d8884a62ba94a5d8c84a248d24a06b364978c7d4978460,
  0x4f78b0d4f5295b4f529274eeb07d4eeb05f4ecf30e4eab36b4e0630f4dcb9f84db5b6c4da4a8e4d968264d8014e4d6a01c4d491074d3b4024d3b1b04d258cd4d1f37a4d1d3564d1cb294d081974d022954cdb836,
  0x520624651eb28d51e3c0451e3b4c51e3a8051c72e251bbb7b519ea6b516597751659535160ac85156123515610150b095750b08fe50ad2cf50ac2a8507343c502ca26501eb9f500b2ac4fd4cb94f949bf4f84992,
  0x54b0b9d54859ed548322d546c4a25460b7554532225411a1953a402853a31cc5377bbe537287e5372863533ba1d53349ee5332266531d2d5531287b530a9a352fc839526a04152550ee524c31852111c8520c253,
  0x567934856791a8566c49c5640aa455e63f155e2c5d55d40b455d406155d1cbf55b4a0c55940d35582003557a9fc5565a56554bba3552d47955259df5507b2454e819f54da29654d480254d0c9254c90de54bb2be,
  0x590ca4258e783758e2a1158cb99158c811f58adb2c58858a25885875587398357f51f957ab18f57ab137576b3b1574180e57408275720a7057209ba56f8a2556e4aeb56d68d956cc1d756c010956c00d156baae1,
  0x5b00c055b00b4e5b00a7e5affbef5afd4145ae01405ad604d5aca4b35abe1f25ab48ab5ab486c5a742e55a700665a48bff59df09c59c3b9359b4ad0596639a5946cc0593794b59379105935397592ea48592c34b,
  0x5e6839c5e268355e0fc425deeb865d87a3b5d772135d571a25d084b85cf01fe5ca69c15c79b8d5c75b7e5c591fd5c411665c411325c0eb375bf8baf5b99adc5b830965b7d3165b720595b4ab075b283bd5b0a496,
  0x601942860002ad5ff7a3a5fec3cd5fe4c2a5fde2a35fb38785f7e4c35f623655f582b75ef88015ef693d5ef68d55ef3aae5ee91895ee90f75ec8a615eb61945eb61045eafa625e9e3235e7e9f15e733cb5e7301e,
  0x621b04661ffc2c61ec49561d5149619fa6961960d7616e382615f0a6614e1bd610436a60f545e60e1cbb60ddae760d093360c989860c985e60813a06078175606992d60633886060b01603a058603a04a601e02d,
  0x64e807464c8a0864b88b764b419664b4102644e080644731164402bd64299fa640629b63c3a1063a617363a6154639195563918fb635925063299be6324a3e62881e26278c0a626b31a621d08d621d06a621b057,
  0x66a981f66a1b4166a1a7466888ac66888686684480667702566523ad66488cb664886d662c931662c8f666220f9660821265f41e965d98ef65d5ad165afc32658c3ec657d18d65622b665563106554adf652db74,
  0x68b8cb768b711368b70ec68922fe68800be687eb8a6870206686aa4d6869a826848016682c804680539e67f1b6967dab9267ba18b67ba0f567a541c679334967931a5675eb17675a2ee6734a30673107066cb051,
  0x6b971c06b499e56af93d26aeb99b6aeb92b6aa81856aa80dc6a759e76a64c916a46ca96a3cb956a22cb16a1649b69b9151699b3ba698da9a69888e66979971696c498695da926955a88692241d68eda3968c68b1,
  0x6d69c7f6d5eb406d549636d548f06d17a586d169196d168e16d0ca606ce91686ce91306ce49a16cc701d6cc2bb86c732cd6c593da6c413666c3cc666c0299d6bed9d46bddaca6bda3806bb5af16babaf76baac7a,
  0x7159251711a3557079b1b7068b917036c85700113a6fea35d6fe7a636fd18b56f77bdb6f3726c6f310cc6ed91b36ebe0a96e854866e648e26e3dbd56deeb506d9fc656d9f19a6d9f12c6d9603d6d733d76d6ac8a,
  0x750a8dd74f42f674d098074c026874beba6748b3ae7393ca6736b98c736645373331567323aff73231de73002f472e63e672c144b72b745f725aac1725510c722c95271f536e71ce3aa71cc33b71cc1b57188c1e,
  0x77813f0777984f7779848774fca0774f0ea76c634576bd08a766e9ac766d3357666935765492a7621bdd7619bce75a639675a22037583a24757f2bc757d48c756f3c7756a3207557a41752148275151e1750a91a,
  0x7a2e9af7a2921b79fe09d79e921e79e046e79bf90879abaed79781dd795e9d1795b17a795b11d79523a2792491b79223e178fd02378c32b17894474787aa6a7846c1b77fc46b77b6a4f77a583377a444c7799ab9,
  0x7bf83267bf78e37bb3b997ba196e7b9cab27b63c577b579767b5791e7b4e8c77b4e8857b3db7d7b1129d7b0f3d97ae935a7ae49c97a9f2e47a91a897a4a4c47a3c4337a2fc387a2f40b7a2f33e7a2ec087a2ea7f,
  0x7d8f90f7d8f8ed7d75c647d729ad7d6f36f7d653537d631db7d5fcb27d482a07d3520e7d27c397d21bc47cce4297cb6c0f7caea077c7f0bd7c7f0727c5d8647c4283f7c35a447c1ea657c1d16d7c1d0cf7bfecbe,
  0x7ff62367febb1f7f94bb37f944557f77a597f5e1e67f2eb727f20a457f0e2c67ed713e7ecdb307ec81157e7222c7e5b4aa7e42bde7e0cba57e030207de68fc7dce0c67dce0897da9a7b
]

private def fiberData45 : List ℕ := [
  0x28c311026c168026c130023d8930211b9701da4bd01d601901c609b01ba8c301ba8a001b944c013c4bb013bb27010f3dc010240c010233d010228500ff47200bd3a500bbb600091b850067c5800491de00339dc,
  0x4a5a8d049b95f047c42a0477a6c04621a304578c704578850432a0604313d603f40d303ed45703ce96c03ce2fd03ce17603ce11e03a88ad03a788a037c3f3036fc2502daaea02cb3b902c0be502b53620291c00,
  0x67296e066d99e066641606661a60665c1a0654a1e06413b3063e021062d10b062d0d605fc01205832b3057f34b057823105662470532a23051204105100f2050c966050c93204ee42404e502f04d70d204cb43f,
  0x9d124d09b74c1098ea1c09860d708ce92908c710708adcb9089da0d0890b1d07b807e07b8063078b8a2078b8750788c53077ca76076b48d072a2a107292bb0720882072087a07103ef06efbe006ce2e30677003,
  0xc8b4010c8b34f0c7db640c421460c420e80c2197f0bfe8ae0bb7b3b0bb79b50b594190b392f70b089240b089050adca940ac2b980abb2ee0aaca520a9bc760a891c30a843ca0a6daeb0a1e82909e5b1e09dfa03,
  0xee336e0e9308f0e823fb0e802430e682b60e6232c0e5fc500e34c430e270990e270620e193d80e0b9880e0b9690df22400df10390dd829d0dd69800dd24700d76b2b0d52b220d1da810d04afa0cd145a0c90319,
  0x11e28f311b6a2811b2c7f11621d310f9c4d10e913a10d2ad810c547b10adc0710ad9ae109c03e108f48210523ad1020237101e16b100d9cd100a23f0faca630f333470f331a90f172cc0f0a2000f00bc30eff83c,
  0x151099a151092c14f336814ea06614e80b714590261453245142d080142689e1426876141ea6013881d513561e5135018613500e01349a8612f18fc12e53fa1296a1f12681dd125e432123b161121418d11f98a5,
  0x1675a29166e9d71663b431663a6f164c8ee1647a5316468221623c3e161a2d01611404161134c161128015d138415d014715d012215a6134159bcc315809791580376157dcb11558859151d923151d901151646f,
  0x197bb6719794bc19441b319101f4190401618fbc4118a79491899971186745e185a0fa18439a21835a3b17ed0ca17ed0691775052177504317360a817360871718993171895e16cfb6f16ad13e1688b261682a4f,
  0x1caa9f81c960331c6246e1c4f9c41c4ec3b1c4d4b01c459f21c43b7e1c1c1ff1c0d94e1c03a6a1bc4c4a1b863ff1b65a911b413001b3917a1b3911d1b0f49a1aad3741aa5c3a1a183c81a0f99c19cec8c19b8983,
  0x1ee42821edd3d41ed7b3c1ed79b41ed3b6b1ec43e31eb08b21ea1a351e940601df7a9b1dde4831ddab661dd12fc1daa19f1da8cbe1d622461d5d42d1d3acac1d1f0ea1cfb87d1cfb85f1ceb1311ceb0f61cb11a0,
  0x2265484224ec4b224621021f882321f63e42174aca21538aa211fb912116ab521118cc210593820b32d52083b07207848520404ae20239db1ffd1e71fe901b1f984bf1f6f91f1f6492e1f308c01f0c3031ee48de,
  0x24720fe241522223fa3b123ee3ea23d049723ce9e223bb0a6239637d2343a4223418b42341861232fa9623149752313a20230ca9322fe35722f52d622e78b522d3c1422ce4a222a6b9b229e1ad228911322890ec,
  0x265ab9e263ebda262fbbe261b82b260bc17260ba7a260b9a7260640226061b025fe3a625c437225a4c6125a029e259d3782592c8f2586830256ccb42510c98250f30f250bc5b24faa57249d32424914742472157,
  0x291918129191162907c3d2895bdf288d25d287890a28724af287004f2870048283691128118da27f73f127ce91727c34a827bba642779a2727281602719c0e27168bb271689126dc92d26d7b5426a2abe2694bf5,
  0x2b569e82b4341c2b32b1a2b223592b14b532b049f12af43e72af08b62ac8bbc2ac0a4c2ab5baa2aa73732a61a8c2a613712a343042a198012a0aa5e29dd08e29ca9d629aaa012990a4e297b162297b0f12939af2,
  0x2e462092e2097c2df5afe2de045c2dc28572dc28462d8d2d92d434992d34cc02cfa9c92cafc062cafa7d2caf9b12ca68532ca68472c943822c6f2562c4a0322c2407b2c06c7a2bf5c282baf3c02b99a0c2b942b4,
  0x30cf03130bd8c430b880d30b880b30b7bc930a406b304e22d304bbfd3046814303cc59302647e2fdd0a12fdba022f8aaef2f7041b2f462c82f23b2d2f1230b2ed03c72ec5a8e2ea935b2e8eb402e883d32e5c452,
  0x32fec2132e6a0b32bf9b232b72af32b018b32b00f532a181032a10003291bf632802cd326b3d7324d2fb324c46231f083831e931431cc49d31b88ab31b886c31a51063168b56310fc4030efc4630eaaf430e7b99,
  0x35a034a359fc27357d037356721a35280c1351932535189fc34fabd934f4cb5349cc4e3483a8f346abab3417b5c340c2df33fa37f33e1bf833d308d33d306a33c826833b533f336335f33581b83337bc233104ba,
  0x3874b0a3834c3938209ee381f05537ac9ec37a9aa0379314b3793110378107c374db8a3722b9f370088c370086e36d01eb36b632136b2c34369a3e2368f2ff3687a5c36690e736678b836678b03654a8835e038f,
  0x3ae0a083addb583ad70543ad704b3ad70083aa637c3a820113a820093a5129f3a4d2e23a1b3753a193f239ce331397bbee396e840396b2b139651203953ba8394aa3a392dc65391dace38ae422389f028389439d,
  0x3d6cc513d56b133d25c2f3d2187f3cac9403c9d3393c9d2833c94bba3c8d8eb3c868a73c868833c40a333c3c4473c35bce3c02bd13be94383bcaa073bb81c53ba62dd3b8b1ce3b510b33b5105d3b500493af9824,
  0x3f914913f8d3803f692593f5f4693f584203f4ac5d3f429823f429123ed137b3e83bbd3e5a3cf3e55c183e55a793e559aa3e4c3903e23cb33e061a43df341d3dedbc43de1be83ddb38b3dd8c0f3da7ba73d86323,
  0x41cd13c41b92ba41312e4412b850412b84c412a80e411515541150fb410e196410e10240da4b740da47340c5c8140a83f040a481a40852e140454a33ffd40b3ffd33e3fe846b3fd4bc13fc9cc23fb98703f9eb5e,
  0x447122f44689fe44622f844128964403b8643fd27c43dc99143c23fc43b997d43b9948439492a438920443712b94328ad44302a3e4278bcd426ea30426c9e1424d0c2424d0a4423b46d41e333541e249e41d9a0e,
  0x47b6a1647b3377479d9e9479d3cb478f14c478f114477f15d477f125475f97e475f9444727a1446c497b4695361461981545d0c79457243045698454556341455627444bf2da44bb22e44a89924496b3844969b6,
  0x497986449773e94963c71495c0024952b55493eaac492a26d49280ef491f10049119cf491083548fe1c648cc3944894c314892c68485295148468bf4846890483e3a947fcbeb47e514347e512147d8ba247c82bc,
  0x4c609984c142f04bdf9784bdf8e54bdb2704bdb1ba4b72c6a4b372a94b291c24b1691c4afb32f4aa19df4a8a4054a8a34e4a8a27e4a5d1cc4a4fc9549f617249ee98f49ee93749e748749b8c7749aa2cb4987be6,
  0x4eb78204e9b3a34e954934e7d1d94e11c0d4e11b3a4e11a844e0bca04de58c84dd113b4dd10d04db441f4db41d14db1c454da4a4a4d99c3c4d7cb794d1923d4ced89a4cebcaa4cdbb814cd28254cca9ea4c9e334,
  0x506c8c5505997050562f1504403a50430f95015c9c500f8bd500f8724ff6b894fd89d44fd39ac4fc94444fc84104fc83444fc82734f943884f762d24f6dbec4f49a8b4f319cb4f21c124f21b424f21a754ee1ca1,
  0x52c51a1529f163529f0f05296ac4528395b528392752632c35243c90520431b51df02751c442c51c30bc51c30af519ebbb518f392517035a5155b6a514e00f514e00a513e00c51101d850b4ca450b120a50aca89,
  0x54b401854a021854519e3545141e53fd05853fd04a53f0a2653e616453d1b2a53c09fd53ad3d2539f942539f8e953711ef533e4b6530d3a1530893d53088d55305ac952fc1f052f91d252e502e52dd2a552d7a5a,
  0x57b5ad757a20675799135579847c576991b5759c6c5758bb856c0a6b56b403656ac8d856968135684aa7566027b561db2955f8bb255f7c1555ef8e255c8ae95594c23558dc88550713f54ba80554b795854b78fd,
  0x59caa2b59c32dc598cadb598a38d596f2a3595509f595509459549945954904591c133590b84d59083cc58eac5658e489258e1ad358cf2ab58b136c5882c78586dca558678865867879583aa995818c3357b89c7,
  0x5b1b3375b1490d5b131735b131545af7ac75af44115af42725af41bb5ad001e5aa59745aa58e45aa32ae5a793085a5c2de5a59bde5a502b75a4e32e5a189f95a03bc659fb49f59d798a59d796759d303f59cf1e4,
  0x5d1fbe15d09b1f5ce54635cd4ca65cce85b5cc726e5cc71bc5cb202c5ca322c5c570815c158c95c0c0ce5c0a3095bee2615bdc9845b9a1155b9142e5b8d81d5b899905b899365b732955b6c49b5b4c1bd5b1d10e,
  0x60cec8060919be60671f76016195601615c5ffd03d5fe49085f82c555f6f2785f6f1ab5f6429a5f338b95f338715ef3b165ee30ac5ee30685e7f9c05e5f8175e48cb25e483505e2530e5dcc28a5d542055d3b945,
  0x637d31563528cd634a0cb634a09d634a06d632d94f632d8df631721762fe49262eeaa662b904e62b904462b7ba062a0cb86253403625334d621b088621ab1761989ed6191ac06179265614d48a611903460d0b05,
  0x66838a36683895666c310666625f665dc8b6617b0665fc30165a389865a385e659b2216594ac1654dc48654732065340d96533b51650ea9764e0ca964dfa1164d5ad164d342b64bbaf564ac9f66423486641f928,
  0x696fa5b6965aed694cbf4693f42969072e768f887768ef1ca685089c67f998767f98f4678591a67858dd67752c6676f10f676f0ed67323936719bfe66ef9f566c7b9666c38e366be48e66bca67669530d668c18c,
  0x6b5eaec6b398566b398426b36cc46b079416af02256aed3b06ac738c6aba02a6aa7a3c6a943836a874896a6385c6a4e2876a3f3526a3bb706a214a76a210066a141856a140dc6a121656a0095669fc24169dda9c,
  0x6e092bd6df1bbf6db516d6db50cf6da99776da99536d82b486d829a86d79ae56d72a546d4d4646d3d14a6d392aa6d231976cff3b66cff39a6c9baad6c964966c7d2326c4bb126c3339c6c143636c053ac6ba73dd,
  0x7025b33701cc546fff8076ff1a386fe5c096f972246f4c2586f424086f4227f6f421af6f033326eeb4376ee419d6ee33b46e92af96e868be6e71a346e6906f6e462b86e42a156e32ab26e183496e181a56e0c9e0,
  0x727316a726515a722aa2a721dac271b60c671b608971a795071a78db71973c57150c36712e413712e271712e1b970dfaf370c520f7080b1c707db95707590c70674497055336703fc6670371bf702692f70268f8,
  0x755fa77755330c753e03b753381f753347d750908b74f83f774d423974cf8ba744ebb57428bdb73eb15973dfaf673bb36d7387c26738414d7375cab735101c73388517335a627318c0a72ea1fa72ca0ff72979d0,
  0x785e298785b109785b0d17847aa4782207378219f377e329277dd442779d9c8776e8a97757b8e7730b6576ec3b776bba5076999da7642074760f2c576052a275da3d575d3255758e926758e903757b37a7571302,
  0x7ae6a127aaa3ed7aa61397aa4bae7a8b21b7a61a667a4698e79ea99b79ea92b79c6baf7982abf79823457975a13797221d79683187953a3679359527926290790ec35790d07878e73d078c24677896c94785e82d,
  0x7d9db307d8b3697d67a197d398047cfa3a47cf4c5f7ceca4b7c732cf7c620847c182447c143287c030e67bfc1197bfc0e17be535d7bcf9e67bce3877ba93f97ba344f7b82b467b674607b3b9b77b332517af52a8,
  0x7f79a697f6f2b07f684ad7f5e96f7f5e8d47f389fb7f358b17f0b1997f031c17f024757efb1897efb0f77ec08977ebb8657e9a85a7e882e07e571187e552497e4b2487e3bae87e0dae6
]

private def fiberData46 : List ℕ := [
  0x20eb2f01f53a601ee38e01ad3b001ad120019a4a60171caf014721e011d23a00f88bc00f88af00e820700e716a00e5baf00d505600d504200c433900c428300b723d0080a98006bbbc0069c25000a1d100074a8,
  0x3dd25e03d70ea03cf1bf03bb85803bb84a03b4b82039f94e039f2990379391036bc78035782b0346a5c0345c9e0342c1e030095503008fb02e22a002d7bfc02c0b3f02c048902bac91028d4700271b7e0252bfe,
  0x6300b7060336b05f49fa05f22bd05deb7b05c285a0561239054e859052ec5904fc20a04d0be104c9892049a157049a0fe04692cf044bac004470d9043ebec0434247042fa610425b7f03fe96d03fe8cf03ed9b3,
  0x8cf91708988ad088ec8e08861c20861ad808418da083d38507e53d007bf1c707aaadc077b9ee07631a3071a1d60708afb06c646d06b9c7f066e8c80649b30064623006458d80640960063e310063b38c0638bed,
  0xba03dd0b9bc240b85b590b8191b0b7f13f0b650cc0b57a670b048f20a818040a7d90b0a7d8d60a670520a670430a6299f0a4141b0a2d4290a1a18b0a1a0f509d003b0944198093c49a093802a092281908fe373,
  0xe739d90e6c3090e67b290e162010dd81190dd80e10dbc4380db4a5d0d934a50d6f2c20d5dc0e0cb4a7c0cae3fb0cad0c20cad0a40c863d20c7bac60c6e8860c6e8790c46ca70c411bd0c253d90c061910bd91c0,
  0x111b26f10fbaff10d492a109ccba10938c61093889108d249104eb231043b00104089b0fc78100fc39470fc39220f7ca080f764560f62b040f00ae90ee4bb90edc19e0edc01d0ebb82f0e97ac30e79b9f0e77bd1,
  0x1454454142e94d13ff4c313e34b513cea6413bd3e813b6c7913b52b3139bbe31351b05133fb1c133235f132222212f502c12b63b3129a268125cb1f124921012381d4121284511f193411bcc21114013a111b343,
  0x173dbea16e146416cdc5816a299616a2902168b2b61681be7167a235167483816464c11644ba1163843d15ec00015e541d158e026157042f150a83c14d240714d21ae1482266147b93b147b8d014721831465a9b,
  0x1a5c0e31a4e8ef1a20c5b19ec2d519a4213194fae5194f3011934034190b186190b0e0187baa218740971865aea1820bcd180f3a517fa9c417db95917d641617d61a617aaba817953c31768c95175789d1751c39,
  0x1c6b9ac1c698cd1c56bbd1c4820f1c440401c231851c230dc1c1c16b1c0c3f91c0c26c1bdb0ab1bdb06c1bc622b1badc731b662fa1b5ab381b5a9b61b4099c1b3f3521b2f3951ae83e21a878b41a878611a60263,
  0x1f602961f1c2e21ed04501e614b81e5a3501df584f1df58481dbe4b71dbc9e71d9910c1d8a92d1d709791d6e0a81d6e0871d62aca1d5f8311d2baf01d26b931ce84a21cd93251caf3c51c8d4281c83b761c7a362,
  0x22901362271c1a226e18a226e167224b4482233334222c1402200aee21cc9e921bf46221b738f20e924020c72a3204e2aa2028b67200a3cf20081511fedb281fc80de1fbbbc21fb117c1fa81941fa81041f9cad1,
  0x250531324d8c3e2494a252463cb42447af3243041224303422430275241c42b241b07823de16823de13023d541423a32d223a1b4023773a4236f25523483d52332029233080c22f1bc822a12572299b5b2290190,
  0x28852362884224286839728641c3283c24b283510d2807b5527ea19d27b906727a4c0d27a4b3a27a4a84278ba2a275bbc6273f93526eb26b26968802694bae266915026690db261e1f225f846825d542325cb8ee,
  0x2b269bb2b13c9d2b121802af6a062aab9f82a9495a2a7ba312a6dbb72a532e12a323b12a264152a183ac2a094462a0630e29e0ad62974486295c2a1293f0c0291c975290b2db28c2a4c28acb2028a9006288d1df,
  0x2ce60172cd48cb2cd486d2cad04e2cad0442c9c25b2c910c92c869a02c8408a2c7ac002c6ac452c5cb6e2c5541c2c519152c44a112c34ad32c09c852bdc3b52bd22f12ba6aac2b851492b62b982b26c112b26a72,
  0x2f0a8d22f022ad2eea0b52ea93f52e22ad02e16b792e153ba2e11a042e0200f2e0200a2df64992df1b492df19a52ddf3372ddc1742ddc0e42dc424f2d7bbcc2d6d0962d3ebaa2d304432d2fc662d28a5f2cefab5,
  0x320ea4331e644e31a63ad317a06531699f4314a28e311da86311d96c30fea1730d7cad30bc97f30b7cb1309eab93093049307a427305fc2e30482f8300d436300d1a22fda3872fa21b72f81adf2f7498e2f73477,
  0x347b34d347aaaf34782c1347600d347600b3474363346fb9e344cbe53441aa63434324342c345341343b33ec3a333d6b7a338e9f5337812f33780f83373220335199932c32e6327c9523270481326a8bf326a890,
  0x36dc0b836dc0b036c7a5636bf81b36a9b36369bb26369007d369005f3643cb23641c3c363a32c3619c1935fb9f935ed49f35a0b72355c3fa354b308352a360352702734feb9934f4c5734ee17b34b3252347b403,
  0x39431b0392fbd339108b239049d338dac3a38d8ca438d58c1385717e38571443853caa38482f2383731638171e0380f0ff37fe25037af40437af34c37af28037aa05037aa04c3797aa73723218371c45136e0b75,
  0x3d2a8743d1da6a3d16a593cd194f3cd18df3c859183bf69e13bdfb563b8347c3b71c6e3b14b273ade2f73ac7b6c3a7fbff3a7fa053a550413a2105c3a1b06639fa0ac39fa06839e1001398a851394390a3943402,
  0x3e672b73e4f3893e46a4a3e118c73e118853e0ea583e0e44c3dfec4f3df71243df71053df19eb3dd241f3db98993db98623da14263d9c9093d9c8d13d9c1db3d969de3d82c013d82b4f3d7e2413d7d29f3d5982d,
  0x40ae31b408d3944064a9a40628a940610b3406105d4057c533ff13883fe50be3fd5b5d3fcd22f3f908113f908093f5ac6a3f4420c3ef53ca3ed9a653ea586b3e9f3eb3e9c8603e974173e9727a3e971a73e938c4,
  0x432a91c42dc10042bd16242bd0f1427f34b42602b1425633342551394255088424b1a4423d3184213015420d29541fe3f241a9bbb41a60f34192c764179ade4110081410c07340ec3e440e8bc940d1a1240b003e,
  0x4581405458134e458127e456639d45221e4450bbdc450422c44ff96344ff8f044f5aec44b5c0f4495035446c493444d3a04444216442b9e6441ea70441e9ba441633544162fc440342043eacc443d4c7e4347a97,
  0x488598448809ff48802be4845870483f195483f15c482f05b4820a2148074b047c300e4775368475d312473016e47264494699bbe4624022461a30745b309a45b299345b295e45a6b1a459db9645974ae458dcbe,
  0x4a6fc964a4c4ac4a421f34a2a2194a09c6049b9b1d497bbe6496c32b49692f6495c9d0494e44749008a548e239248df98848df96948dac1848daa7948da9aa48d8bb248b595648b146c48a334848a31a84889b0f,
  0x4d098534d098474cbd2f94cb51ca4ca0acc4c8e1314c8e0f64c7f3d44c61ba74c4a1294c18bf84bf19da4bd7a294bd4ad74b323034b2d01a4b1d36f4ae99d74ae8c5f4ad8b9b4ad22884ad1a374a9936d4a92b0b,
  0x4fc30694fa32344f8d44a4f833f04f60bb44f602b04f4d2534f0a4874ec901f4e8408e4e6806f4e4e8934e394324e00c5c4db70244d98c844d921114d772234d6a15f4d4216f4d420d44d2bcc04d193534d0d9ce,
  0x51e78e551e781c51e4a3f51e11cc51ce99b51ce92b518287c5172202516309c5149289510c97a510c91d50ff80250c237150bb28750b818f50b813750b2a6950aec8b509e9c1502a8d7501cc8d500f1cd4fc30ca,
  0x538d3d7538aab45388472536837d535ba1a534b32d5337386530ba1b52f12f552ec9dc528fb57528523252833315282943528292152752cb526611a52660dd522621c5212b84520e9f15206c9251e797851e7972,
  0x5653a455617107561314656130e8560f0e755b1ca955abaeb55882bb5574c3355703b6556489e55648765561b7854ed1e554a108c54a106e547d0e254743c153f2c3153f1c8f53d024e53c4a3b539eb47539e9a9,
  0x5925474592403758bbbe0588706458643d8582946f5764a0e575dbde575109f57510945719ae8570f81e56fea9256c92a956ba3ef56a6a7b569288d569286a567b9fd5667ace5658c135658a7156589b95655b90,
  0x5c161c95c0dbc75c0c4b65bb1c715b6cc225b6a0145b4a24d5b400ce5b0cbc45ac047d5ab18bb5ab18915aa03da5a882a55a4bac85a2b10f5a2b0ed5a212bf59f1bce59ee88f59dc93c59c9b65599ec6b593ccbc,
  0x5ec14b35eb3b065eb2c5e5ea39f75e8e3d65e55aba5e503db5e474755e450365e1e45d5dab20b5d471d25cec0c55ccf88b5cc82e35cb3b195cb3a5a5cb39cf5c899425c898e95c873515c679085c324a35c1f35c,
  0x613e02060d39c660bf9ea60bf92660bf903608e452601a30d5fe40b15fc69f05fa522d5f9ca1d5f9b1dd5f7010e5f61b145f349875f348f45f23a0d5f11a465f0b3ee5ef6a9c5eca1fb5ec5a945ec58575ec5846,
  0x651d1ed6500a8a64b3c4464a73806437cbd6427c9c63eb9e863e785563ba4426367a6063450aa633e9656317a8262fc2fd62f839c62cb02562bb45a626494b626491061e901361e8c67618e07761660a1615b494,
  0x688c228686bc7a685880767a9b5867a128167a1214679838a6768021673831167313f166e81ef66d68fc66d5970664b0eb664387b6642c98663034665fc40965b948a65a795865a78fd6588b9a6535b6a6524200,
  0x6b1b35a6b12a916af09e36abd0c36abd0a06ab5a2e6aa797d6aa79486a92ae46a8d1926a339be6a2eb646a2b8986a2b85e699da6e699d9bc6994233698d1b2697ca516972aef6912a6d690c8a668bcbf768ba03d,
  0x6d331a16d2aab26cedb3b6ced9b56cd82776cc6a8c6c6883f6c25cb96c20c0a6c13c7b6c0c4696be11736be11546ba39d86ba123e6b968186b88c356b7a8326b632c56b5fb8b6b443cb6b36ca16b35c406b3383a,
  0x6f969b16f4f2da6f3714c6f371146f2629d6f23b8d6f0632e6ec12546eb548c6e9f19a6e9f12c6e83b836e82acd6e69b156e58af46e52b416e52a746e03a426dcec976da3c906d9cbc06d7e3776d6130c6d5d2ab,
  0x726682371cb11f71a2a93719d9ec718d8e671888f971814bf7106b2170f3ad470de43770c9a7670b6ac7707e8b670609c870442ae701e3177002b8170018306ff493d6ff48d56fc70086fb3aed6f96c066f96a7d,
  0x73cc87e73cc863739e9e27379b61736415d73641257353997734d0ba7334054733404b732f480732e3f672ee2d972ed15b72ed12772accbb72a3c1072a3b4472a3a7372a3816729cbbf728580572709d5726db22,
  0x75eb92875e93e975b62a475a5c2a759f0bd759f072758eb697573455756a0397520c65751f227751c10674f620374f601274e84c274d044174c64a074a984d749ab74746a49b746928d746298d743908474109fc,
  0x779c8287796a48778a976778a91e776f92e776d2a877601ad774f189774f0f7772f28b76e797176e197776e195376dc18176dc11676c382e76af18276af1127693244763d0b9763d071762a35e762529e7611482,
  0x79258d3791f3b8791e23c790a8ae78eac4b785c164783fc0c783fb3d783fa85783428f781eb1e781e2c9781042c78090a7780908377e788277e787a77e13ab77c183377bcb0277b4b4a77b29cb77b1b7077ad430,
  0x7b329137b328ec7b201f67b17b667b020037ad687f7ad54837ad244d7aaf3fd7a7e2627a6b3a97a4ab2a7a0c93e7a079417a0722679f9b5479e8bf479cd94579c9c2d797d2e779749667974932796637c7946a09,
  0x7e612787e611ab7e60c887e54ac47e4e2387db9bf37d9f4087d9f27f7d9f1af7d7e8a37d7e8957d4e9617d418a27d418757d38c0b7d38b3e7d283df7ce74637ccc2dd7c162e07c01ab87bfb9387be794a7be29c5,
  0x7feba1f7fd733c7fd71b47f932907f649fe7f45c3f7f444347f3ab0a7f313327efe8fa7ed99237ed99017eb61b87eb5cab7eb0c617ea22bc7e993a27e8a98c7e88afe7e7b2157e72133
]

private def fiberData47 : List ℕ := [
  0x1aeaf201a197901903c4014b1c80144406014427d01441b1013688a0132881010b19900f89f400ebbc700d590b00d58d600c02f900989230098901008eab1006d38f006cbdd006481e00561ea002d3e500228ee,
  0x491494045f95904282530421c8e041f2cb03bf07003ae2ec03a62fd03691d3032e97e032e944032d01702bb839027c14e0278c2f027498f02749370262b5f0256aea01f939301e517201b193501af80f01af80a,
  0x7f6908078bb24076dcaa06db40b06db33e067d49d065c35c0656c9e064793a063731c06140f905e418905e40f705a42e405a04370560a17055f853055f847054e32f053fa0305331c4052708e0519c5905001fa,
  0xb463fb0b381f30b2b48d0b2a2b80a609640a5d9090a5d8d10a4435e0a3f8410a0a8d80a0246e09bbbab095c8ae09591d1095515509550fb09514300950af1090c83108f781008b8327086ab3f0841c3f0815aeb,
  0xd869580d868fd0d858da0d851e40d79cbf0d784240d191ef0d0894b0d089100cf896e0cf635a0cf0a0c0c8b1ca0c5aa0b0c57a9b0c482ac0c2eb810badcba0b9819f0b96ca20b869f80b653450b48a630b4847e,
  0xf6c0bf0f6c0900f5531a0f492100f3cbad0f1fb390f1fa830f168aa0efb25a0eca0120ea73010e0923f0de8ad70de181a0ddf8eb0ddcba10dc48b60dc347a0dbeb510da84b10da7b5b0d9d8770d989c10d981eb,
  0x11b73c511aa36111874811164b9d11410921136b8c112d990112d936112c9d010cf4b010b1479109b233108b30f10739be106c1001053124105310510219b30fe54700fd032b0fb405a0fa31f70f851c30f6f38b,
  0x13bd21c13a4bf4139fbca1396b6b139547813909cb135fad01352bcc1342c4d131b17d131b1481305168130513012dca2612bf8c012a1224129125812619831230c72120b3c311d719b11d712b11cd94f11cd8df,
  0x15ff98215ff91215f887315e7a8b15dc0c715dc08515ce426159ead51597c20158b1da15801e5157fc77155eb57151e16b14c5a3714c58a214c58751485c4a144ebd013fe99713edc6213e635013db3f113daaaa,
  0x1844b1d18348b11818b17180c1b217e537c17b93d8179dc3e17954b21791bf81770c8c1751ab5173833817381b61731821172022516b4818167a07c16480be16371e1163302a163084d1628c831620ab416112c7,
  0x1c02c251ba63561b828521b828431b7dac81b7201d1b71c891b4482c1b229fe1abeb831abac741ab0c231a5b2ae1a362e11a0690e19f391319f38ec19d13a319accb4199211919920e1196a8ea185ec3a1845384,
  0x1db4b671d9e9de1d718cd1d710671d6c1a41d5403d1d523851d401661d401321d3e8161d2d1171d2ab711ceec5c1cb73d11c9d9d51c6fc291c6f2381c5640e1c51c561c51b921c51aee1c34c7b1c2ebd91c21c2c,
  0x2111914210603a20a187f2092ad12027b97200b4521f87b951f4e90a1f33bbd1f0f42b1efa3c61ee509b1eb03b31e99a941e98b5d1e85bae1e7b47c1e5e09c1e5b9f91e16a971de740c1de733d1de72851dce1f6,
  0x230412f23040f822e690722c1c1722c1a7a22c19a7228418722840f4227604f22760482240496220da7621f59bd21f32e621e029c21bc03f21ae96221ae8f1217fa62216ec9321581cf2143a012135295211194c,
  0x25a1c922587be8255f31e25522b62551391254c9dd2546b9624f8c6424db48824b4c0224b49b024953b82483bb624524a82448a3d241f349241f1a523da15123ccb2323a128e237e30323602e2234118e2316025,
  0x2761066274ebed274c261274c23c274ac04274ab4c274aa80273e88d273e86a270ac5d26f2a4f269c0a126952a7267f93f264e3e126384ad263231126162c5260f249260d87d260d85f25f028625b30bc25b30af,
  0x29c229329ba00229b346729ac3b229a827b295da50291603e28f036228de22a28d702628b492928943742892266287ab362858824280a405280a34e280a27e27f7c1e27ef21b27abb2027a01802778854277884b,
  0x2c23b372bf53fe2bea2992b84a9a2b71c5b2b630882b514992aeeadb2aee4352ae83182ae6b412ae6a742ae44462aa23ec2a941d72a5d36d2a4d1152a3d2482a1341429fd81129fd80929fc01b29e88d929daa5f,
  0x2f110a92edccc42ecb05b2e8dcb32e6b3f92e418272deb9e92dad24b2da98b32da985d2da03002d88b8e2d80b7a2d781ad2d46b892d3d9b72d39ac32d1196f2d118d42ce7c9a2caf2522c9f2322c502cc2c4909d,
  0x328516032774c232688de32511f232498f231ebafc31e7b9c31cc22d31ad2df319abfa3130af03111a4230f086b30ef23a30a1a433013a5430078ad3001a0e2fe88512fbd3072fb330d2fac83b2f509862f508e0,
  0x349b2d6346898534688dc345737634524683423a2b3419a47341326d33c3b7d33c10cc33ba87433afc57338f3c23363beb335d30b3356c44333dbd43329928331c0bd331c07233050063303a1332ef15232d3a8a,
  0x36e894636e88e836d23d2367e106366e1ce365d34a363a91f362a412362a342362a275360902d35da8e335d53fd35b00c235b00a43515c1f350987834db94734db92234d882934ce97b34beb6634b4ba2349b99e,
  0x395383839263ea392202338eda9138bb0a338bb095389eba438962f83877bcb3875a0838118a73811883380846937fea3e37f2b8037d2bfc37bec65379b3da376c3c0376111a37610dd375b2ca37284ae3706a3b,
  0x3b989503b988db3b91b313b3e4423af1aef3ae4b063ad732c3ad20c13ac84a13ab601f3ab12463a67bd63a568c93a184133a182713a181b93a1132139ff86439e598139e591639cf2cd39cb390397b194397b104,
  0x3d0d9aa3d074323cd7b163cb7be03cb016d3cb00cf3cad9743cad8e43ca7aad3ca51f13c904193c8e13c3c7d1573c7d0fe3c743053c5aa193c283f23c009763c0091e3bdec2e3bdc0c33bdc0a03bb92a23bad9b8,
  0x3ec6a873eba9933eba95e3eb513d3eb50d53e994553e5715b3e571273e46a593e2b8803dee3d53dda3bf3dbfb483dbf9a83db70563db70423d751d23d5bbe73d539733d539543d1eb473d1e9a93d0dc183d0da79,
  0x409a0084093411409327240931bb404a84e404a8444012b464008c8f40072903fee0593fbb11b3fba14a3fa90503fa904c3fa83683f989653f95b883f60aba3f593d33f50af43f4f2bc3efa80e3ef6ae53ee4c84,
  0x42de88c42de86e42d42ff42c0471428f21142881404253c2741ffb6041ed98c41e4ba841de91c41d947541b14154174aa8413fb14412f9f0411e3e440fd19140dba9240daa6940d326a40c51e740c3a1f409a260,
  0x4621209461839e45ecca345ec95f45ada2f456832a45432de453ab7744b41bf44afc0a448a8c444882d8447d1cc443dc2144248e243c59a243992a04398b15433fafe433c897433bc49432ba7c431130443101db,
  0x49070f048e388248e387a48cc2d448b4b64488845e48428e6483dbb147f93f547f024447a690f47a68ed477e0b247794824775911471ecb6471e845470b3e2470aa5746ddbb5468a3b7466db9446642d9463c48b,
  0x4adec904aca1714abb8034a9dbb04a878ab4a8786c4a720494a6a2294a639a14a404034a4034d4a312ab49f1c3649e397549d2c7f49c940849c927f49c91af49ae239499e2c2495d39b4952a3049249184907163,
  0x4d773af4d429344d39c5f4d0e1e04ced4454ce78984ce785e4cd2ca04cce3aa4c8409f4c840944c6b9a04c58bf34c50b7f4c19b2d4bd64224bc9c604bbb4b94b8d3ef4b7cbbe4b202784b201ab4afc13b4afc0d0,
  0x50872a1501307e50130634ffd9ff4ff79204fd6ac94fb9ae74fad8fc4f98caf4f922674e899264e899034e83a654e448864e448794e3301c4e2a3224e1da5e4e1012d4e0898a4e089674df90404dc4c414da2365,
  0x52b00d752aa328529e0b8529e0b05293a14528b13e524ead251af28d5188c9b517f95d517f9255165bf0514990d5145cb751292be51192275101c6c50f51ec50db47650d089e50d087650c734350c726f50ac9c7,
  0x552292a551919c54f7b0254f698d54ed33454cd8b454cd86154b496a54a833254a430854622a4541cb9f5411c5a540895a53e328853c7a0253ae0b55395a6c53832825345bc9533fa23530545052febce52cba4c,
  0x56f847d56bdb5856acb6f56a9b635693473568f9e2564cb305632c48562a2815610032560e33556063785604bba55ee40d55ee33a55ee28455e22dc55b5af555b4c475575bde556094255608e9554d463552982f,
  0x59e208459d421a59a040159a034f598f8305961428595d2e0592787b590f40058ed81458cc43b58a046d584da31584c97a584c91d5802c0f57f1035579f2f757914ac576dabd576c245573b36e5732afb5720139,
  0x5d1c8015d17b8a5cf2b7e5cce0655cacc1c5ca94665c642555c2da055bfec985bf52165bf2a405bed19d5b9231f5b811785b810e55b6c34b5b2b8c85b2b0135b2a1d85ad5c6a5aa24435a9424d5a15b5559ffb75,
  0x6009a415fce31b5fbcbe35fb2a9e5f41ac15f3a2205edb2b95ecccbc5e631315e630f65e5e0ac5e5e0685e394955e3844e5e2e2e95e240935e1a0ff5e0f24a5deb4395dc52af5d4a1955d4a15c5d4920d5d3e2cf,
  0x62fa37262f84a962cf1d462cb09a62bfca562bc31062b714362b71216285c91626bb796264c87624f85c61e14b861c1cc361bfaf661ae2b26179a21617319a617312c615e03760b2ca76097c6f603c956600dc3d,
  0x6634b69663496c662bb8665ee16165edb1265e78ca65e7869659d9f5655d00c650fa0764e982264c125164b5353647f36c64798fa64511c064330ce632797c631fa18631aaa9630ec07630e9ae630b37b6308b54,
  0x68c0a04688f8056881a77687eb3368562ed684c416684c1a6682b4be680612e67faa68679f80067783ee6748ab767419c267303d767043a066ffb4066f829666f74b566f535266e7bbb66e5015669e9ed6661bb9,
  0x6aba1c96ab5a646a6a9926a683bc6a081fd69e032969de4bb69de46b69de10c69a8c51699321d6987c4f697b0a8697b087697914d69640ef69340c66934089692dc53692bb0c691099868fc3b468dcaa368ceace,
  0x6d2b49c6d26ae36cac8a66c63c316c3c97f6c2f2fa6c2f1706c1ea2e6c0fb266bca06f6bb9a5d6bb198b6bb18f56b954096b949fc6b902b06b86b8d6b561dc6b49bac6b364c06b2f3c16b2b3dc6b0dcbd6af59cd,
  0x6ff825c6fe2c4c6fd19456f43bdb6f38b136f2d4346edb8bb6edb8916ece1966ece1026eb20e76e9ba9d6e7c4586e51be96e33b196e0c0366dc048a6db44a46daaa366d9e4386d5dc9f6d5780d6d5780b6d42add,
  0x72a4a7072a49ba72499fb72153e671e7ba77176819716fa5671253ff711a9e3710b28c70ebba670e882b70d7c2d70c72d370b18b7708e2bf708d4c1705e398704d82070399ac7011abb7010a8f700ebf77006a28,
  0x74f78b974f787174f2a3474f142a74b5c857489a0a7469c3c744fb59744d828742b9d674238d2741a43373d0133736fb0e7364a00733ccab73259c57320a0f72e585772e584672d048672cb1e672c40cb72c406d,
  0x78898f3786d1387785bcf776fc54773b02e771c1d9770624e76ef0a576dc0607689896767f0d37640440762332575df08f75d32f3759ea987598ba5757d2c6755e977755e9537526bf6751d387751cb2e750722c,
  0x7b699ee7b6641a7b484977b2103c7b0cc1d7b07a6b7b012897af21e87aca9c67a981887a9816979f046179b894179ada35799339a797b9497958855794c3cd790fb8278f789978f786278cd480788bb09788b9df,
  0x7d6c8ba7d45c4b7d09a157cffa1e7cef3c87ce4aa67ca90337c68a127c3aada7c38a067c3329f7c0ec107c0eb447c0ea737be5bdf7bdf8c57bcaac47bc4ae87bafac07ba6b6a7b9da6e7b9d9bc7b9d1a37b74034,
  0x7fe3b3c7fe39b47fbeb0a7f92a5b7f75ab37f4b9847f30ca67f12b3b7f129b57ebf3997eb0ba97ea08047e4f0077e05a227e030587e0304a7de408b7ddc3737dd3b707dacaa57dabc1b
]

private def fiberData48 : List ℕ := [
  0x2eeb2d02e9a3002e017002cd88602cd8790295254027ca760231a7802319ab022eab5022689301ad0190199bb8014f3cd012fa290106c6a01014ac00b6ada008e28d00880e300852f3003d4990013bd6000d497,
  0x502c7b04c8c5804c54a804c438104ba90704b4b4604a8b2c04a38fc049bcb20491a460489081047835e04729da043e82b040906503ee34703ee1a903e73c803ab38e038f10c037623603334b5032e303030798c,
  0x80b0af07fd8d707f48ce07bd40607bd27d07bd1b1079f96d079f8cf079e84007851ff070f47406b225006ae85006ae84c06960c406479770647953062184d061ab9306143fd05a7ca9057c9b3051c1f5051c0b2,
  0xa499c80a05b5709fd2e009a6b4509a541209a534209a5275097a4500972060096a878094a1f10915c7f08ec0e608d995808d98fd08c492408c49050877c70087785308778470868a0d083793e080f82f080b0bc,
  0xc62b4a0c569470c569220c501c40c4e1fb0c431ea0c2d9b20c238bd0c238720c1c0cc0bf2bdc0bdc2920bd78410bce9a00bada530baa03f0b7da890b6a9fa0b498590afeaac0afbbd70aedbb90aaac810a90b67,
  0xe6c8de0e4fbb60e4d45a0e47c610e3d30c0e351eb0dfc8070df44780de2a4d0dd43e00dbc1930dbc15e0da43cf0da02aa0d34b910d229cc0d1248d0caa1260caa1030c954100c953440c952730c870300c64a25,
  0x116b08311638c5114ec6f111281e10e098210e0912109abbe105c467105898f10589370fe68510fce41f0fb3af10fb3a8b0fb3a420fa39d10f84ad70f77b690f554030f5534d0edb01d0eafb430eafa6f0eaf3c0,
  0x13223e2130296c12ebc1312eba7112eb9b912e943a12db16212db0f112d4a5b12b431a127503a1259422124896a122db2b122c933121e2ce1210941121028111f88cb11f886d11ef8f311ef36511e1b74116b0a7,
  0x15e1cc11596b0b1532c34151f815150780814da1c014c01ad14a83ca14920a814920871446add1416176141611e1414854141484b1409c041409b4c1409a8013fa08e13f94aa13df03b13b9a4f13a3396135eaf9,
  0x180547617fc9ed17f43f517c6a5c17b9bc1177499d174fb9f174f0671708b0516e7ab916cb03916a1a82169fc18169fa79169f9aa166ea5f165991916598e116398121625385160980d160980b15fa04515ebc1c,
  0x19aa09c19a5084199546b197ab16195a3ab19534b9194e42d192e0c7192e08519271b718fd25a18c0bf918b2c5118a933018954791893ac91893267188900e187eae9187a8ee185c923185c90118542ef184949f,
  0x1c4f47c1c0faeb1c08acb1c01c011c01b4f1bfa9f81bf147e1bd3a9c1b933db1b793c41b5db781b5bc721b530da1b432b61b1b1941b1b1041afb2341a981491a709731a709541a592e219ff31e19e8a6419dc20c,
  0x1e90a3c1e58b411e58a741e4e22f1dda80f1dda80a1dbd39e1dbd2d31dbd2701dbd1ba1d98c451d9240f1d76a081d724681d67b6d1d429351d361c11d334931d14bde1d11a9f1cab3a21c9087f1c7510a1c5d4bd,
  0x20c1bf420c194c20c1914208821c20791de2078c3020120c020032681fd44391fc523a1fb681c1fb02f61fad16e1fa1c8b1f869e41f801e61f7496f1f748d41f5407d1f5405f1f50b561f3506b1ee4cae1ed0c53,
  0x230704822d60142289b3b22899b52260020225e496224d11c22440242237cbf22313f72206852220684321e548f21d6b9021d635521b011321b00ec21a72d921a0a6d2192a23214e335213c940211dba120d4ca2,
  0x253e1e125301fe252e1d224ef36624e5bc324c8b6e24c53ce24bd1ee249f3c6249eb942496c3e2451a2a244017223e939923cf9dc23c7a0b23b80e223b612d239330023820c1237f28a2338adf230fc5e230704f,
  0x275c3372750888274f804274599827179b82713aa527044b726831ac268310926830d12652aed264a1cf263529b2629180262895626231d6261ec692608c4425cdc5925be22425abae825959f2257a8ca257a869,
  0x29bd2dc29b40a229b407529a9c412975b7229302ba291b1c62913cba28ffa8628d12a328c689928c686228bfc1e28bfbd02899acc287544328704952866bda285023727eba5627bc3a827a52c12787b77276b1e5,
  0x2bb02ea2b910352b831432b831212b428062b41cc32b19b8d2b1944b2af68b92af68712aee2662aeaa3f2ae2c9e2ac3a592ab28012aadcb62aa1aa42a6e43f2a2f29a29f13cc29e589d29d92d229cd90d29be3d5,
  0x2db2c8a2da74262d8718b2d870f52d62c572d4f0772d3fc322cfcaf72cfb4ad2ce5b332ccd13a2cb0a8c2cb09952cb095c2c730a92c644982c5d2f82c5711a2c570dd2c483132c414292c1a2e62bec0252bb3297,
  0x319103c318d4483185a6a315d3e6312a29331292fc3113be930deaec30b639730ae3503093a44305248c2fef37a2fee8ea2fdeb8b2f601202f258b72ee5aa82eda4bc2ed8c822ebd0ff2eab17f2e0f3a92debb1c,
  0x33c7a8333ad20e335d42f32f3b3432d8a0932a92b232a4a013294818328b99a328b92c3282abb324aa4b32330263223bf6322229132173eb31f644c31ca9a431ca1e831c316531b718631b70e0319eb58319b36a,
  0x358b2be355923d355615a35441663544132352508b351d829350293834fc20334cd2ca34bbbd1348f40b348f33e3472c09346e2983443a16343f248342c8f93427b763416b0633fa38933ed8be33eb10033c7b39,
  0x389eb79387f8313860aaf37cc21437c218337c042b379835f377d2e5376818137681163745c543726ac536f705736f704636d63f836cdc3136c108236c107a361d45d35f182135e514a35d79fd35ca82735c0055,
  0x3a7fbdf3a744623a450b83a450b03a422573a1030e39f3ac439ecade39e0c0a39e02b139dd47139918bb39918913929221392003e391142738ec17438ec0e438e643d38e338f38b714f38b70df38aca6e38ac9bc,
  0x3cae47d3ca2b883c7430a3c501553c500fb3c4607e3c460633c4325e3c3c8c23c3c8a43c339603c3185c3c19caf3c013623bf949a3bf20923b9826b3b770a53b710223b708163b6f3643b3f4423aefb403acb9ef,
  0x3fa79293f75ca33f50c3b3ef23a43eee1ec3eeab983ed83183eb28bf3eb28903eb1a523e974403e92b843e153173dc0c2a3db1a473d99baa3d7fb753d6fa553d4a2903d0b1a33d071e03cfc3803cf78ef3cdaaad,
  0x4136864411a946411a8e8410a9ca41030b641020c840e9a1d40c940740c91ae40bc91740b7227409b01a408102c406f88f40452614035bb340323093ff9b3c3ff99b43ff5b213fc29503fc28db3fab3e13fa839b,
  0x440fb6f440e31943f80d343b9bb043b99f943a419c439ebfc4376bb543589844345b714344b29431d288430544742ce3c94277a6c42693f2423fa0f41f020a41c621341b5002417e10e41649a1413e14d413b0ae,
  0x4785460476c02a475921b47372b0472d918472b93f4723cbb46ba3fb46b43d346b2b0145f5c0245f59b045912f4456194544f811b44d73dd44bc29d44aab1444781594436c84442b84e442b84444164ab44158cd,
  0x49d19f749a0b31498bcc4496c139493409e49340764903a9648f5acf48e913148e90f648e2ca648e0b4b48db26348c532848a7ac248992d4483b196483b1024826c8747f900547d192a47b4c5b4791c88478d233,
  0x4bff8f24be217a4be211d4bc19e34b932b34b7321a4b604284b5094e4b4e1514b462404b128564b128424b013524b0022b4aef0aa4acca9e4a8caff4a6097c4a4c1754a4abae4a16b074a043c749e9a6949e0096,
  0x4e658324e1d15b4e1d1274e091cb4de1b824dc81974da38704da249b4d8f9f04d773c54d74be34d46a604d1821e4d12bf04cf88eb4cdf37f4cd6b704cc382e4cb635a4caccb14c980c94c42c9c4c394924c0531b,
  0x5181c2e517c09f517c094516aa1051642bf510b21750cc3ee507518550750dc506fc80504108a500e2d64ffdbcb4fe34204fbf3b44fad4894fa4a024f833874f5f8b44f5f8614ed5c4d4eba1fc4e7c3084e6d310,
  0x54ba35154b4449549b4365492013545695754568fe544fa5d53c945653a119e538eb5c52e20b152ceb1552c311152a82fd5295cb4523d1c9523532e52191d3520731251fec4f51fca9951db09851db05e519e837,
  0x57848d0577398857739695771206575cbbd574cac8573e2bc57352185724cb056fcc9156eeaa256e5a8756cbcc055f610655e091555d03bc55c7b5355c330455a596855a5930554f2fb55330fa54d423554beb83,
  0x5adb1a55ab92a15aaaa625aa422859ec05b59c41d55986ac6596b32f595843758fe99158d22d558c722058b132758978285868cb358330ab583306c5832b8c5801ab757c3b3257c1baf57b2aa65785179578493b,
  0x5e6630d5e5f01f5e4a3ec5e3db1d5dd880c5da4a7c5ceea775cda4835ccf98e5cb4ae75c2521f5c1b3ba5bd9ba65bd50e75bc12d85bbe39d5b8d45c5b632265b30bf15b25c4a5b1f23b5afe9f45ae29dd5adb349,
  0x6165b366150134613f28e612f2c0612d2a960ea0d860d34c260d22a060a719060a713660a4b92609a4756092238601994260198e9600637c5ff5c775f94b7e5f6096b5ed03735ec6adb5eb58ac5eb58685e6eb3f,
  0x6351b54631cc08631ca7f631c9af62ed2d062e2bfe62db93d62db8d562bf15d62bf12562bc3ac629bbef628f1cd628c1616286417628627a62861a7627145f620592861ca31161c816461b7b9a6189c196166c73,
  0x65a533a65a528465952f065608ad654b405654b34e654b27e653d38a650ab6c64dfc4664ba3d864a72f564923b164748b564702e16463b2064609996446c6664411a2643d963643d8f06420c2564173636409241,
  0x689daf26866c33685446d68483d9682bc1d6804cbe67e384967a105a6776a7b6742212673ab86671eca766f23e766a540066914a4667ea956647204662db956609bad660832565d802365c2b6b65ae00065a540d,
  0x6b4a2396b449c36b3e09a6b3da2e6b0e8736af54646ad846c6ab20a16aad37b6a8bc7a6a82afa6a581ce6a4e02d6a0d06669f722269a80a369a8095693a1bd69398c369398a069271d4690a21568e8a3e68d7ab4,
  0x6e5a9f66e55a4e6e19a8f6e0fbfa6df3a456dad06f6d7c07b6ce28976cbf2496cb824c6ca28336c783e46c7390f6c738ed6c6ab226c6203d6c5892e6c54c1b6c2f4216bfe98a6bfe9676b76cb86b72a116b4fa32,
  0x720141a71ecc8571dc9c5716a9d9712c17b711ac23711445270f11c270e198970e18f770d581b70982a770861d070562b87040c0c7040b3d7040a856fda2436f992076f7dc156f00b486f009a86eb6ca06ea135b,
  0x759986a753d416753d1a675333b7751d41474e519b74e512b749bc357478c86742198774218f4741c1db741417e741414473fbaee738cbbb738c908731913c730932672f022d72c23a5726442c7236b68721c192,
  0x77e7abd77e2c0e77da3bf77c546e77bd48e77b998d7782817776a1bf776619f775a9c77730bb2772f8d976cdac776b7c6576b323176aaba776a735d76999df7692a657681359760bad17608c9d75b3424759988d,
  0x79788f87951c3c793d302793cc11793ca72793c9bb792b1e9792903679253a3791b20579042ab78cf95278c611f78b349078ae17878ae0e578a8323786801178680097855080781eb607814c6377f597177eca94,
  0x7b728747b55ac37b4e0037b38a007af00c67af00897ae5c557ad92e47ad924a7aa81d77a7d2517a5244e7a46aae7a39be57a2e8ba7a0b10b7a0b0d679f14a579cc87c79b8b1f79a1a2c797a338797a1b6797892f,
  0x7dc10347dbe3d47d968a67d781e77d531be7d1d95f7cc7ba07c984947c983f37c55bc27c3f1f37c2c8107c0eca17c078b37c0785d7bca89b7bb93617bb60d27ba7bea7b811d87b8017d7b801487b7a3ff7b76b24,
  0x7fc2b7d7fb294b7fb29107fb10387f902e37f8dbe87f783ed7f6339c7f4f2cd7f231e27f1db0f7ef9b2a7ed688c7ed686e7ed54387ec4a197e613d27e460587e4604a7de32fe7ddda58
]

private def fiberData49 : List ℕ := [
  0x255a500246cb102222ad02068ef01e402901dca4401bf20701bf0c90185878017db2b0153c37014ec990148229011d30700feadd00d948100d3ae200caaaf00a719d002f013001f946001f8e8001f200000b3ce,
  0x45a1ac0445c39044017b04221ee0411b4904119a503de81703c833c03c81b403889b2037a0f3036f13c034fb9403472470341854034184b033838e032eb9603250370324b0c02eb94302eb92102c69b7028c21a,
  0x6d807b06ca38606992b5067896f06788d4065d1c206511970647b3405e896505dc36805c4b6e0579bf205640f2055501b0553b80054c216054b17d054b148053dc6b052382d04af2c304a8bd3049ba03047c10e,
  0x96c20e094b093092d826092ba7708ea89708e6ca208e3ab108b8aab0887a7808879ab085088e083bb100829c5107fd93e07f8ad207c830207c529207a8b31079e945073f30a0702b7406efc7a06ebbfd06dba7b,
  0xbc22f60bb62620b7d05c0b61c620b59cb90b429890b428f70b3e1720b322b20acf30d0abeac40a8ba690a64c130a64a710a649b90a0549309f9b5409e6a8f09df02809d3b6009a8c610987c730978a68096f1cf,
  0xe1a8ca0e1a8690df52e90deb41d0de9aac0d9735a0d811c00d80b8b0d311b30d202a10d00c350d002fc0cd50c40cd3c460cc32480cc1c660cab32d0ca1bb00c8a3a70c6e0100c511ad0c4d0c10bd107d0bd105f,
  0x1065b6210310aa0faa29c0f93b390f93a830f7c4b80f74c330f3b02a0f284180f282790f281aa0f214420f1eba50f09acd0f059390ec7c3e0eb9a130e93c790e8095b0e809270e69c6e0e57a700e579ba0e4cc72,
  0x132f286130aafa12ff1ff12e234112e227412cc20812c52f712c00b11272ae7124199412419041231a1811eb8d811ddad711892a7117a3f9114ac741126417112627a11261a710f328b10b6c9f108742f107495a,
  0x16cf36516cbc4916b630f16aa23516694b516292bd15f2b2715f11e515e3bb515d316c15ba44415938ba15400b514d63f114ae17e14ae144149a001144e80d144e80b142ca1b13a6b57138214213820e9137222c,
  0x185f2ae18583011849b6c182eafb1828c67181f3b31804ca517f81a417d48fc17c9b7617c922e17a60a217a607517a5ab0179faf417839241783905177c1e61776159171aabb16f92d116f910c16efc6416ef9d2,
  0x1b5db431b5da6f1b563711b4342c1b054061b0527d1b051b11afba5c1ae0ba81ab88b81ab88b01a554321a29abc1a1bbba1a0f2c019ceca119c9afd19bfc1f1962a99196132f18a6a0118964b7188fc9d1877c4c,
  0x1f201b01f0d14d1ecba961ebe1881ebe1691e6cabe1e30c851df514b1df51101ddb8cb1ddb86d1dbe2d51db7c771d9d43f1d988e21d910da1d573de1cf54501c47ac11bf625b1be02e51bc844f1b80ba91b7714a,
  0x21f1ac621d606f21b107321b021221a584d217cc8f211ecbc21103bc2104a5a20e7bef20df1e820d42e320ad289203e966203e932203cbd42029c97201ab8a1ffb0211fe29091fe28d11fe183b1f8c3821f20402,
  0x248a23d2453478243628c24062d923f9c6a23ba21023b9c8a23b903023af33723aa287239148d22e89c122cda5322bf29d22b6b7c22a9b362292b90228ca15227119a227112c224c3e72230af0221d26421ff805,
  0x276b3df2753bd127339df2730468270531326cca0526c8cae26b310d269e3ed269539f268fc6d268c998268388b26058ce25e1a6725934c3258cc80258030e257e300254440e25421a0250626024fe32e24fac45,
  0x2a8abfe2a89af92a81bb82a553982a35c112a35a722a359bb2a1dbaf2a183262a053c32a0429029b726c296b082296b07a295c25f292989e292987628ca2ff28ae3d828331b82821aa827df81427dcb81277da0a,
  0x2cb2c052cb2b4e2cb2a7e2c5d25d2c332942c259f92c053152be8b6a2bc183d2bbe4092bae9d62b9949b2b7e8922b763782b721712b292272b1e37d2b089472b089222aff4692ad6aea2ad58552abca822ab9956,
  0x2f49b532f0cb092ef493a2ef31382ee53b72ed41db2ec1b502ec18fa2eaac7d2e7b2812e6db7f2df33e52da64032da634d2d8aa492d86aa42d738c62d738892d4dadb2d4780e2d2bc432ced4892ccec1e2cbd9dc,
  0x319f162319f0f1317a0c53164202315fba13155c7b31514363146b67312b0f93118a3030fa9fa30d718f30d713730c91e2307b9f8301f3173015c5b300f3662feb1112fe123a2f9e0252f702562f6d28a2f59471,
  0x342b488340326d33f7a4a33ef98033ebc3a33dea88338a80c338a065338744e3331358331a9c3330996333098f032fe12d32f383932cf9f732b7211329bc5e329186b326129f3237031321206031f82aa31a1012,
  0x36459f33606cb43601a2135ee90835c50c0351cc0d351cb3a351ca84351591f35073ab34fc08f34f892634f890334e43f334d522a34890ad34853aa347092a346f181346f116346bc07346b9ae345c123345c101,
  0x38c999638c99023898408389827f38981af385f041385615538560fb382a81a3828995382895c37e3a5937cc3b637b6a42378797837878e5375741a3752129373a8c2373a8a436dc41436ab1cc368895f365b96e,
  0x3abc1da3a96c243a8ac8e3a3d89f3a3d8943a271eb3a200113a200093a17a633a101873a100f43a06cad39efa1c39dfb3b39df9b539d334039c034539be8b939be87139b79a1394aae838eb35c38e69d438d902c,
  0x3d9bca33d7a48b3d761403d4a1683d4a1303cfb2393ce5aec3cde9dd3cdb0d73cd518e3c6abcb3c38c153bf203c3bd4b8f3bc33593bbd36b3b972b63b902343b4bb9e3b441833b1f2ed3af31703adf32c3ac5bb1,
  0x407336940709e44058ca64050b064038808402607f4017bf63fd5c303f203cd3eebc2a3edc8e73edb8a13ed103e3eac19e3ea1c913e8b1343e28c4b3e1fae63e0d1d33df71153dce97f3dc22a23db398b3db38f5,
  0x4258154424e39d421088a420d9e741f733341e931641df9de41d63e141c3bdd41c31fb41b89c441b623e418ebad4162c9c413c9fd40f092e40c6aca40be1f640bd9ea40b29c5409c999409339b40842df4075c47,
  0x4555305452285a44d9bb9449f2a6448032a445182b442e3dc4412be34403aef43e431f43513954342cbb433c361433a10043273c94323bfb42c70c342c70a0429b158429b0fd4284b88427b928425a49e4258173,
  0x485f01648501fc4831322480a9f447fdc5447b61c947a337947188d247004ab46f93bb46f893346d216b4679c2e46740e6466919246599d5464f2664619246460d9f045caa6b45c54604579856457984245701f2,
  0x4b481904b481364b18a1d4af443c4ad72bf4ac00504ac004c4ab79a34a4427c4a3bc7c4a30a3b4a0aa3249f038449db84949d009649a3328495ca284947b1b490782048f3b1948c889d48b483548ae3034881827,
  0x4d821194d820e14d772d44d5e0984d5e05e4d510ea4d4128e4d349d04cce8514cc40034ca5a404c7fae44c333934c2b91b4c07bca4c051cd4be9cc24bc5cb64bbb3214bb01934bb015e4bae4ac4b720b34b7205d,
  0x5064363504d4825044c53503d490501981c4fbf4964fab8bb4fab8914f9c8de4f6ec524f540a34f540954f49a314ef23da4ecebd94eb9c0a4e951204e7e2f14e64a374e62a2b4dec8384de5b1e4da091c4d90aa3,
  0x5294c6c52932f2528eb1a527cb7e527c29a5270a415244941524091a52408dd523a318522d1ed521e47051d481551cbbd251b7cbf51ae866515abc55158c2751360535136047511ec1b50e183250a68d9506f2b3,
  0x54f522d54f1ade54a6bb2547dae0545e0ae5459a4354512ba5443bc4541aae1541735153e037253d8a5553bec2353ba97a53ba91d53a8c6f535c34b53499e1531cc385314b1452f4a9852e210752b4457529ea4c,
  0x57540ee5729ab85728b89571a1ef5713304570923c57009d756ab20f568a4a05646ca955f1a5855d4a4d55aec8355a88ac55a88685596a9b55858bc55858af55850645561979553bac5550fb8d5501ab954f681d,
  0x59931ca598315159800bf5980090597f43d595e3ec5948a04594218c593b3735905bcf58f7bcc58f73d058d04bd587798658778e0586a09b583783457d02d657b735b57b611357b60ec5799036575c1185759bf5,
  0x5c988745c4d9065c3a8405c163295bcdcb05bc5b995bbb1bd5b8a2d05b8143b5afeacb5ae2c125ae2b425ae2a755a9a4005a898045a7da0c5a599ec5a54c765a3f9915a3e94c5a3e91459fcbe859eda4b59dcb0b,
  0x5e720ab5e7206c5e55a2f5e479d15e1b1745e1b0e45e050865e050795db08bd5db08725d8bc955d890ff5d81c5a5d733fc5d7309c5d703e45d5142b5d3bc015d3bb4f5d21be05ce64ba5cde0225ca32575c9c1c8,
  0x60d91d9608584e60858446082ca76075c4d60728b2606aa52605d364602e82f5ff416a5fa79f15fa23305f9f8335f7eb7b5f7da5e5f7193b5f718d05f5e88d5f5e86a5f3f3775f03b8c5eda2335e851605e7e867,
  0x63c5aa0638e150638e0db6380383637d4b3634b9646330b24631ea20631822662efa9762db3ee6287b9c6208459620835d61f9cc161ec00761a235e61608a5615e2616148bdb61433b46115a8d610445f6103a06,
  0x667fa0b661a00f661a00a659fbc6659c858659c84a6584bf46578ad3656e117656097765609536534bf0651ba2564f7a3f64f401864ef2b464e00006456819642f26a641abbf64138a663e6c2963d0b4763d09a9,
  0x69240c769240856912a2468e0bd668c645d68a919f68a3a38688918d687f149680233267f388167e8c0c67e8b3d67e8a8567a6a51677b17c674b0be674814e67414c4672a8236713b70670b1c7669face66843e6,
  0x6b5eb976b501766b5011e6b4944a6b27caa6b21a366b1d8cd6b0f2546aaac196aa8a9e6a6e4af6a36c406a2824e6a1d3e269d5b1269cebf869c6b5569bdc8769bbca4699f320698d9cb697caf8696a2f36931214,
  0x6e1806e6dd2c2d6dbf13f6db990a6d9f19b6d9f12b6d90c656d8c1ce6d564256d390846d2302e6d0f41c6ce33c26cb12226c829316c828f66c57b086c573c06c503a66c409756c370a96be29826be29126b9c2fe,
  0x6fddbc16fbc0b66fba8eb6faf8cc6f913d56f3f2a96f2a2196f1dba26f1c35f6f1a14f6f1a0df6f0301f6ef7c286ef5a6e6ef59bc6ebb21f6e8233f6e7e2936e4b2176e3a4636e3a0996e3a0626e18aeb6e1808c,
  0x7289135728234872821a871f444871d544171c80887196c2171943eb717ecc0715e89a714b9c67126b7a70ddb4a70dbb5670bb2c870aeca8707ab9270649f5704fbfa70370706ffcc166ffc9a66fef07c6fe903a,
  0x742fb85740a16d740a0cf7408b527407c107407b447407a7373f310f73f30ed73e610b73e60d673b7422737a1d87362059731c985731c8dc731c13d731c0d5730583f72bd24f72ac80672994be72963357289c31,
  0x76e40fe76e245676cbbe976b4c9476a08c876861fe76762c2766636d766539a76622d87645bf7761e18476132cf75b1152759fc5c7577ab7753c98a753c9677533475751e42675133ea74b099c748f0b77465455,
  0x797faf578fbb7578ecb1c78cc9e078b6bc778b2c7f78ad85b788e002787849278771e37869ba378532dc77beb3877be9b677abbc877761e97746c0f7733aa5771cbd7770cb6f76fba0976f20a876f208776e4157,
  0x7bbc8637b58a457b14c987af9a0d7ac915d7ac91257abf3237aae0d37a854347a7dac77a781bf7a3912f7a390f87a300247a0fac97a0722379f845879e940479e934c79e928079c804579a3bbd79963a4798ea91,
  0x7e0940b7e0933e7def4b27de82ee7de32da7dac8577dac8467dabb257da18e37da0c207d0f3ae7cc6b117cc18a77cc18837ca4a767c6ea957c5481e7c1ea657c0eb917c093ac7bed8807be24867bc5a1e7bbc87e,
  0x7fcfacc7fceb1d7fa349a7f990b47f990617f8ac7e7f890527f890437f76c8c7f1a3877f19c847ed70777ed33a07eb19be7eac84f7eac8487e7c3467e791617e4a1a27e45bff7e123be
]

private def fiberData50 : List ℕ := [
  0x21686001e4af801e2b6901c04540195346016d1db0144c600139296012fc93010ab8c00fec5500f83b600efa7700bf87e00bf86300a64af00948ea0050c59003f857003f84600320bd003207200250560025042,
  0x40da0a040c3b103fd32d03dd88803bb94f03bb8df03591710339470033716403293cb03211f40318c910314219030d96a0303c5d02bd1a202afa2102aa8bf02aa89002831be0268845024693b02468d0023d2e0,
  0x5d943c05ab49605a80700597390056941605691a6054d4c2054b484053d2cb052d942052d8e9051e9de050996d05098cf04f9b7d04dc4bd04a98b904a9871047b39d0457a2a043b2d4043823b0434a5f0410bf8,
  0x79ea7d079e9b1079e0390767303075cbfb07544c0072698507268dc0716aff070282f07022da070139c06f38b606e49e106bc46b06bb46906b887f06922d70685291067ca33065a26a063a9bf0638add0618abc,
  0xac29530aa945e0a1bb6409e745109df08a09cd0ca09cd0690965acc0946a470934833090493e08f5b0508dd9a308af92408af905089fb6608900ae087ca4a08732f5086847a083c2f407b89b807ad20b079ec06,
  0xeb1a8c0eaa3670e2c3c20e0bb170df44a60da22ed0d6b8a60d1cc610d129eb0cfba2f0cf925b0c7f0640c77aab0c759940c759040c1c02e0bfd1c10bdbb800bcc0de0b7c0730afd99e0af51fd0ad29b30ac2977,
  0x10fc31a10e018110e011610cc90c10bf2a510a1b68108e2321069c4a102f99d0feb89b0fea42e0f941e20f8a1380f853b50f731560f59c430f46a4b0f2ca3f0f1fc9c0f1f1e00f0d88c0f0d86e0f093780eb83a4,
  0x1382a7113829b91379a81136ba50134b1c8132921213191c512f618712f60f412eb2ea12e7a9212d2a8f128d3b71273b861267c621261c4e11f2a6d11bd94511a589911a58621197b2611884a3112aac110ffcb1,
  0x15378ba1514ba015049bd14ed4941462b75144ba63144b3dd144835c14361c3142641414160bb1416091140babf13fd39b13d949713c0a5213b10a313b1095139a21c13959f31392aa3138b0b4138b0611382c13,
  0x18b0a22187207c1835c451818a7b17d0c1d178d11c1737b8e16ed94116eca8e16e2cc116b195a166cc9e164c9c4164bae5164141a1631b0a162bc1b160d10715fc9f215f449515f38f315a1c4d15a0a04153948b,
  0x1ae799c1ae526b1ae02411ab1b8f1aae9651aa6ca71a941d01a7c8d81a729401a3ebef1a2f0361a0bbc419fd28819fb9f119ed31c19e6beb19c4a9c19b1077199017419900e41980b151974235196c8be1953ab3,
  0x1c778fc1c76baa1c30b791c284081c2827f1c281af1c128021c0abf61bf73f51bd28551bb82d11bb793c1babbc61b9d35b1b9437c1b812941b614091b4a0bc1b4a0af1b3529e1b323d11b232981b10a541af7939,
  0x1edbbf41ebdafc1eb92b81e95b2c1e910c41e71b251e673201e3bb7e1e2848d1e03a4f1dc73271dc72a81db22bb1d8c2d01d7d90b1d7d8d61d7abdc1d3b89a1d129511d038231ce240c1ce233d1ce22851cd94b7,
  0x221208f220290922028d1219c9f62197c412121c57211abf2211503720f71ef20f033b20f01b520eea4820dc9ca20be81420bcc982027ab91fa21081f9c21d1f819611f7f3da1f7db941f7018e1f218e71f1b20f,
  0x24b4025248abce247f13f24662fb24621c92446a9a242d32f239a9dc2378a1e2357b7f234dac6232ea142322b6e230c24e230092922f1b6022ca1b722c84aa22c3b8122b515d22b512522b247d228ec3f222fc0e,
  0x2711a872706b2a26a0463267e3b32652282264a821262304e2623044261f963261f8f025e8c2a25e597925d5b0e25cc38725ca8c025aaab2259d3452562401256234f25364192517ad8251336524d183a24bb9ea,
  0x29d51d729bf4b029a0be429973e72972415296eae92911cb928bf39728bd2ad2895c2828890da286fbe32849b5628302c927e637b27e530627ca81627bf160279e47e279304127521a427319332728438271abb9,
  0x2c0814b2c081102be2b8a2bc80e62ba3b4b2b849822b849122b25c6e2b1a2a22ae8adf2ac8b912ac58172ab195b2ab19272a833372a3f9462a3f8e82a23c5f2a239fc2a1c8672a1549a29ea33029de43a29d81d6,
  0x2e39af32df38542df384b2dcb98c2db8ab42d789a12d722f92d562952d3cbe52d38c232d28c1e2d1548c2d028662cdbc992cc921a2cc6c672cad2252c714a82c5da292c3246a2c2cbcc2c2919a2c2912c2c28820,
  0x30dda18308e9c230721d130581663058132304b4863045334301f0fa3001ad52fd69f82fafcbb2f900a82f900872f8092a2f711732f711542f33a102f0d3ab2f0a0c82efa2ec2ef31172e7f2ae2e559582e558fd,
  0x33dd3f733abb22336502632feb5a32fbb3c32fb9b4326402a323216e322998f322993731f209231e8b0d31da94e31c804d318f1cf318015031800db317334731731a9314d82d314348e3121b19311322630f228b,
  0x36b8aeb36891e4365801e3635ca4361032e35c922e3599bae357d458354907b353a3f335282e735108293506c8834f945c34a2432349ca2b348aa1334730c934642e4344411a34440dd340b94a33ed31033e4900,
  0x395245b3946c6839311683931130392203d391636c390c45338e799138db1d338da350389017e3890144388905a387eba93867c8038312f637ca31437b19e83797c50376e8e337403123733a45370911b36c2301,
  0x3ad8a7c3acd1d43a9c1433a9c1213a94a583a6546c3a57cba3a55c393a41bb43a2d8963a1c35d3a094713a06bea39f83c339e5b5539e100539bf40539bf34e39bf27e39b492f39b48f839b11cb39992d939899c7,
  0x3c76a243c652673c4ba013c403a23bf84753bd1bbd3bccc2c3bc81dd3bad8b13b8d9923b7a80f3b7a80a3b6ec0d3b6eb3a3b6ea843b6b4243b3ead63b299863b298e03b2096f3b208d43b13cad3b0c0283aef96c,
  0x3e798f13e6db403e6a4b43e483363e454723e3103e3e2d9783e2d8e53dde2113dde0c63dde0893dd81a03daf3893d9f19b3d9f12b3d648523d648433d3c03f3d2631b3cf9ba63ccec773cbf3bc3cb9b1e3c88bc1,
  0x40b989740b1aac407d437406510d405a215402b99f40241353fcca443fc89593fc4b9a3fa9cb33f9525a3f862d33f663d53f53a403f46b1d3f3f0133ee1b383ee19b63edcc343eba2283e8dacf3e8d12d3e79962,
  0x430497f42f302c42ef8d742ce42242c68ee42c001d42a6b5442400c342400a041ebc0a41d541f41c33c5416dca14169bee41403e2412585c41114104111344411127340f99e540d69c640d400d40d400b40d3952,
  0x46539c0458730b4581ba3454338344ea21744e782744dba3744cc01844c0b3f44bc00e44a42a44492b9344803de44609fe4454a61442ebfa442dc834423c7b442023443e685b43bb23d436e8084362b73434fb6f,
  0x48912f0485d934485c90a485b2e2481ebcd481c2ef480913a47ec47847ea88047e60d947dc3c947aa198479380347342c04731238473089347303bf4727343472726f4722bd3471da2c470f0f946f7b2146f13df,
  0x4b842804b83bf94b40b294b3ea764b2816b4aef8194a834004a178a94a07a5349f00cc49d92f1499393d49938d549919f94963126496310349413a1493239649302aa492d8c2492d8a4492035148cf9f74892bd7,
  0x4e0abed4de4b334ddeaca4dc239f4da08154d830c14d7b4644d674294d63bac4d36c564d360b34d3605d4d2fa8a4d20c204cf0b234c10a034c101574c100fe4befc0f4bef9f04bcb1ad4b889154b844044b8434c,
  0x5082882508287a5068918505083450092fa4fdb4ae4fb24114fb22724fb21bb4fa32a74f9f0304f9744c4f7b01a4f259284f083624f01b584eb3c764eb2b954eaca604e749494e679134e678ec4e48a3e4e1a8d3,
  0x534e86b5314b5e52de88b52c38b852c38b052901f5526ea9f5244b4952449a55211290520cbfc51e18cd51b9a16515bbff514e474514149d5117a3c50df45a50dcadb50d318850d316950c9a2d50b446550a5800,
  0x56e4ca556c0106568bb725624ac85620b31560eb8d55c73b85554230553aa06550d2435505ace54b32ee548d0a7548d0835481b85546136d543c00c542eb7454212a053e82bd53dfa0553cd11153a5022536a262,
  0x5853010585230f584c86f58369ac5830236582a07d582a05f5825b9857f2c8557ed1fb57ce07457b903557a7adc579f9cd578c97c5776ae65769983575cc335759c9b57402495736265572b35f571b2cd56fecc3,
  0x5be83995bd8a515bd03b25bcf3325b823c05b5e3c85b420b55b3525c5b3340b5b3333e5af98e25a654925a649935a6495e5a3ab165a33c025a339b05a2aab658fac3658ec26658dd44758c54b858ba3e958a9a23,
  0x5ecfbd05ecc4895e803395e802835e783b05e75baf5e63cb65e60a5e5e5e0535e5e0475dfc9cc5dda4825dd0ae85dc420d5db694d5d762575d09b7a5cf74a05cf42e15cce20e5c9cc495c751d55c0a03c5bf0031,
  0x612f811612f809612046660f017060ec19560ec15c60dda9360d5b2b60bb38860802c3607834860781a86055bd2604c8a2604c87560451df6020299600b8aa5fccc2d5fc72c45f788405f3a9d25ef6bfe5eed0ef,
  0x63b190e63af4ac63920a1635f02b63441fa6263bd4625f94c625f91462523e1623f43d623ca9b623698a6236967622982462099e96202ac761fc01261ef3ca61cd37161ca48f61bdbad615ead2614f01b6149084,
  0x6612972661037065d948a65d128965cdc0765cd9ae65b38ad654c858654c84a65441906544136652315565230fb64fb3e664c206564ad26964a92af64a439e6486227646e2be646b051645d3f063d6ab563cb421,
  0x68b180768b0be06876b8b687631868579ec681942b67f3a6467c798067c430267b8b1367b3c1c67968b7676fa5d6721cbf670a20867032a166e0b2866dac4b66cb1e766c1997668ab0966691ee6655a56661c184,
  0x6b093426b092756ac6afe6a801d96a6a8a56a600ab6a6006c6a2f1966a2f1026a1e47369fa09c69d729d69bcaa96994c90698d376698a9ed6960c036960b4d693b2f7692a0eb68f23be68e4c5268dfb2468ca8c5,
  0x6d9e8506d9e84c6d53c2f6d373616d30bd86d10ca96ce84876cd383b6cb026e6cb01bc6ca44306c9c0326c3481c6c0da426be0b536b6f1b26b6b0066b66b356b3146f6b2f2076b1c3a56b1c2b76b10ba76b09412,
  0x70a61da7074bc77071ca2702308e700ebba700704f70070486fff1756ffb4356fe31766fe311e6fa22396f883d96f4fb086f4c8786f29cbe6ee80ff6e86a1b6e728cb6e7286d6e410ce6e27c466dd7c276dd1259,
  0x73340f272efb0c72dbc3e72d747c72a8c9f72952b17275ba872508ac725086872378d2721f09d721e48171e822071dd17b71d089e71d087671864bc7173297713793171378f670d138470afc1870afa7970af9aa,
  0x759a4407579a317574aa6756ac317563b527559804753d859753791975378e1752c307750836b74dda0274dc83874ba94774ba92274a0b00746f3bb74664b57447ac5742d359742d30474139e373f73fd733515f,
  0x781921f781126c77fd28d77ee44277d026877b8b4177b8a747758ae37727be8770f417770f27a770f1a776f809f76f809476bb12e769c3f1769318976930f77674c7f766f2c27660cc475f244875b32b0759faf2,
  0x7b118797b092097b008017ada31f7acf44f7a7434a7a6624c7a3524d7a2c2707a2c1ba7994b63797c425792998d790790f79078ed7902b8278ffcab788f881786ea86785db11785501f78403ec783d88d783d86a,
  0x7de991d7db5bcf7da38c77da38857d8ca557d7c2007d6ac267d412fd7d3f17d7d3f1487ce3cb27cd6c6d7ccc1ce7cc1c3b7cb7bdb7cb6b927cb52ba7c9f1e67c68a0c7c5d1d87c4111f7bba0b27b1c4797b11886,
  0x7fb51ff7f8c3577f7a9237f7a9017f14a467f0223a7eca9207eaaade7ea336a7e993777e959997e66c447e648497e5cbd67e2418b7e240f57e040987e0405e7e01a787e019ab7de997a
]

private def fiberData51 : List ℕ := [
  0x289c480210b8f01e73a301e440901a3a1e016ead00158c120158b420158a750149af50121313011090b01108d6010223d00fb35200fa83e00e72c1007d933007b21c0070c410059098005905e005124000371eb,
  0x4ec85a04c832b04c2c7804b89610466929045f8170459abd044f97d044f948042b22803ea87f03d6a5803a789f03a7894039d086039d079038683d038530b032036e031c28902fe43902e818602e80e0028eb7a,
  0x785c170785a7a07859a7077c3b807440d2073984f073984806f4a7706f0c2706e0a5d06ae1180661cbc063517b06342ef06179c405e190c059d25f0574bf7056741505633ae055c9070559bf90540911053fb6c,
  0x9e582109cdc8b09afc5b09a4aaa09902b80965413096527109651b9095cb23095c297092d486091faa10907426090532708df4af08cbb2c08ad2cc088c47108759700848c2f083e9ce08312da080532007ba2e8,
  0xd06b1f0cf2abe0c7940f0c443940c3bae30c3b4440c1b3490c1b1a50bef9000bc64520bb12040b9a2320b87ba50b4430a0b2015f0b07b540add99e0ac92110aa34200a944640a79aa90a69c6109f44bb09ee9ee,
  0x103b0fe0fbeab40f9fc1d0f7e99a0f7e92c0f6c81e0f389ea0e9f30c0e80b9a0e60aa70e4c0400e398450e2fb830e1fb8d0ddf12e0dad9430dad9210da02b70d921bd0d8f3ac0d788b70d303d60d26aae0d22b01,
  0x12ee3d312d636512ba2fe12a5b7d125644b123c0d7122444d12158f211ba88d11ba86a11a9b63116907d116905f1163a31114e2d111468d3112cb181118b9310db00710cd48710b3c9710a70c5104ec9d103b157,
  0x156c07815381c7152cbef150633514f347d14deb7f14cd33614bb17e14bb144149824b1497ac714663e61441bf81426c0714269ae140c22c13d8ba0138b3041377a56136eb5b136c2e5133e853133e8471338022,
  0x17f309217b780317851ca17723681757c82173d42e16d6ace16bf86716bebce16b83e716b32de16ab41816ab27916ab1aa1685aa21653af4163481b1618bf415cd94615cd8e815c9c3b15b314c15b311415904b3,
  0x1a258851a20b6119e122b19dbaed19b3b3719569e61936424193025e1920b46191c09d18fa89618e339118d1a6c18b946f18b09de18af8c0186fc3c186b4aa1867864185c95618464c2183945518130eb180d252,
  0x1c4d2c91c3b3fd1bf24a01be62781be61ab1be58ac1be58681b9bc581b824141b613f61b5418a1b541671b52a811b4c95a1b3f02f1b2c2b01b150de1b050931adda651a9b22e1a3a01f1a38b581a298161a258c7,
  0x1e62a7d1e629b11e602f81e5dc371e4b09e1e4b0761e3f15d1e3f1251e389c11e382fc1e26a471e203061e0e38b1dfaa3b1de447a1d9d2511d964a91d7c2f71d6d2631d52a4f1d3cc721cac26a1c8b2211c7b4a1,
  0x205e384205984e20598442059374200c80c200c1921feec951fd53b91f9ab3b1f9a9b51f8ead71f621841f6135c1f5d3b31f3f9f81ef09801eef8191ee532a1edb08b1ed01d41ec68601ec11981e7b25a1e62c06,
  0x218c915217917421790e4215c2c6215617c213cb17212c029212a942212a8e92124257211fc83210ea0b210e32620fb09720d816e20cc39e20c78b920c787120c49da2097ca6208e15920862012082ad520779ac,
  0x23db94923c89a123b9c7423b941f23b344023aecba23a69d223850bb2385091237748923543ca23312cd231c850231c84c22d940522d934e22d927e22bf93f227baa022753242246991220da9221a510d219b492,
  0x2720baf270329a26b6bc7269e298269083b265bcab2631814262c48025e820325dc0b325dc05d25c816325c80f02558bfa25513fe254e3572541a9f24f51d624afa1024a9c2324809d524462132444a2423dda22,
  0x29de33d29de28529b323029a932d29a636b29752a4295f2cb291e1ff28e821f287c493287ba59286296c281b9e927fe48c27dca9b27d715827d70fd27bd0bf27bd090278f0d827674a72763183275bc2b273384d,
  0x2bfac602bef22d2bb60bc2bb60af2ba21282b70bf22b4db762b09b082b06a7c2b018da2af845d2af30b42af30612aeaab62a944042a9434c2a942802a7fa622a73a442a3dbdd2a210812a1bb562a1ab6d29de40c,
  0x2f2a9852f2a8dc2ef28ea2ee59552ee58fb2edd3fc2ebca0c2e8e3302e7c4c12da0a232d91b872d78c792d31c7b2d1c1bf2cb03472cb01a92ca03792c900bd2c900722c679192c678e12c3cc6b2c218112c21809,
  0x32df1bb32a42e232754c03262c8d325bc1e3214bbe320bbd431c8b9f319ea82310915031090db30be37730bb24330a1242308b802306f3973021c503013be02ffca0a2f7f98d2f5c1082f45a412f3d8a32f3d895,
  0x34e6a8a34ca11b349b2df3499a8634788ab347886c34634b13441c7f343f4a83438303342893b34288d033f3c3d339aad333698e2334f24933439a43340305333e05b3335b3833359b6332eb6a32df41132df272,
  0x377508f3757ca5373b00437183ed370b2d236fd16036e7bc436dab7836d7b9236ccbee36b91f73684bcb35da3c635d28c235d28a435a182b3582195358215c35740d93571af9356b215356a2bb353882434f4b15,
  0x3b60aee3b59b713b57b863b514033b5134d3b351473b351223ab30b63aaeaa33a6a1d93a0daaf39e8be339cec53397f44c391d4b83916a933913c773904bf1390288e38f4a6b38bb92a38b028b387144537d40a9,
  0x3d9d92d3d920663d883ab3d0e34a3d0c31e3d0b80f3d0b80a3cfaaac3cd903a3cc213e3c98bf53c67b393c67a833c6241a3c541c23c41bdc3c314103c313443c312733bd90c43bc0b193b9b4b93b72a543b6629c,
  0x40aea394048494402dc6a4020a12400719c3ff89ed3fa62f13f9f1d33f3f2a63f358ff3f0f2eb3ef69cd3ed74813ead8e33e9b1f03e874b63e7dcb03e77b9c3e4b8f33e489e13e3b8153dc91d73db0a203da39be,
  0x42641964264102425a0ce42233694222c90420c0aa42098cc420246841f7b1141f2ab941b916641b913241b1a3c415e46e413fb5e412d938412bbe9411118c410fa0241060c341060a040dc96a40d940e40d4ba9,
  0x4486a5c447c459446c92f446c8f84454106443f8b8443f8b0440844e43fa21b43d79db43ce4a443c8a1d43b023843753ba435011343500ec430345e42cc4be42c630f42b5a5b42b21724295bc9427ec96427a2f0,
  0x4792177479215347872c5478218747820f44740a66473017a473011d4727276470b2fa46eda4d46c037546bcb9545b8a0645a302545854544567b434567a6f4544c0d4544b3a4544a844515ab544c1396448aae0,
  0x4a484364a3cb884a10cad4a083e24a051b249f793a49dc01249c044a498ea8d4988c6c4983b534944462491da8748ee8324880058488004a48661c848324ac483100147e93da47ab3984799b2e47953724795227,
  0x4c9a90a4c7391c4c5683f4c5014f4c500df4c02c0b4c02b3e4bcb2c24bb38524bb38434bafbb64b998a84b998874b5301c4b4db644b3d9d84acdc424acd2074abd3cf4aaf0ca4aaf0694aa5afb4a5b3d14a5742c,
  0x4e4f2d64e452d44e2cbaa4e001ad4dfbc2d4df819d4dee9dd4dd197f4dc01a34dbab7b4db0bd54d9419b4d9412b4d84b284d729b74d693124d6328e4d632614d3d2644cef2084cd98a14cb49a24ca8bb24ca01f6,
  0x50c315b50c31275098c3f50979f1508fbd9508c9cb5087c655071173507115450710265039837503938150228c94fc582d4fc54674f501904f501364f4a8884f4a2904f1fc844ecba9d4e96c324e863d24e55020,
  0x52f3bb152e9aea52c010f52c00ed52b80fc52b296d52b28cf527e165523213d52320d5521f0c8520726951d1c9951bdc9151833ff51630a251630755123039512182e5112a0d510926750fa96250fa8f150cc89a,
  0x54f82db54f743e54f3c7554cd89b54c53b054bdb8e54bab6054a89f25449a4554281fc5427b855410bbf53ed38253de98153de91653afbe553ab4b4539600e537dc69537dbfb53434215333176533311e5331b33,
  0x58711f45832aa85827b2f5804b1457dd83057b2add577218f57721375738abf570d1c556b01d156a2246569341656931a6567db5f5633433562082355f80fa55c6cb755abb6f5586041556f4c3551d30054fa0ee,
  0x5a2d16f5a2d0d45a113315a060575a060465a02bc1599e038598993c5986884596f41c595ca6e595c9bc595ba25592e49b5926882592687a5914a4a590220e5895073588c45c587b367587801058749885874969,
  0x5cd73895ccf9395cb6a705cb69ba5ca6c495c7e9a05c278005c15a505c023cc5be7b3f5be18e65bb53b45ba581a5b9c3995b6f1ec5b32cb55b11b9d5ac9a005a9cb1a5a773595a612d85a5ec7e5a4c42a5a37bc3,
  0x5f078a55ef21e75eb8be15eb44285eae2335e8fc575e8f3665e8a1fe5e853d85e1fa3a5dee3e85da830d5da714e5da5c305d848ae5d6c3345d6524c5d5db5d5d5aba65d36bad5d1e9265d1e9035cf698b5cf68f5,
  0x606d47c606b0a7606b0836057291604b06b603f14d6022c0a6021a536012473600c9c95ffe8a65fe8b505fcd24e5fb51f55fa84085fa827f5fa81af5f508515f4c8275f2ab255f242b15f22adc5f1d2f35f11917,
  0x62e206d62dd80862db25562bb1f3627c870624010e623e018622522f621d1f962164ae620b45661c98ef61b78b561529ef615239b6151c5f610221761011e560f4c0260f49b060ed82a60cfbc060bc8cd60b1171,
  0x64ed1fa64e798964e78f764c934864c91a8647db7c6464c226454c19644a2ab643021a641298e63f59df63c2a606387a9e637700d637700b636b3b763559dc6341c63632e11a632e0dd630eb706305af262e20cb,
  0x671f3a1671c8496708bbd66e1ba866dc14b66dc11066c9ca26688a8f66754316673401667334f66324386612c9a660c2b265d499465d490465a50366593a05659107c657d03c654189c65332e6650633c65061b4,
  0x69ad47069a00c1698dc256987141697e44769702ba69398ad6930be4692e923692e901692d14a6924ad9691423569113eb68eea3668d59e86895bc86845182684511267f4aff67ef2ec676cbb567600356732248,
  0x6e843bc6e60bde6e130316dc6a0f6da8a686d6eb556d15a7b6cd01b36c970346c88a196c86b216c69a956c4fa3e6bf9b8a6bdb2166bc8bd06b813106b134296af13cd6acc86f6a952296a5c9456a1db5169f4345,
  0x70a18e57088a37708649f70821fb7055ae970559e2703b19970321e070201406fe48be6fe33226fdb3096fd91316fd90f66fa331c6f9fa946f793c56f562c46efeaa56ef90056ed98596ec49356e95a886e85ba7,
  0x735dba2730eb1d72c2b0e72838b272751c0725f2fd7246c46722bac371fb44371db0b171d7bf071c901d71a746d71a1c007191c857191a6d715b054715b04b712ea26712205c70f419770dfb6270aab9070a1978,
  0x76419b8762e0337629b077616cb275e0bdb75b399f758eba47581074755487775330567533042751c9c3750386574c9c9874b99fd743dc3a741812073de97973c62e1737e909737e8d1737d1e3737538c736e9e4,
  0x77a2302776a3ea77652097734924773490576f208a76f1acf76f0c9c76d44c476cac8a76bf44f76bc9d076ae43476ac48876ac16876ac1307691b417691a74768f828767128c7670080766934b76612347652af6,
  0x7a7186e7a5e3bb7a4d9cf7a1931679a5a967981ab379054a378e780678e215178de48f78c795278c423f78bf11f78bc9cc7898a14788b1c67867013785fae7783a099783a0627816c35780f3ec77ef8e777b7aad,
  0x7e02a2a7dfe02c7dec9347db5b5a7d26a997cfb3807c784667c5c07e7c5c0637c39ac87c1a0f97c0cae47bfd3d77bf1c517bef9647beeb1b7b61c767b503407af82bc7ac6b7e7abe3737a9516b7a78bdf7a7188c,
  0x7fedc8e7fc43c27fa649e7f9ecbf7f7c8ba7f532187f4c8c67f4c8897f4b2ca7f24ac07f071937f0715e7ed91757eb4b297eabcbd7ea087b7e79b327e770557e4f45a7e17bf37e0f41b
]

private def fiberData52 : List ℕ := [
  0x3720cc0371c590350ab103168b102843d6027913f0263b4502302bc01e8a2701bec2501b3aee018595801858fd01739e5014981d01412fd00e694e00c908b00bb3c900b316a00aba3d00473a300359d30017984,
  0x6441be0638af9062f8340622cb0061c20305efc8005e1a2905ca2b9057dade057bac0055d2f3055a878053bb6604e728d04d5bef04b42a6049cb9b048c2f704333bd0431ab6042a243041b239040849e03a138a,
  0x9a382b0970ab5096a412096a342096a275094ca5e08e5a3808c0aa5087d3da08574860847cbb0842401084234f07ebba207ba35107ae2ca078c1f4078728b07539a30742888071b80806943c106763fe066e2cb,
  0xb4297a0b4291d0b381bf0b2e1780b2e0e50b1e1070af9afc0af285c0abdc080abda7f0abd9af0aafca80a924150a4d2500a3c3950a100ab0a1006c0a0f1920a0c1fc0a0343609ff9e209e4c9309d247509a81ea,
  0xf21a810ef6b320ebba9b0ea63fc0e7735f0e4b1e70e334180e332790e331aa0de54300d7414a0d6112a0d5a37d0d1e8570d1e8460d06a210d049cb0cad2260c61bd40bec22a0be4b0b0bc60560bc60420b91c37,
  0x110dab210fcca010f948110ec24610bc2a110af47710ab3f3104599b104592b103f44510389331032031102fa0c1023bea101ebfd0f9c3a40f92b770f8dab40f860740f790990f790620f394340f35b9d0f24b3f,
  0x13f326413a335a131e1dc1319aef13163091312c5212ea8d812cb36312c025812b9ae51298386126900c11b683d11b49fa11b1385119c240119231f1184a0a116c9ff115928c11513b81144c7c112904f1129048,
  0x16b60391695991167ec54166db3716424c415ff03c15f535515c9a8a155c976155c91e153f27c152f995152f95c1527aaa14deca514dcb1914c7bcc14b045c14a4033148d38d146798614678e01430c7e1425233,
  0x18c5092189388d189386a1881a0d186aa78186a9ab186799c185f95d185f925182e900180426517fdb2d17dd36717d39f617a298217a291217820591774b7b176bb83171ca341712201170f33517019df16cf42f,
  0x1b1f3021b1acb81a8d2571a77c551a6f8d31a60b681a53b0e1a2e8ad1a2ba201a1425d1a0593e1a03c7619f642419eab0619bd99a19bd92c19b5b5c19af2a31997c67196011719269e9190833618e025318dc064,
  0x1df89751ded8171d6041c1d4249b1d1eb471d1e9a91d1c2321cf59a01c63b261c22b481c229a81c1b2da1c0f2af1c0a2221bc6a911bb71c41bac3521b841f51b841a21b618521b618431b5bbca1b4290d1b2e2a4,
  0x20b03ab208b82c208718920870f72050b8820343241fdd8251f9e3ec1f724431f3a3af1f1917f1f181631f180f01f149261f149031ef2add1ee49151ea98201ea02361e941ec1e7c3a81e63c2d1e4c46b1e40bf1,
  0x233f8d522fac4422d8288229115022910db2269854226984b2212217220c81621e081f21e04ae21dd91a21dd8dd21d6ae821a9389216b2d0216a9db212cc06212ca7d212c9b1211f8e320db48d20ce81c20c592e,
  0x25f632725edb3925eda8325cf0c125c7a3f259697425968e4258fa472534be5252710b25270d6251d36924a13562498c57247d31d243824d23e398123e391623e12cf23d72fa23d427723bb824235aad1233f93d,
  0x283915528390fb2829a5927f8a3727bf91f27a897e27a8944279b270279b1ba2795147279512227808ce27681982747c722726a5b270ebaa26dd48426cc1e326b59b8267391b2664bd326632c126562422655447,
  0x2a0bc9f29fc85029fc84c29e342229b7c1329b7a7129b79b9299b0c7299b085296085a294bb16293f9e8292d9fd292b86729141c1290a3a529082db28de24128c3b31288cbe3288c297286e21f283e98b283e8f5,
  0x2befa1e2be49b72bc82c62baca922b8a2ab2b0637c2b01bee2ad49852ad48dc2ac2a062ab1a442a958022a8d8e62a888c62a888892a7e2e02a59b1c2a5489c2a520a92a468532a468472a440b22a3826e2a381bc,
  0x2f744112f742722f741bb2f5eb1b2f358012efcbf72eec48f2ec797d2ec79482e8b2f62e3b3e12e2a91c2e1ab7a2ddd3e62dbe1792d852902d74b132d351352d0a3b32cbc4be2c9bbd22c860d22c2b40f2c08a1c,
  0x318d06f31772623165378315a87031344693122b5d30e799e309b95230880bc30880af30823f8306ac83301b40a2ffead42ff43fa2fe98982fe985e2fd1c102fd1b442fd1a732fcbcac2fc409b2fb6bac2fb0c4c,
  0x341698e33e9a2833c00d733a73b53345996334590233412fe32f80d932e349c32e032f32ce2e432c818c32ad38732a19bd329e40d329e33a329e2843259329324c80d324c80b3215c50320428731a780e319a207,
  0x362816735d639935b92bf35b130835b129f35a3c4a359f4c33594803356436b355dba73559ab7354f8b7350cb0534e2b8134e21d634d3c2e34c983e34a591834a00c234a00a43489bb2346cb0434399d1341cbd0,
  0x394ccaa3923cb3391e32838a62a8389bb00387f403387f34d384d966384d932384a25437c99f937ad93137ad8f6379e439379b1c237641d7374fae9372a3973721949370f2f436f52f836ab2d936553fb362818a,
  0x3bed3ad3bbbc903b8e1d53b850e23b6e4463b6810f3b680ed3b5fadf3ac79ce3abd24c3ab50003ab29de3aa50a13a963d13a73bc23a511c839fe16139e8aa939ac85139ab0ac39ab06839a782139a51e039563f9,
  0x3e8f9b23e7532a3e568813e55caf3e06a153de729e3dc83753dbf9343da01ca3d689e43d6396b3d5c9113d50c2c3d3f9eb3d29ad53d294993d18aeb3cf19f23cf12e63cc93e23ca32663c519383c1fa243c03295,
  0x42291f141efc334187b2b414b96f414b8d4412e07e412e063411936141114c0410636240ba13c4083c414081c3d405c26b3ff90073fe54203fe51b33fdf0843fdea9a3f4324f3ee92123ede02a3e96b433e96a6f,
  0x43f70b943f707143ef0f343c78fc43c29c743af3c3437b453436b173436b154435d322433cb33432c8a3432c89543262bb431b2ce430a88e42ee39842d4a6842b809e42b80764295b7f42408c94236c384235471,
  0x45c221b45bea9845ab29645a08b345a085d459694245968e9458345e4574c23456f4b2455d2dc4533a55451c98d450507744d6ba644d60ee44c699944b603744a1c4244860ba446633044574ab44528c0443abd9,
  0x48af2e34874ac54872828485d26a4823b6a48163eb480496e4774c8b475024a46be806469bc894698c0246989b0466bb0d4654c174654a7a46549a74644a484637c0e4628c58460928e45f20aa45d821d45d545a,
  0x4bc0c6e4ba6c9d4b7c2ae4b59b074b0ec984b042ac4ada3404acf26c4ab31fe4a77b644a72aff4a6435349f8c1949c843a496347049532b84940ba1493e1ad492a03a490244d48ed21648d194f48d18df48cbc1f,
  0x4dd7c644dc348c4dc13594daf3dd4dabbb04d7a30f4d6fc944d458384d3f9434d3f9214d3c3f64cee8044cc5a0f4cbb2d74caf9454c92a194c77b6e4c5fbf24c5383b4c4a3144c4247d4c32bd54bf8ac34bc9c3b,
  0x501181150118094ff59654fc413a4fadc4b4faa4634f7a2a24f79cb94f76a604f6b3ed4f608cd4f52ac24f0487c4ef81a44edf9934edf95e4edb05b4ea0a994e96cbd4e824bc4e53b344e484614e2e28f4df6a2f,
  0x52d70f852c68a652719685271930525d16d525d0cf524109f5241094523c160522044e520e81251c5a3c51a6928515195151490ff512cb2e511fa095111cb4510ca3e50eda2c50b930a50b138c5067971503fc96,
  0x553dc6f553b3f0552d39e54a32f25499849548801e547e17b547d4c2547382653a917753a915353900a753900835359c66534e1cc532eb71532512353251015319bce52fcbf452f2c0752f29ae52de29452d712f,
  0x57d34bf57ca1e657bf3e057b390c57a8382577aa005779a9d5744b9f573299d5730b0356b748556b5bde56b446056a310956a30d15697093569237e568112d56658055608b4b55f583055a09c955853e4556f813,
  0x59b622559aec1a59912c959853f559792d359711ac594f096594e2fb591d3c858e83ff58e18be58c00bf58c0090584301a583515758350fe582b338582b1b6581a4265810060580fca3580a46d580821457ee82e,
  0x5c8d1405c8a3cf5c742ba5c49aec5c489065bda3465bd2a695b9bc7b5b7e4095b6d8405b520c55b369a15b1acb15ad94a25ac71d05aa6c785a6e9e15a64ba05a5c89d5a5a2055a4bbdf5a4720b5a3e38f5a32b65,
  0x5f2587b5f0f36f5f031205ee98665ee61d95ee00a85ee00875edbbc75e5225a5e1fcc15e1f3d85da64295d9847f5d801245d801055d57b205d103845d0d8cb5d0d86d5ced8975ce8b3c5ce89b45ce73735cb8b50,
  0x61308866130879610726160fc0a260fc07560a325f60991f06091a67608915f6060b1e6048a51602d2186021ac760200f95fff0b65fee84e5fee8445fdda7b5fc714b5fc71105fc023b5fb34145f7b48a5f5ac68,
  0x631741e630e46563072f162fe8da62fe01462f4b0c62f005862f004a62efb8062ddb7062b32d8629147a627a3b7625cbbf624a187624a0f462474216240a02620c89a61f63e961e4a1161c2b2561b5bbe6144019,
  0x660cc16660c9a665fe0bb65fe09165f6bdb65a9a4e6581a6d653142764fe41b64f21c5645f3966424845640f43e640d49563f9cba63f118f63f113763ec3c063e32cc63ca1d863aa357633d9ed6319a2e6318be7,
  0x68d039068b1a4968af3cb68ae25c6886c0c6886b3d6886a856871ab3686637968473186840ae2682a027675d01867559cd674c20467383ba670e43c66ea83566d694166c587d66c585f6669c87662f04d661d301,
  0x6b8cc0b6b8cb3e6b4ea526b48a9c6b20af06b1b42b6b0bc516afc88f6ad099f6a9a3766a5582269fa01069f635869f4bae69d68eb69d581569c6129698fae7698ab156986ad66934354692746c68f6af568d6b12,
  0x6e084a46e001da6df02896de7bdc6dd9aad6d510a56d4b8b46d4b8616d280ea6d002b06cf782d6cecb8e6cc2bc66c9e4356c969dd6c6d1886c6d1696c433216c3f4a16bd41906bd41366bcd4796bb1aa06ba14b7,
  0x706aa31706510e70574487033065700297c6fe01626fe00f16fce4566f5b9f36f511726f31a456f1d43f6f193b96f151196f150e16ef22e16eefc6a6ece2236ec4b916e6c9f76e54bcd6e52a866e51c5d6e3eb9c,
  0x72a69c072a0a4b72711cf72448e772384a7720142a71fc9f871ee15b71ee12771eaacd71e799771b9bc471b1bbb71a396c71869d4717026371560f2714100f714100a712034a710a85571068de70d39d27089a10,
  0x75080b074d907f74c78c874b90c474ae23a7493c9274908c374908a07469c4f743698073fac4973e3873738ec8273890ca738906973843c5737e832737a4b6736c082736c07a7355b8b73378ef730935e72bf428,
  0x7720a137714b94771094c771091476fa31776ee20876df03676c320e76a4c5f76889ef767d994767d904767bcad7619282760d1c3760c497760001b75ea86b75e608a75b694d75a1372754db41754da7475080b8,
  0x78a4b2c78a2b4978a29a5789949a78901c67886159787b8bd787b872785308c785306e7835b93782e3b4782b35b77f82a777f4a3077e716477e690a779e146779e0e8778c0237778a76776d0fa77474a9772a431,
  0x7c0a9837c0515a7bea2937bba36d7b5bc737b26a567b16c007b0e36c7aff4407a7e82f7a00c6279aec91799f22b798d3d7797f21a797539a79532c879500417938cb578f343278f031178d123578b7b7478b3156,
  0x7e12c747df4ba97dcf1707dcc4a67dc403f7dafaed7d9713b7d970d07d753607d6cc887d46b1a7d36ad27d33b237d200b57cfa3927ce83b67cc2aea7cad9397c868297c6aac47c5bbbc7c50bb17c2045b7c109ee,
  0x7ff2be87fe4c8e7f8b0ae7f6fb3b7f6f9b57f5ec1d7f4ec047f4eb4c7f4ea807f4022d7f26abd7f051087f024057f0234e7f0227e7ecf9fb7ec1abe7eba8807ea2b107e191137e190ec
]

private def fiberData53 : List ℕ := [
  0x25c052025c04302313e902231fe021d36401f206001f13de01d69b301b69cb016b4390143307013da110134313012fcb40122a220118b5b00998b90099871006acb90059a67005120e0044aad0043a0c002fad0,
  0x4da97e04da94404cc2a7048937b046206f043aaa80432c2c043146f041ba7704120c4040e1f603e79e703d2a2c03d189e03d187603c99df038db63037d3fa0345384033d9e00322409030aa1602b2878026c450,
  0x7301be0725a4006ff19006ff13606bac8e06a63790698bfb064c3e1063b232061e896060a04905fa91105f6c7305edc1e059f4a4057088d057086a054ec66054a909054a8d10520028050b23b04fb30f04f32ef,
  0x953209093a0b5092eb56091cc27091a10008d2aac08c48d808c202f083a4ad07e997707e995307b812f07b80f807aa2d2079bb530787ac407731c2076600f076600a07588180750ba3074aab807350ca0735069,
  0xba71a90b712900b588240b4e3400b3a90f0b3a8ed0b2b2550adec170adea7a0ade9a70aceb180acbbed0ac381a0ab510c0a994c10a981280a5b13e0a3108e099c24e09849c10961005095cb24095a2980957a19,
  0xe048ba0dfb2d30dd71f90dd51420dd50e90dc3c4b0da42bd0d92a150d77abf0d5ba4f0d4f4370d4447b0d409830d0f2e30d0a4a30cd5c640cc98810cb23d00c79c8c0c65cba0c54a7c0bf60580bf604a0ba7347,
  0xffd8640fe989d0fc03ce0fbd2870fb9a960fb440f0fada9d0fa10e30f9292a0f888f90f813930f6bbc90f50b360f4e1dd0f390980f3905e0f1e9060ecfaf20eb8cb30e6f45d0e5c89c0e43af50e38a5e0e29b61,
  0x1347bd9134128d133a98a133a967131a8a8131a88712d233212cdc1112cda7212cd9bb12bf42f1253a5d120c43611c300e11b894511b7afa113a41a112fa1e1118b3f110cbb7110633310631fb101b8b4101b861,
  0x157840a155acb61559a81153d302153380214f2acc14d602e14bac1514b718e147bac71470bf2145c44a140e0bf140e09014041e213de98113de91613bfbfe139548913944a21390b921374497135aa0a13483c4,
  0x180543117a924517a03e61784964177c194177c1041762ca1171027017101ba170514a16f710716e8b7a16d48fa16c2c5516c0b2316b831d16990cd1680b6616649f3164524c162847616259d415ac38a159dcaf,
  0x1a9f2081a833511a7c3c31a5f0161a3991b1a2e8291a299e91a294c41a062ff1a041d519dd88819c349a19bbb091991c701989a23194b2561942ae21926b97191dc8a18cb28218adafd187918618790e01858bcc,
  0x1dee2d61debc981d048921cec94d1ccf3591ccc0b11c9c9911c939341c4994e1c45c491bcb9c61bc88661bc18101ba7b491ba79a51b9e0801b9cb051b4c19f1b3e9491b0f1d01b07c461ad99291abc3c71aaf2c1,
  0x1fbe2021f92be81f8229e1f7a8ab1f7a86c1f473e41f453eb1f234a71f219851f218dc1edb8eb1ec741f1ec62d71ec12891eacc591ea996c1e9f9ee1e69b701e614961e460e21e35c331e32bd21df2c841df0a6d,
  0x22192992218467220021b21f8c4f21cd1e821be3a72171cbe216d4b021474ab213a334213926a2127a302114c522111c47210881b20b3a5c20ab41220ab34220ab275205697820568e5202c4711feda051fd9abe,
  0x242c90d2417b0123ff00423e7b9a23d523123bcaf12388b4523849232384901235b3b9233ba33233a2ae2331bef23241cc231d976231d91e231798d22b123d229139c22724a6226f0da2260a5422521c322381cd,
  0x26928fe267fb1b2647b81263bc5425eb2c225e842e25d22bb25a60a1259b2aa2590bfc258787b25791f225683c5254716f25470d4254619d252b322250b3d824cf8c724cf88524cab8624c312e24b29a024a80de,
  0x293a919293a8e128fd1d128d3c0d28d3b3a28d3a8428ba2d928aa248289b490286326b2856b412856a74284642a27f484127eb3bb27ce1fa27be40227be1b0279fb9f2776b282772377276332026c730b2692957,
  0x2bc71102b8fb872b802592b462b22b16b5f2af0c682ae78262ab1c0e2a9ba5b2a903d52a889d92a6b1432a6b1212a534622a510bc2a510af2a44ca52a2a8732a0945129ea3c829d889a29adade29a8c742972444,
  0x2dedbd32d921c52d81bb32d6a4212d31bfd2d282392d132ed2cfcc612cf93c22cbdbb02cb816e2cafa692ca214f2ca20df2c939bf2c621ce2c5db8d2bfe94c2bfe9142be7aec2be78572be78462bd22062bc714b,
  0x31b70a231b7075316b3123149a4230f7c6330b387430a42003096971307f8363031b30300ba472fed16b2fc99202fbca9c2f949da2f8f4482f3213f2f2b3742ef0a532e9f3b62e9683c2e7b1662e7b1322e6b213,
  0x34ab0c5345808a344a28f34243d633ca30c3390165338d3503385aba335dcc333542253348477333b2fc3329aa6331ec7532e83f732e228a3298aa1322287c321a40c321a33d321a28531ecb7d31c317a31c311d,
  0x3770317376fc7937380d237380b2370e87737063a136f618036f3a2d36d342436d1bb83697b1e368c2523675a6c3666c853655a493655023364937635d3a3f3524bb4351922b35164aa34fb38334c705034c704c,
  0x396fb0d396b3ac394e2bc391249138fb99b38fb99938fb92b38fb80638cf42538c5b1038692f338673723828399381e13b381e0d0381a1e43803c8337f687e37f686337eeac537d13ee37b5c5b37a5bdf3790b68,
  0x3b4cc0b3b4cb3e3b3c2293b250ad3b162d13b019bd3afeae13af32353aeda043ad52783ad51ab3ab54433a8a9563a80adf3a7b21c3a5cae83a53ab039ca4b839c733c39c71b439c5ae539bf29539bd31439899fd,
  0x3dbfa513d9b8d33d8db313d8a9703d821ef3d4a1a33d383b53d184a83d158973cf0c4c3cd0bf43cb23ea3ca732b3c88bdd3c8893a3c7c9753c6988b3c5443c3c491083c4643f3c23bf63beeb373bda43a3ba1ab4,
  0x4139996413998b413990241398f54139859411da2640a503a40408c9400ac2d3fe7c783fe204e3fe20443fd5a3a3fc127b3fc036e3fbab6a3faf88f3f734723f631843f54b5a3f2b3a53e93b5c3e51ae43e0e0b7,
  0x4413cc043fca2e43e52ca43c517343c515443941b8438d38c436eb38436e9b6435badd43472a2433c9f0431403142de35742da2fb428eb65428b82d4261039424eada42451974233403423334d41cb97c415aa2a,
  0x46e4aa346bfab946bc03b469a959468941c46608c6466088945f92db45cb025458eb7c456eb2d455daf04527995452795c450823644dfc9344d50aa44b4a0344b20174486b9b444b1c4444532f441697d4416948,
  0x49dc1e149db16249db0f149c7a5f49b605649b604249b330649b138f496fbc149533ff495235849348344932c8648f78be48eb400487acbd47fda7647f7b5d47efac847ca0a6475dc42474718947470f7472e13c,
  0x4bc42684ba196d4ba18cf4ba185c4b722a54b663da4b3f9c74b3d3884b324164b321a64b1f4994b11cb14b0f3e34b0ea664affb694afac874ae49e54ac50e74ab12fe4a9d8f24a6ebf34a5ab524a2645a4a1c3db,
  0x503dc5e50348c250348a45000ac94feab904fde1ea4fcdae04fc71d24fc3a384fa33854f7acb24f548454e612a94e4acb54d803c64d48a1a4d3b30e4d3292d4d2facf4d199394ce6bba4cd10274ccec224bd78ff,
  0x5290228526fcae526d992525838e5245b6c5235917523517452350e45233833522c488522c25751f841851f827951f81aa51db3f051af0d7519b9605188b955177af75156a6550f4c9b50bfc7a507dc4d503eba9,
  0x546809f5468094545c26e545c1bc545b30854594955429329541401554112075403b2753f823c53c0a0153ac4b753a722153a3224539c41953841db53800ac5380068536e39d536121252ea89352c445752afbbc,
  0x56cc81f5698ba656903aa568cc6b566d9e656264bc5600a0b55f140855f127f55f11af55abbe255a6b7855a4c4e555219e554d179552924454ef42654eeaf854de01254db21d54a2837549cc5354908bd5490872,
  0x59c910a5972a975929be7590cbc0590828858fda4b58f448d58dc80758aa14658aa0e8586e316585d3a458449a1576731957653f1575911a57590dd574ac07574a9ae572295b5722927570726256ee37156df34b,
  0x5cca3485cca1a85c9049f5c8a3d75c78a8c5c6336d5c4689b5c0a3dc5bf1c305bc4c3b5b8d1d65b8c4345b7881d5b5b4585b4ba925b0a20f5af90545af904b5acfc455ab4bae5a862eb5a81b045a71c925a411c9,
  0x5ea09ec5e92c1d5e72a145e6916a5e668b85e668b05e4fa4a5e139415defc3d5dc699a5dc692c5dc429b5da60655da232a5d823675d7b02a5d678195d609185d4d2415d47bcd5d341ff5d331ad5cf1bd15ccbad5,
  0x603505d6034b8b600f4825ff30c15fdb24d5fc90145fb99825fb99125fa73755f7811c5f5d45c5f532465f1a0355f0c0c85efd1a25ed29505ed28db5ec908c5ec906e5ec687d5ec685f5ec21265ec21035eacad4,
  0x61b4bf961b39fc61ad1c0619a30a6198855618f456616903260e308460c58cb60c586d60b701c60b63ad60aebf560981ac6074ab66063be560618fc605285360528476045406604527d60451b1603aa2f60350b3,
  0x6402aaf63f6c9463c21f163a8acd639daf4633a325633813163380f6630f187630f0f4630e31a62db0b662c142062c129462723b2626ac40625c17f625118862511696251124625110562510cc62230ae6204218,
  0x66352ea65ecba265e308665e307965c516165ac291659cab76577b6b6574ab5655f11f6544c7c64c626164b4b3b64b49b564ac46c64a6198649d113649d0ec64931d7648320d648185a646b070641734a6408a8b,
  0x67c6c8f676233967622a06762283675c00867428996742862670b3e066e435566e128e66c2c0566c2b4e66c2a7e66b03cf66a146d669039166864696680840667b9de666fb2c66550ce665115566510fb6636220,
  0x6ac983f6aabc356aa63a86a919f56a4f0a36a4f0956a3b0c06a2b0e66a1b46a6a0c2ce69c715a69bc0c369bc0a069baab169a2210698f3896964a43694d0386921460686b84f686b8486865947686592268400a5,
  0x6d780006d321686d321306d2ec286d1c3bf6d129356cfdb436cfda6f6ccbb9e6ca72636c9d1ca6c5f1406c593266c562ab6c4941b6bf48216bdc01e6bbe1f46bb021f6b6e2646b6e1936b6e15e6ad8c5f6ad7380,
  0x70eb12570d7a9a70caaf67092373708230370773cb7035c387004882700487a70023be6ff03ab6f922b36f8003d6f65b1f6f659726efb1f86ef105b6ec61a46ec31516e75c656e17b826df62606dc59b76dbdb62,
  0x7305c7d72dd47e72cb3ec7277adc725100d725100b72404c2723d1f7723d13d723d0d5723925a7228c80721aaf971dbb7f71d21e371bc1eb719e958719e8fd71950ea7177c3e715fb60711db4670ef3ca70eb15d,
  0x7561a7375178a974f48ee74f481174f480974f3cac74b71dc74a2c9e74341d3740785173e487f7395c137395a7173959b973884327377acb7375ae77354c017354b4f734b0d97344b35733110b73310d67325300,
  0x77eab7e77c4b1577b9b2e77afc9d77ae952778d1cf778b46e776abf87766b98772302b771da86770701376cf3af76acc2976420227633a1776293b175fbaee75e8b1c75b13bd758db5475741337561c107561b44,
  0x7b839377b784bf7b720f37b58b967b3e0677b3bb6f7b04c047b04b4c7b04a807a6e10e7a4bae97a3a8bb7a3a8917a1c06b79ea830794617b79192c678fb82078f3ba078dc23778699b27860c1478049ed77fb9d8,
  0x7d9a2277d882d87d7d2507d73c8b7d7147f7d5a18c7d5923e7d53a347cde4bb7cd63d47ccb9157c75ae67c6f9387c68b217c5904d7c39b117c0b0a77c0b0837c06ca07c012c37bf4ca97bf24417bbb49c7b8398f,
  0x7ffd35e7fc71637fc70f07fc70ef7fc70017fa402c7f9d1c87f8c42b7f8283e7f47aa47f1fb947f1c95f7f0ba587ec72c07eb12937e7d29f7e4bc817e390037e1519c7df1c237dd980c
]

private def fiberData54 : List ℕ := [
  0x330b59031009c02b3c480295898029585e02911770291153028bb32027c85b0258ad802000d801a7bca014b292012f065012e93a011b1ea010acbd00e73a60057af5003cbdb001f005000d2aa000591300058ec,
  0x5150a8051508704fa4be04f643004f535c04de93304dc21404be03b046f47f045a8f9042b8bc042b8af0426afa041f1bd0414c7503feb5703fe2a6039795f038ecbc038c466037c1fb036f3d803551d0033a8d3,
  0x97615509760fb096b999089b941086e3d008349c907b3bcf07a9907079bae6075ea36074f2eb07191eb070531f068c830065dc4e0638b8a06313f806068c306068a005cd2fb05a719b05a712b058487c0548b7f,
  0xc4ebb10c2bc650bf64760be596f0be58d40bd690a0bc54270b7abe00b4d9d90b36bd30afbaf90acc1ef0aae0960a6abdf0a67a6d0a678290a4d44f0a3e8450a2608a0a1bac709d68c909d30e309d20ee098b1d4,
  0xe6c0340e6a4c00e4cb9f0e1f3070de30810db58cc0d714b30d672e40d668c70d668850d609710d5a34b0d5a1b80d5a19e0cec3c20cc63d70cba3dd0cb5bbe0cb13fe0ca82980ca40b50c732f60c612250c60ae9,
  0x102d423101ac0b101ab3e0ffe9570ffe8fe0ff62cd0fe83530fe283c0fb53300fa74530fa1c950f989dc0f5d10d0f5bb0c0f4e3520f434ba0f2e9c70f162450f08b550ee8a490edea9e0eab0ad0ea7b940e9bc3f,
  0x11f0c2111f088c11f086e11d5a8e119d970118b42911632901138c171138a7a11389a711143c9110d20d10db2f810cb24e109ec41107cb9010759cc106022c10601f110601231060101105796210578f1103922d,
  0x148399114680c814642571452be7144f0f3140685513f44a113de47213ceb0a13a6a1313948ac13948681381b6b135881e13389381330ab013299a312fa2dc12f32881296481121a89b1207c1612079a611f19f2,
  0x16cdcae16bec4416851ad163647a16271a1161435d15ff20615f019a15f012c15ea9a015d19dd15cf97415cf8e415bdac015bbbc615a8b8e15a636515a23bc159432014f9ba014d8ca214d3a00149fc93149e480,
  0x19803b518f6b6118ee997187c929185ca94184dc6d181702a17fa40417fa34c17fa28017d4b8017a920b17851f4176ea02176b0bb176b091175991917598e117422ee172e867172a151170186016edc7c16db2bc,
  0x1cab96b1c4aaa41c4791a1c478dd1c463e21c2fc361c26c071c269ae1bc435a1bc1a611bc09561b8ba861b8748f1b700de1b40b601b3cbb61aeb3cb1adf8e71a970c61a970891a0546919df9fd19de37719c5819,
  0x20a4460206813120680f6201ea29201396420038c220038a41ffca821ff3bd41fc54b21f2ec3b1ef50bd1ef50721ec004e1ec00441eb5b9b1e933741e774971e3bc641e0ca541da4afc1d2620a1ceb3ea1cc9b27,
  0x2382b92237dc68237d25c2357af0233a8d7232c01722f5c9f22f59ca22b714d229392422939052278bcc226acac2238b2e21f5bec21c8437219a054219a04b2185b08212b3352117aa82116c8520b6b0320ae120,
  0x24e93c324e2b3624e1c1224e1b4224e1a7524aba1e24a035424959da24684a72464b9d245ba03241dafe241bc5123e790823e446223e0a9323bd02823b925a23b307e23b306323a3c1a23a3c0f23a383f238e02c,
  0x277a398275708827549472754922271315827130fd26e225e26b098826b09692695bfc269584926834912671a4a2646040259e1f6257a8ae256880c25484702543ab525401e12527a1a25043bf24fbc7824eb443,
  0x2a9bad32a8b3242a5498e2a3c93f2a08a3529c1211299e36f297227829721ab29693822967c7429422f3290d9ff29010c428eda0e289b33f2878302286d44c286ac88285f3e3281305c28128a7281288327e7b13,
  0x2dada8c2d642e72d4eb1e2d43b292cfd4562cee9cd2ce90142cd4be92cab22b2c9f4522c76ad52c1f1842c18a6c2c188512c149f82c0613e2bd10b62ba4a662b6f82f2b242b32b1e11c2af31932af315e2aa8b6e,
  0x2f8ea462f8e43a2f7eb482f7e9a82f274ad2f10aec2f109e72f092622eef2d92ee80642ee10262ed5c492ecc1632ecc0f02e782b12e5310f2e530ed2e3927c2e0e2b22de28102dd81812dd81162dcfbc12dca827,
  0x31dba7631b2b6a319f1e5319b49b3184ab931633693155bac314ead6313a050313a04c311c00730f835030d89c330c034330c026f30bd14230bd0e930831c230442a53022852302284330124aa300383e2fa0cc2,
  0x340919f33dc4b633a6a9c334785a3346bde3318bbd331500f331500a33050cb330506d32a983332a907b3290c873269c4732638b2322680e321e03d32130b7320a37c31ffb9331ff8cd31f534531f51be31f5000,
  0x37171ec3712bef3702b7d36fc31d367928d3653add36474553635b413635a74360b97535f4a1635e7ca035d0b0f359e037353937e34f72a934ed02434ea32c34e5b86344fa0f34399173437486342314e3412281,
  0x38f190c38ea18638ea0e038c722e387ba12387ab9a385645e385613c38443953808a5f37f32a237f304f37f304837d489e37d487637c301f37bdc0537bdb4e37bda7e37b52e037a0439378a3ff3788a33376db84,
  0x3afd8be3ad53093ad32de3aa1b2a3a7dba13a70a013a5eaab3a4f2b83a222f139df20c39bcc9e39aa2e2399f4a6399b12a39680163965ca33960bae395ebba3943973394395439212e5391343338f805638f8042,
  0x3e2f0eb3e2bcc33e0498d3daec313da18203d0123e3cffc733cc238b3cb7c8b3c9dc2c3c89c543c7faba3c339f33c331003c2a4713bfe3d23bdf3153bc30b83bc30b03bb90d93b8cc403b754573b3a4283b34383,
  0x40070b3400705d3ffbc013ffbb4f3fd3aea3fc9bf53fc62073fafa273fac0a13f97b2d3f5c9df3f504023f501b03f3c1c03f0d8583f0d84a3ee7c0d3ee7b3a3ee7a843ee58743e8f02b3e538133e3f3ed3e3b9e4,
  0x426c3d942431f7423bcab422d2ce41f7b7241ac27041ac1ba419ba87417d95d417d9254179b97416d44a416cbf4416846a412f3254127057412704640d74a440b33f740a5461408121c406a17e406a144404f219,
  0x457d3b84558893454f2ac451cb9944d52da44bf96d44bf8cf44aa3aa449535e440e25b44021e943ff35843c723043a4ac34344acf434286643291e84319c0042bda9b42a9b63428d29d427b17b427549a426ebbb,
  0x475c4b947541d14731c7946b296c46a8c2e468743e46831fe468029646771a24661bfd464e4c1464e224464b04d464581b4642884463a234462625145ea07845e2b3345cfb2f45bf99045bf93645b590645a51f5,
  0x498595a4913c154913c144913812491183848ff11148fb08d48fb06a48f20ff48cba3b48b6b1a486502d4832b964817c82481401d47d941c47c7c5047c29fa478fa1d478d368478c832477d300475e994475e904,
  0x4ba12724ba11bb4b8408f4b7fc1f4b732594b673d64b3e89a4af11834af03404abb2af4aaea414aa9bc54a9b2c94a864b84a52c774a4da894a2130d4a04c9d49dc94649dc8e849be2be49bc0b449bc06149a8b1c,
  0x4e030774df8b8f4da18224da143c4d7994c4d799144d11bb34cdb0b94cdb0714cb99c14c9f18b4c9f0f54c311d64c2696e4c10acb4c0f90b4c0f8d64bec42a4bd98024bd4a5d4bce17a4bce11d4bbb2534ba1411,
  0x503890350384925029a3c4fc637b4fba4204f6bb064f60bc74f3c87d4f3c85f4f1e8ce4f18b184ef0a394ed502e4ecca644ebe2974eaec1d4e9da424e8d8d24e839924e69ac14e411184e363b04e3298a4e32967,
  0x5272c585230a77521ac6e520b899520b862520aaa351e4a3751cf90e51c98bf51c989051b01d5513bb2b50e8c0c50e8b3d50e8a8550d8b7850cca6b50b517c509ebb250949fc5085494506237550528975038926,
  0x565698c564c0e6562a2995626008560d3f255ce07f55c63735591bf3558f9e654e246c54dc2ca547bb89544030e5427b395427a8353d02c5537d185537d0dc536e408536e27f536e1af534c2f253122df52a5250,
  0x58752155863a2a586299d583ec5957e5a1857ceba457cc39c57a2ae357982c8578ba9f57829cb575138857439405738c3d56d116556c42d456b3835569701156970095684a05566f40e5660006565b8ab565b86c,
  0x5b412d75b404245b2aacc5adc1095adc0d15ab60015aa1a635a9ab475a9a9a95a7ebda5a602685a12b875a01c9659c79ac59c622859ad4b7599e0805979839593d187593d0f45921a9159210aa591592d5894b56,
  0x5df1a1b5dc545d5d8b3175d6c3e65d551965d551025d503045cf044b5ce842d5c9f3d15c8fc1e5c6e9d25c27cb45c1fb195c172a15c0ea4f5bb53e85bb0ac25bacb015b7a9685b7a9305b61c675b618315b59bdc,
  0x60640c060448c16043135602d4a96025aae601ebce5feaa565fd9a085fca0a95fb1b515f9694f5f968df5f6e2d05f4cbf05f3fbd55f398415f1cc7d5ecb1c45eb424b5eb39785eb38e55e854095e73c195e3f269,
  0x62f13a262d79c56284c0a623f25562342c46230b3b62309b561eccc4619b38c6159c136159a7161599b9613ea216130ba36130b7a6130979611805361180476109445610236660de97f60b422360a01b2606fb14,
  0x653a07065128e264fa2ad64e1b3864e19b664e12d264bdb3164b0bc064b0a6a649703a64473b9642d44d63c2adb63bc40663bc27d63bc1b163a9afd63a5134638d33c638d1b4637f92e63401d7630c09f630c094,
  0x67e219c67bab7167ad2bd67a624d678529567362a0671926766fbb9166c948c669eae166864b0665a821665692f66568f86654c7b661c312660f38165e09b765caaef65a645f657f243655d32265534af654591b,
  0x6a43c5a6a35c186a35a796a359aa6a2f2106a23b9e69d0aed69c7b5b69a49cf698da58694b11f6946425693e9156911b7068fd02568dc4a568c49c668b4c8e6860c5b683f36c6825c5c680e8ca680e86967f0018,
  0x6c1ecbb6c1988b6bf8bcd6bf094b6bf09106bd4a2f6b9abf16b74c2f6ae70ba6acf23a6ab2ab66ab23ab6aa6a476aa498f6aa49376aa44226aa08fc6a952326a902206a8a1896a8a0f76a533676a4b9e26a4b4b5,
  0x6edfa446ed08366eb30fa6e1f48a6e16af76dfebc46dfea096dfb4986d951d36d9181a6d8c8ea6d751766d7511e6d63b0b6d612e86d55b8d6d49b116d3b9ee6d3b1396cb28a56c471826c471126c298a36c29895,
  0x71053a770dc86f70c694a70bd32670a142b706ec6b705e9f0705629a703ec6f700917d70091486fea2a76fd80a66fbe9ed6fbd3216f993a86f831986f3e1c86f3693d6f368d56f14baf6f093c86efa3646ee19a4,
  0x7394082739407a739215b7392127738d3107352a1f733889d7317ca873120ef72d395972c5a8b72beba572b73eb7282a52727c01c7266c7e72628047209c8371a20927165bb771513fa712f9d871291bf7120145,
  0x752588675258797506a7b74dc1617492949748602374762c67475abf745c3e17446438743cc32743a2387425b1b741e490741db4a740d1db73fba6e73fb9bc73ea0c573e78da73cd3fb73b91e373af334739a442,
  0x77e82b477aec9c77969de772543577190037717c107717b447717a737707a6076d221776bb24876852227615cb175a21ce7598b46757e0a2757e0757553bb47542a8f75381287536c8d7533aff752e9807525be4,
  0x7a3f3ad7a2941b7a0b8b17a034037a0334d79e448979de0f279d4b7979cfa40799ca04798bb3779549437954921795336d7945463793d43479283f678af99578af95c78a4815789496a788f13b788f0d07860cbf,
  0x7d3fba97d1db767cd5a3f7cbebee7cbc2f47ca61b37c911607c8980d7c8980b7c70be57c33b167c2b9727c03b5f7bfa1667bfa1327bf63057bdb2267b53c997b47c467b1cabb7aafb287a8c3857a551e07a489f9,
  0x7ff63497ff61a57fc34267fb89507fb88db7fada8a7fa8a657f3ead17f3a23d7f3388e7f0e3237f050597eb8c847eaf1527e8a2317e5c8737e4786b7e0d3627df6a4c7de73f97d482b7
]

private def fiberData55 : List ℕ := [
  0x2520d9024bcae022ba1002293c701ee23101d00f90191c0e018d807017a385015f9dd0133008011697a011691d00d813c00d183d00c6a8200a222200913c800743b50049b60003838600159c90010a9e00061a1,
  0x44c0a004259ee03fe9a303f726503f3b0c03dc2c303981dc0382a2a031b957031b8fe0315acd030f17b02dd33802dd1b602d7b0202c23aa02a534802a51a80295bd6026b46202669910262372026116302610f0,
  0x6a90da0687cbd067984f06798480664bdb06360e6060b24b05f895005f88db05c4c2e05b582505b4cc005a24230595252058134b0570b550561b77052a18d04e71fc04e406004db9f2046ab0b0451442044c0c3,
  0x9213540904b1a08fdac008de08c08de06e08db30f08d7a8908b8b5d08af19d08942120893adf089110e0888c310884be80872bec086ba8f0861aef085421907bbab807ab1a007a820a07840cc070949b06f52f6,
  0xc01aa40bec1e90bcc3b90bc41470bc41220bb412d0b893340b6a3990b363490b361a50ad28180aa5c2a0a730290a681410a5739c0a4e03a0a464370a368b30a3685d09f09ca09d149809ca36b098912e094fbb1,
  0xd549310d548f60d514800d250670d0aa6d0d064050d0634e0d0627e0cfd21a0cf814e0ce9c010ce9b4f0ce50810ce12000c9c0050c9531d0c8e08d0c8e06a0c7a3620c778300c628b90c628710c2f3510c1131b,
  0xf6dc2f0eec32c0ec4bf50e9fb8c0e82a630e7d0140e6dba90e552030e394be0e374210e0a3740df043c0dd83a10dc9af00db603b0dac0640dabb430daba6f0d892fb0d88bdf0d62acc0d55c130d55a710d559b9,
  0x1153388113b81e1136c19112b0c110e82e610ce41a1091b8f1091b1810843ea106c48e106b4821062a32104b193104b15e102b3a2102898810289691009098100905e100317f0fc93310f8ab2a0f75a980f6dc4e,
  0x134d00613443051340ca6132fbe0132028a12ff4ad12f4ca212e8c79126214c1262114123d8b4123d86111f209f11f209411df44311bbb9511b691711b397611b391e11783211171450116923a115a0a11156034,
  0x15dccc315d0b8315c2c14158a0a3158a095152194215218e914f9a4214b0bd0146a2c114650d214501281437c9f141b9f1140cab413e997013e316b13cc21613c50f313c338a13b9ca5139ac81137eaff1372aa5,
  0x18ee06218c229a189c0b21887a3b185610918560d1184bc6e184840c184833d1848285180d1c017f426817c09f817b233517a13f1174f88a16c917716c9153169d1c71699aa216333e5160d08b15e6ad315dd43b,
  0x1be11eb1b9e30e1b9d1f51b8b28e1b7c9e41b77a5d1b380111b380091b073411b072741af2bbd1ac00fa1a88c971a87abb1a5bca71a5248b19f131019ef81719c225b197c91b193d036192e36c1922b2b18ee099,
  0x1e1b46b1e078351ddd1f71d9f8eb1d923ad1d6bba41d602391d571731d571541d024041d0234c1d022801cf80561cf80421cc53d31ca02901c881ef1c4e44d1c433641c391cd1c2e09d1c233b21c089561bef269,
  0x202e3ff202a907202246620143f32013238200682d1fe2a131fdaa971fcb9811fcb9161fac3671f893a61f59a1b1f5698e1f3916f1f390d41f243711f1405c1f012c21eaca3e1ea5b681e7a2fc1e480971e42be4,
  0x234cbfe22fe30022f82eb22da9f622d195922a6a4c2275aa9225b33c225b1b42256394223b854223b84b22391a422011cb21f81f9219e2f2214b9bf213b859213431320bb0c720bb08520b429d206718f2067137,
  0x260c1f025f813925bdaf42594c772540a6a253da5c24ee43524ac9d224260c4241f985241f8dc240d32f23f644623f53c923f519b23f512b23f031923e2c75237e812237997e23799442372b1e236b0ff2351aec,
  0x298a8032966be928f50b128f4bfa28dcc2428d34c228c601c28b62c628a5ade286ecbb283248627de22627d03b82798afd2754af927309d92723813271505526c817226b3303267d0b7263c94b263c910262903f,
  0x2cb4a582ca63292c76b6f2c393bf2c383c22be89552be88fb2bc1c7f2b6d1df2b6a39d2b5328c2b2b8782b234492b224af2b021c62ae3a7c2ac2c642a9c0392a722be2a360282a309452a2846c29f9c7a29b02b3,
  0x2f970522f970432f82c8f2f5a10d2f370772f212ae2ef34652ec5af32ebc41e2e9745d2e692292e5ea432e390c02e353f62e029d72df521c2defcb72dcc4512d7e00d2d7e00b2d6837b2d61a012cf94152cba2e9,
  0x33bfae233aab17339a984333347e32ed80132ddb1432d2ae432cabca329badd326e47b3264a2c3245c303111aac3109315310302730b435f3097288306291a30628dd3056aa33020ba5300e3fd30093bc2fdacab,
  0x369312f36930f8367b16c3675935362190a3616bb035cfbbb35c181535ba25635b29de3571489351922d350424534dc2c734cfb7034b722134a13c13463c4834229b833f628d33f626e33f61bc33f608f33ec929,
  0x38a4ad7389040a388d208387b9603872002382c34a37e419f37e1c3337d3abf37d212437d210537c3a5a37a5c9a37941833780b253774caa3769bf9375bb33372bb6537291fb372894a36f140f36dec1d36943d5,
  0x3cfc3013cddba33cdba673c5516a3c2c2493bdbb963bc1aa73b682173b540c83b14a993b0f2d93a0e20239f524139efbac39eb41139eb27239eb1bb39d706639842183966c6f396649c392c8ce3925b89390ec27,
  0x3ef906c3ef091f3ed829b3ebd0a73ebd0833ea5c2c3e9cc5c3e933783e7d12a3e7b9583e7b8fd3e53b463dfbb8b3df50323de238d3dbc80e3db0b823d963f03d91c843d5a4923d4fb8e3d4a1d63d3fb9e3d04a15,
  0x4119460410bb40410800440ee14f40ee0df40a3ad5408c01d407400c406fa8b406695f405d982405d9124047b754034209403109e403107640154b93fe239f3fcfbe33fc813f3f5b2a13f5813b3f580d03ef90ab,
  0x42f083142cdc7342af82b4292276428822f42872e3425c966425c932423580f423580a42348d74233b5e4233206422fab7422917c4211438420ec8341f2a8141e93c441d1849418d01a412f264412caba41268a9,
  0x44d50a244d507544c908244c907a4491425448c926448c903447b961446714044511c244140ca4414069440391944038e143ea40b43ea33e43e9b7c43e818b43e80f543e549e438637643730f24353403435334d,
  0x48059fd47ee15a47d324847944c1477b2d847208a8472088746ef08046ee08e46edb204693a11467d9da465f1f3464c3814627bd245c291345c28ec45b71e8458b2924559ad6453c194453c104450f35844dc44f,
  0x4a5e4bc4a5607e4a560634a5041c4a2c1ea4a260194a1d9bd49f785b49eec0949d3a5149b41e649b39be49972c849844b2497f01f496fa96496b033495b39249499fa492f8b648d7c3648be43f4881b26483cb84,
  0x4c691004c462204c21b7d4c1e2af4c0f0864c0f0794bef4024bef1b04be916d4be90cf4bc2a054bac0b84bac0b04b5dc934b1f2ed4adc9d34acfc204ac79d54abe9064ab7b734aaa33b4aaa1b54a852e14a68c2b,
  0x4eeeace4ed72b54e70c1f4e5c4164e5c1a64e41c404dfa3c34df3acb4dd9b804dd99494db8c884d8b4634d5c45b4d252914d1e3b74cf02f74cef4a04ced0734ce5b614cd8a0c4ccb3ae4cc13084ca4ba04c91a47,
  0x5128c705122c00511f14d50ec82650c7b6e50c525450b327050b31ba50b007f50a1ab95096a0e5068b4750689a9505eb9750358384ffe17d4ffe1484fe63064facc684fa71e24f941ff4f812464f39c284f09b23,
  0x53af27553adcb0537d1b253509ad534b3d453231ed52e12d052cd44752a324a5277bc05275bbe526cca352503ba5223896521027852101ab520599251cca5751c6287517f2db517c19e5168884514882f513c1c1,
  0x563ecba561cc34561903e55dbc7855c093a55a993855a88375598168559813055750c65575089556cc765569a93556421e54f03d754ec37a54ce134546a8e7542dbe6541db2753f219753ef22453af41253af342,
  0x57860455785b30576202157460ae573c0bc573c0af5728a285721aa65719074570f29456edaad56c4c5756c40cb56c406d56c333956c328356c1a3f56afab1567c10b567c0d656674b15646c99564415d5644125,
  0x5a9f3f75a98a235a4287c5a0bcb55a0839a59b605a59b093359adb9859aca305996bef592349d58fa02258efbf258ebac458e331658dab3f58d5b9358c5b3258a227b58840c9586e888583fa55581186557cb980,
  0x5e369275e31b695e028c25e028a45da3c415d2c31c5d1cca15d1b3f45ceb4a85cd82145cb54615c768de5c754ac5c5406b5c21b535c1f2535be71985bdfbf85bc7ac55ba61865ba60e05b521d45b054535ac6a1d,
  0x5fd904d5fd62d45fc91435fc91215faf04e5faf0445fa68d35f8ec4a5f81a375f653125f580b55f3a1e35f369e75f1c9965f1c9025f18a955f0b9995ef80ea5ee02775ec3bfb5ebdbed5eb2cb45e6924f5e3695b,
  0x6289b1f626f8ee624289262261db61ec17561e8bd961ca1e0619c1716173c3a616d07b613f1a2613bc5a611785160fb15160da42d608c3ee605826b602040760201ae601c3e2601246a5ff93b45ff51465ff50e8,
  0x64172dc63f526c63d6b0963c1c0663c1a7d63c19b163b241863b227963b21aa637631163692bc634398a634396763342e5631d3ce62f0bde62db0bf62db09062b044462ac05762ac04662a007d62a005f628e491,
  0x66ad89b6694c95668bb28668612066852bd666b1d06666ab2664d2cf663c22e66393cd6620a3665dacb665c2c3965b78ef659d90c65801ce655e432650e262650c4a964d3b5664a5108645f3cc641e0ba6418810,
  0x68644c46831ca4682abcf6827454680b410680b344680b27367e440d67e433a67e428467e2c0867e2a7f67e29af67ae92367ae901678c1fe67384b867352a0671bc8d670c987670c8f466f6a2766eead266ae352,
  0x6b3ec8a6b25baf6b1f35a6aecc8c6ae23046ae21c56abe1896abe0f76abb1d86aa62e06a852446a773636a6ec176a6ea7a6a6e9a76a4ab576a2e9c869dac5669c795269a5a3d68f310f68f30ed68b70aa6882c96,
  0x6e34c716e240d86db22046d9aa3c6d7b2b66d559186d510006d3c0506d3c04c6d278706d190246d16bb36d048416cf63506c993906c85afe6c3d13e6c03b916bef2ea6bb38e36b8a29c6b77a336b482866b4543d,
  0x70d7bc570c2b0a709b0bb709b0917083093705ac90702e41b70214856ff59ac6f89b376f59c696f54c296f374586f0d3dc6f02b796ef2c3e6ec8b366ebfb7f6eb3a0d6e9c9c36e963246e8230d6e441ec6e3635c,
  0x73de9cc73d8a0f73bd02e73b98cd738211c734eb9b7345bd8731737e72c52a8728a02a7284c67726cafa725436d7224b0772244bf720b8c57206ba871efba771e599c71a2020719782c718caf1711116570f736a,
  0x767a8ac767a86876411d175ddc5975cd3da75c9c9475bb81675ba47d75a6c22759b2e8756d06f7526240751fb66751aae774de44c74ca46d749222b745ca347444c87743999a743992c741f0be7414322740daf5,
  0x788a9b77880911785baab7851bb678409c47832261781aad17804aee77f83cb77cf9e177bcc7c77af23577aea4d77a320b779e0a5777d25e77713e1775281b76fe97476fe8e476f783c76cabdd76b9be77685040,
  0x7ba59367b9d8fc7aed3457ad69787ad68e57ad4b877a5fc5f7a5ca1f7a441e57a2f8537a2f8477a2cbc67a1da077a12ada79f59cf79e716279e70f179b0474797d445794bb597912cb378ada9f789725f788fc55,
  0x7e7a2507e4d9957e4d95c7df2bd17de22c97de08ad7d9f2257d88aca7d519f47d2532e7d0998c7d032667d01bab7ca0c5e7c9e32d7c7d2607c19af87be1c727bcf0237bb7b5b7bb69647bb4bfc7bb22aa7ba5990,
  0x80014527fea89a7fdb1157fc39b37faba597fa78e27f770bd7f770727f742b07f7244b7f3d96e7ed6beb7ec98587ec984a7ec613d7ec60d57ebe8a67e9e1797e8f24e7e8d89c7e81426
]

private def fiberData56 : List ℕ := [
  0x2a1005028d35c02831d402458a202458750205b8401faa5201e2c1a01b2c5301af8b50195c330194ca50149401014934f00edabb00d796300d78f000cf8e2008690b00868d60077854007784b0071be30011409,
  0x514b6d04fec8e04ed1a104ec1e704d53e104ceba104b547604a833804a81b6047307b045e39504430fc040c25e03dcabd03b4b6c03adc1603ad9a6036b01b03562dd0350b63032d28702f2a2402d34ae02a9bf1,
  0x791a4d074cb8706dcb2306b683f06b547306819ea067d93b067d8d0066387806531f2063f2aa060f0ce05f22bc05b5c5a05b58cc05a1295059220a0590bf9057b0d2056bc1d056719f0561164055031905302ac,
  0x9fb0b209e1235099bc87097f01a096412009608c70960885092f893092a21b09262d70924098092405e0921a2008f60b408f606108ae82d08a486b088a3da08889ac0861bbc084d2b807fcbac07a83e5079a08a,
  0xc589a40c359490c1d3010c15a670bff4410bff2530bdb8ae0b8a2460b7dca90b58bb20b2407e0b240630b223180b142890af9ae70ad50bd0ad50720ad2b8e0aba8040ab03ec0a7393c0a604bc0a3ab790a2f448,
  0xeaa10a0e724ba0e71c220e421770e421530dbb16c0d9caed0d943260d91c290d790e60d7337b0d703700d560ad0d3a04f0d3a0480cdc1d20cdbaaf0cd03b30cbc1970cb9bd80cb380c0ca8a930c8fb3b0c8f9b5,
  0x10dd07f10cccc110bf3c210a016210a00f11075cbd10532961039bfd103998710398f410068cd0fb6aa20fb3c3e0f7da330f700280f3d3cb0f33c1b0f2020f0effc8b0eea2470ee43bb0ed28c20ed28a40eaec63,
  0x138184a137bad3137b39b136c950136c8db136883313551411333911130b33012b812612b810312b03e612abb4712ab9a9123d9c8120c18d11cd26c11c195611b1179119b8b3119b85d116590d1154355111b43c,
  0x15b283615519701549c931527bc814d13cc14ce2f114bbb0f1462be414473ad143d023143993e14251ec13feb1413f529f13e92ad13d7b7a13d721d13ca0c413c9b8013abc6513a29fb139545113933de1381858,
  0x17ba8a01752af317389e1172db0c170c2f216a338516a188f166ec151625a51162091316208ec161ec0d161eb3a161ea8416139811613916161119915f14b515dc94d15dc15815dc0fd15d540615d527d15d51b1,
  0x18debb518da9c018da08b18d908218d907a18d187318cd85118b728d18b3a6518a1a1f189b42f186f0a5185fbf018530da1838afe181f909181f8d1181b9f7180ec1917f822817f241e17f1a1117cf45217ba8c3,
  0x1b8eb531b5f9521b532041b1f2f01b058191ae7c591ab94701a770ab1a7706c1a6a0c61a6a0891a1e18f1a1e1371a1332019b9b1c197281d1958bab19549a31950304192916f19290d4191d9d718e8c2118e7a49,
  0x1d4a1061d498971d0c3a21d0c1cf1d0b9b81d0a2f61d09ada1ce94441cab20b1c94c131c94a711c949b91c630ac1c630681c5db2b1c3e97c1c393a31c203581c0108d1c0106a1be92cc1be22541bc88591ba1303,
  0x1f6acb11f57c5f1f56a9c1f4b9661f4b9321ef9a301eeb25f1edb9721ec04921eacb8f1e753a41e72bd91e5389e1e538761e3789b1e2f9e91e2e8aa1de0b611dab0841d919511d74aab1d5cb6b1d4a8561d4a842,
  0x228431e226cc00226a07c224c3f222260ff21e7ca421d931321b685a21a596d21a58cf218223c20ee00320b22d620982e52096209202bc4e20103d31fe28291fe046b1fd40241fd2c8d1fca1291fac9f91f713ea,
  0x2566a6424f020524ee3a624d7c3624b6bc924b2cac24a7305249f157249f0fe24913d624661c32456c6724109c223cbaa423bfb4a23898532389847235ca5b23253be22e311522de03122c7c3722ba80722a392d,
  0x27c68b827c68b02787c78277f14f277f0df274a976274a91e27458fa2745299272ca152726a4027153b6270a06026fdaa726ecb3c26ec9b426ac200266b218262746025d0c0a25d0b7f25c1a9a257cc75256b9e3,
  0x2abb2b22aada562a8b2ca2a63bed2a554182a552792a551aa2a3f2382a343aa2a0c82b2a0447929a7a02292a1da292891f28fb36e28da81728d03db28b6c3128962f5288431d28602db284282728131d827d0442,
  0x2cdcb392cdca832cd332d2cd2ac82cc20202c4a24a2c3796a2c378012c362232c0f8ca2c0f8692c0ec402bd74612bcc3992bcb87d2bcb85f2ba498b2ba48f52b808c82b399f42b2bb342aed97e2aed9442abeb97,
  0x2fb0c122fb0b422fb0a752f9e4712f5c35b2f1c2882f05bef2ef9a212e923162e4e3622e4b49c2e3d4ad2e34bfa2e16bca2e0c3ce2dfea3d2d8a4af2d7da662d5e1592d418be2d3d3062d34c5e2d0c4b32cfd381,
  0x31d722c31b18b731aa48a3185403318534d3161cb23110482310b0de310584e310584430f2a1330e59bf309ab1530992b53046a7030469ba302d90f302d8ed3025446301ab60300c24f2ff80552fceaa12fce430,
  0x33aa19a33aa12c33659cb3330c343327c5832fea3132e818432e4a0132d92a932b73c032a693d32a68d5329cb93329397432938e43287c45328641c326a85c3260874324b037324747b31fe4bb31f39b731e3c6e,
  0x362387035ffa5935cb40e35b19c535aac4a35a1b3335a1933356e8cb356e86d353e09a353512e350e123350e10134c830034b8c5c34a7b1734a0c3934533c53439aeb342f0a9342b3ee341c099341c06233fdc84,
  0x38b0038385697d3856948384b8d9381dade37f905737f904637f4a1637df48637b30d737ad3af37a4a5a379722b375dbae374f38237471f036d3b9036ca4263692c6c368c9df36719003667c43363695a362eb5d,
  0x3b45a6f3b3c3ba3b09c383adec503aa33c63a7da063a52c6a3a321d93a298a83a298873a203dc3a17b6a3a1239139fe0a739fe08339e9b2e39948a63945b25391125d390632738f080038ec2c238d1c2738c3c9b,
  0x3d90b983d08bdd3d054543ce72cb3ce28c03cd8a583cb41be3cb39853cb38dc3c670d83c63ca63c5697b3c333923c31ad23c1aa253c143313c1227c3c0fb3f3ba99ff3b7b8c93b6639a3b509e53b493a53b45b43,
  0x40c316e40aec57409e1cd406146d405e42e401da2a3fc7a1e3f951d63f9229e3f540b93f540713f3e3743ed6c803e96c813e850223e789933e7895e3e773733e3f4493e150d33de19ef3de0cc03dcabb73daabfb,
  0x4411c2043cd43543bbae943ac08043a503b432eb7e432dc744316b9d431588843102ee42f182c42ea4a842e29c642e0bc742b3096422126a422101e41e9b4841e99a8419eab04188917418643a410d44c40de3d4,
  0x47be16847be130465138b463aa17462302545b615545b60fb45b342c45a8b83457e10c4570acd456f292455a990455a936455204545474bf44d833544c81d344bd44744b7b5044992dc446d9e044592d04437a36,
  0x4a7d1c44a5f1964a5f1024a3032449fa18849fa16949dc94349dc92149daa6949d708149ca99c49ab49f496f40f48a94be48a4c7c488503c486b9e648623b4483e2224834be248233654813bd247e347747dd14e,
  0x4cbb8104ca1bbd4c87ca24c5614a4c1e14b4c1e1104bf2b454bdb2074bb747d4b9e3414b9e2744b8fc724b85be84b79a0e4b093c44aec86f4adbbf34ad4b5a4ad019b4ad012b4abb08c4abb06e4aba2484ab52d8,
  0x4fecb8a4fe80124fcbb674f9f1fe4f8ea614f7dc7e4f7b2a84f3f23e4f2aac04ef18504ef184c4eddbbf4ea7bf84e8437d4dc4a0d4db28394d9e9a04d9e98c4d9e2194d90c994d2d0214d1ec684d05cb74cc1a0c,
  0x52068a15203b4051f826851d925c51b5ab451b29a251619dd512f8e35129b105116065510c24c5106a42510636650fda3a50fb1d150f9a3950f32a550a72ea5033b225020c4f5020b2f500fbe7500f351500d359,
  0x5434b125431a4e542c9c7542026b541612f54160f8540a0ba53df00d53df00b539080e53881bd538288e5381ae8536939e535e9e45351a6e53519bc533d13953393b052eb2a35265afb5216c32520e42a520c03a,
  0x56b52ae569cc8f569b161568a28a563d4c25602995560295c55e59ca55c129755aa2e455940bf5594090558d2b65589834553ec2854fb38954e1b9454d838d54cbb72548ea34548d1c95486b36544918954490f7,
  0x59451fd5941ba958e68a358e689558dd89c58b442358af99258a404958953d75891a4b5845489580946f580845d57d820357a817357a815457642c7575030d574dc69573ead4572e9405721b4b570201f56c1c3d,
  0x5b731475b731225b65c3f5b5a1355b550355b431425b430e95b3fb7c5b370eb5af04955ab08325a7c11b5a7bb785a708165a572ef5a31b215a309455a01a8659fbafc59b79f559b60ea59a6826597e931597e8f6,
  0x5dc42a05d6eb965d36afa5d354245d322105d24b025d2348c5cd91f15cb29b35cb20bc5cb20af5c86a605c8349a5c7e4025c7e1b05c63b565c543285c121195c120e15bf29465bf28e85bc82505bba2a65b78309,
  0x60a602f60921fa607813a606da3260498c56044c116044a7260449bb60273d15ff30645ff22985fb02c15fad3525f7face5f213645ec500f5ec500a5ebc09d5eb64c45e7844b5e2e4105e2e3445e2e2735dcaa2d,
  0x634cc97633428c62ec02a62df4a762c29f8629842d62382ba6235277622a43b61bdca161a7483618d1ad6187357617c8bb617c89161791cc613eb9c611ec25611c3fc6112b32610a30e60db1e860b682e60b4815,
  0x66c280866a6bf76687c556681965663f3d06627ab1662537765e13a865cca37656b99865629ce652217165002ff643d90e643a42b64260186416c90640728e63e4c0b63e4b3e63b64ab63ada266394244634db1f,
  0x68ffb0b68c60c168a2b716871cb86856bfe683c814680b38867fa1d567e9b6867e5a6367c9cb467891386778bdf67758116775809676acb067598406721c96670f45b66e92c966dd48566d0bc366cb22966c5a43,
  0x6b33ae66b119186ac7b466abe0b66aae8b16a988f26a61ba06a5c92a6a26b8c6a261606a20a826a1d8666a1c46669f0bb969d6ab96974a6d695e30869509916944bf56942806691d0f36910183690baf9690b013,
  0x6e36ac36e2a3e06e173866dec3cf6dde2916daa91a6daa8dd6d943766d5d85b6d5ac9e6d56b546d389f36d02ab36ced2df6cd9ab76cb395d6cb39256c47bf66c0fad16bdcbd56bc32fd6ba5af86b9a2c46b76877,
  0x712c0e0711892870ae8e770a799470a790470699c17058a9d704c18070403b1700e8417005c916fe8c986f8bb076f5dbff6eea4a36ed84886e9b39f6e91c946e8999d6e8628f6e6c15f6e51c626e5003e6e3b030,
  0x739622f738c408738c27f738c1af73862e1738621a738211c7380a1473769b2732c01c727989f7279894727898272789127276886727687972142907203cb971fca8171cd2bf715416b71338527133843712c186,
  0x753f31b7522bf4752022774c7ca074c792474c790574bf35f74942c5747717874770e57457c1474211ed742021c740c257740590873f9acf73f5c0473f5b4c73f5a8073f500273cf33773c1ad973aa1d0739a41f,
  0x77eb3cd77e9a6277e61eb77dc45677ca10777c61ee77ba04d77b32e377aa867775130a771617f76f719e76f70f976e927b76e80ef76c3b5e76ab2127673cc3761d17575f43eb75bfa4575afae07591a2e757cb2a,
  0x7b1f9347afe23b7af54177af527a7af51a77acb2557aa72f77a71a8b7a6523f7a533497a531a57a4fc057a4fb4e7a4fa7e7a3d4b67a1d47f79dd4aa796531a795244d78acaec7877375783c15b783c1277822ad5,
  0x7e261ae7e19c0c7e19b3d7e19a857dd798a7dd79677d6fba77d11c9d7cf629b7ccfb117cb6af47c8cb2c7c7b98e7c343e97c2117a7c2111d7c043b87bee03d7bb81f67ba936f7ba2a947b870ee7b7c2087b332c6,
  0x7fed13f7fdc9dc7fc4b297fbac7a7fabc647f85ae27f7994c7f799147f6da787f6d9ab7f47a417f45b697f36a767f309db7f289fc7f258927ec91e27eb11de7eaaabe7e45bc17e26407
]

private def fiberData57 : List ℕ := [
  0x32e16102cc36f02bcb98027a99f02622fd02463620230330020907401fdafa01f6a6c01d899101bf09b01b2bf201a3a3901692b8013da070109336010187700ef47000c32bb00bf1fc005f9f80035b0000274b6,
  0x55a03a05593e7055734a055688b054aa23051f15b051f12704a32fb045217504299260429903042533804251b603d806b03bea6903b83c703ac30f038f323038a2cc038848d037f814036d8b603420530342047,
  0x8e409a08bb1f4088d3b9088d2680879b4008469c3082188f07ff42507d52b607c99ac0749b54072441b06ec9cf06c41a006a437806a18b906a1871067fc970643c7a0623b4b060b10a05d42eb05d2bb6055f2e6,
  0xc5935a0c1fa0a0bfe12d0bf53730b9eb130b9ba8c0b6b18d0b5ab940b16b7c0b143a30ad91a10ad82540abfb890aba2360ab581d0aa136c0aa02660a953c00a86aea0a1caa609c521209b39790912b6e08f59a3,
  0xe73a860e6647e0e4a2620e4115d0e411250debbc90dcb0930dc7b8c0dab0d90d76be40d6997c0d51bec0d238e70cf93370ced3020cc43a50cb7c6f0c9bc740c992770c978210c8611b0c860e30c8600e0c6da58,
  0x10649f61061c80106008d106006a10489ee10401fd0fe5cac0fc63c80f9dbc10f85a4e0f6e3b40f6c3960f61b340f53c2e0f479dc0f430f20f3b0c70f3b0850f0daf30f02c600efbbfa0efaa3a0ef888a0eae252,
  0x12e09fa12c9bbf1297a1f12713591255406125527d12551b111e3ac211d9cb3118340e1167a5a116425b113f800111dcc111139c010f9c4410f538110f383010ee10810ec38d10bc2ee10b602210aaa411081b0e,
  0x15eb3a915ba4b8158d32b14bdaa514a51d614a4945147ab3f1442170144005b1438a22141abaa14062a213facab13e605a13dca0d13c628913a0c83139cb5613838a6133691113263611319994131990413058f9,
  0x18db30a18cb93d18cb8d518c043818b29e81896b65185ea2c1848c4b18071ea17efbff17e529417e284117a3bd21716886171687916f6b2716e248f16b5c9016aab1b169a4a9169a339169a283162bc07162b9ae,
  0x1a92a0e1a891461a890e81a7ca0c1a64aaf1a4d0341a3a2d41a37a591a373061a242b11a0ab6819fab7e19baa4f19b5304199819c198c3c21972c821949ad7194636d1936c0919280d3191cae518e893118e88f6,
  0x1d26cbf1cfe9991ce044f1ccf1d51c9e2191c539491c0f4611bf92ca1bc90601bab36a1baa1411ba39181b441391b3d3eb1b382bd1af62cf1aed30c1ae030d1ad91891ad90f71ad29811ad29161abd8a81abd887,
  0x202d34c202d2801ff4a321fa90311f7c1b71f6cac81f5aa4b1f28ab31eea9b31edfb501ecea481ec8c3f1eb89fb1eb7a061e2915f1e16acd1e0a8991e0a8621de49ad1dc53e21dc0c2f1da5b461d502f91d48cc0,
  0x229f295226545e225997f2244c7c22221df221f287220b008220738b21e439b21b2928216b1c52154a7b2134a7c20fe44020fa3b120bec8120b497b20a545a209209d207a0b220490522049043202f013202d404,
  0x26330662592213257f9cd257a4b52572a642569c7625289cc2516a9a24f600324f12b924e904924dbcaa24bc32424674a3245617824560e523cc33123c340a23573b723303a622e9c0822e9a7f22e99af22c7369,
  0x27b434927b41a527a645f27959e22787a7827879ab275841d274f89c27171d9270e413270e271270e1b9270b28126eb42b26d59c126bca2e26ab13c26aacb926a58882691ca7268faaa265122f264d155264d0fb,
  0x2a650cf2a5aba22a3482b2a10ac629e3a3429b5a42299c966299c9322993c262965b1c295839d29343c62923aff28de13e28d422428910fa288b49a287c3902853417285327a28531a7284f2ce27f880227dcbe5,
  0x2cccae32cc24b22cbcc142c7c1292c4d1582c4d0fd2c449e92c3bbed2c369822c369122c020ab2c0206c2bfd39f2bad38e2b859902b859362b380192b0c1382b048042aae28f2aa8a012a8ab832a71a142a6516d,
  0x2e94ae22e93c352e843512e5c1832e4e8cc2e392702e391ba2e0faf72e09a202e0025f2df71802ddf1172dc091a2dc08dd2d3ec0d2d3eb3a2d3ea842d3516f2d350d42d2c4372d1307e2d130632d0b4752cd2ca6,
  0x31329ff30f51ca30b9bd330a919530a915c309b897307cbc5307bb9930598c330598a03022a9b30112e02ff40362fe805c2fb68ee2f7b43e2f72bae2f4f31e2f403912f344292ee9ad92ece8e62eca1bf2ea62ba,
  0x341616334160f03401a1033c411533b092f33b08f833a92db33a6006334a16433492be32e6c1e32e0c4332c08c832824793253499320fbba31ea2de31ea0a331ea09531d716831d713031ba3f6316bb17313fa65,
  0x35e498835e496935de2ed35ba8153591081356715735670fe35562d13546a98353c3e93537b4835379a83527a1c351ab5d34dd80734dc48e34ce4543485a153476027346d2093442ac43435af83421a8b341b2e1,
  0x381794837deb3b37de9b537c5c9337c21f737b695137abc6a37a684e37a68443784c78377197e377194437643143760864374e919374e8e136f49ef36e94be36e799a36e792c36bf0b136a698c36291f03615880,
  0x3a0c9ec39d68ac39d686839bd20f39b80de399b4af393c24c39378cb393786d3932c8a39213f038f087f38b295938abaae389d04f389d0483891bf5384ea9e383e43d383218a38321673829adf3818466381797d,
  0x3c6085d3c56c283c4807c3c343083c18c653c123fc3c07b803bfdc6d3bf9c943b9b41f3b932033b80cbd3b48b453b47bcd3b30a163b252ef3b0a2c73aed8403aba4a53ab23113a991523a440a93a38af13a0dc42,
  0x4042a294023bd13f2901e3f168a13f1582e3ef6afe3e95bf83e8c2dc3e81ac13e5cc2a3e5acae3e5537a3df00c13deec033deeb4d3db08163d933573d72a383cc8c393cbbc9b3c924223c853603c61a6b3c608b3,
  0x434f2534326a5742f694d42ea05842ea04a42e8b9242d044642a3c59422e3e0420929242033a441df99b41df92b41b19c741a9c5041a4135416e1fe413793a410d81a40c5af240be8ae408e83f4069c674064845,
  0x4592a45457b3a74575c24456a0ea455c14b455c110454534745451a94543c33452ec2145274984520249451aa4744e48ce44e3ae44495307448246844373de4424a1e43e3c2743c6bb3439ca97437b923437b901,
  0x47e115347c90be47120fc470f032470513347032b746f7a9146d9c2046b231a46aab9746a8b10467c83c4673abf464e3be464a3714649965463dc3a46353874611082461107a45ea3ee45ce43b45af16245af0f1,
  0x4a120d149f4b0349de45849d6b2049d1a2d49baa4049a917349a915449a825d49a50ca49a5069498408e4951051492c011492c009492001b490599848eebdb48c43d548a7221487b2cb483fa1a4806be147e1177,
  0x4ba62554b818d24b7a4ba4b6fba14b662d34b612c54b2b4c34b179b84b0ec914aec3c34ae4bd64ad83f34aa728e4a774484a62c554a5fad84a438984a4385e4a3c1074a20aa14a164114a162724a161bb4a12109,
  0x4def04d4dec9c64dbc0bf4dbc0904da60f34da02004d8eb754d5e90f4d5e8ed4d403f14d3fc624d2caf44ce4a334cdea994cc33f74c460594c45bef4c2c31f4c26af04c1e0aa4be82024be39f34bcb0574bcb046,
  0x51ae1aa515e8c451558a55148b6b513d40f51158da510ecbc51040c6510408950e2aad50ba14f50ba0df50b4ae7507201f50223b050051844fa31974f6d48b4f453194f42c724eb744a4eb71da4e579d44e22377,
  0x5359441532787b53220375305bea53011e752f730152de14a52a44a05293070528bc12528bb42528ba7552648c252648a45253850525384c524cbcf5248cc25215c4951edc9d51d4a5151c0ab551ae41851ae279,
  0x563d8f4563b45b563345d55dd8ff55b5a17558a2c055760eb556c29d5542b16551682954e400154d5b2554bb26d54b71e3547535b546aa615426a8854038e253f883853e924a53d497653d491e536f463535e82c,
  0x589c1cb5889028587f10c5840bcc583c82d582f83d582abfe580c10e57d232957bea56578b174578b0e45788a05577f992573cc5c56dd1d756d8b5856d142d56bd9e156901b256720ef566c1be5651488563d987,
  0x5ac6a6e5ac69bc5a904775a869dd5a8518b5a850f55a79ab25a6c92a5a06a3c59e8a2659e71c459adc53599fbe6597c44759791475979122594bafc59419345920355591db9e5903a435901bda58d502f58a6b32,
  0x5da233d5da22855d9b3765d6d3215d551db5d2923f5d0944e5cecbbc5cea0cd5cc48265cbfb7f5cbaa465cb50185c91b435c91a6f5c06add5bfc00d5bfc00b5becc525bb62c95bb53665b8611f5aeac735add023,
  0x60a8b5e609eb8660611406002c6b5ff647f5ff61f55fb1cbb5f9f49c5f87a4d5f5596c5f22c965f1ac155ebc1ed5ead0555ea2a505ea01f25e650bb5e650915e069425e068e95dd79c25dc1c9f5db48055da240c,
  0x63b9c2363a7aac639a2d263638c56346328631318563130dc62f1ae962c0b2a628d3d962229e66210867620941062093446209273613e2a76134471611537d611338a610b25c610a37b6106bd760d696a60c712e,
  0x65ba4a165ada8d656e96b655f31d65412a9653ba256532c45652bc0b652bb3e6525b79651c23e64d435264b90a764b9083649235f648406f647181264714516468cb4645e3ab644fb9364249e063f42da63d2865,
  0x68a60af685420b6839b70680b0246804b8267a1896679d80f679d80a6769b3c67699b46758bdf6718b646707bd066c7c2c66a4bb5669fa936684260663289f663289466291e4660a2a465efc1965dec0065c7a31,
  0x6b653156b15a766ab58206aafbca6a821c96a811966a811026a683e86a6382a6a5f23b6a4aa446a0b83969fb33569ed3e369c217a69c211d69b5bdd6950374692da276907a9068b011c68ad14368ad12168a60bc,
  0x6e63bdc6e4acad6e2d0106e1b32d6e0222a6dfe4876dc39f96db709e6db70766d550bd6d550726d33b416d33a746ca11e56c5ab186c39abc6c27bf96c261246c261056c032046bdec166bde9a66bd1bb26b65b2e,
  0x702b3bb70298d77027218700f2356fdaae86fcec566fb535c6f8207d6f8205f6f6d8546f6d84b6ef22376eef4b16ec82ab6ea4b266ea095a6e9d4056e9d34e6e9d27e6e8a98e6e88baf6e758ba6e71a1b6e6b0b5,
  0x721406e720e20871e6ad671c611371c60ec71a5c1c71a21d0718a01c717dca8716939a712c3ce71273957111ca470e3c3470cf9d370b607870a73c470879f17070993707095e705ec95704728a703ac4d70383bd,
  0x74c6b8874a0a6a745ca6774514b0744848674390567439042740bb1273e943673dfa2873d81a473a93857340469733f90672f6a3d72d32b472c33cb72b60b872b60b0729b884727faf67243bf4723893f721408c,
  0x7713401771334f770fbd877052f576dfa82769ac8c76920ad767dc4c767ac64766ebad76544b7764622b762f1007626c9e7605ba876028d875b81ce7593431753c99d7536825750c09274f383e74f140274f11b0,
  0x7970c92793ac6e791799e79059c878f798678f78e078d810d78d5b5378a9956789d9d2788a21d78708b47870861786e39c78472637828c8978273fd7813ca277b91bd77b60b777b332f77a0920777e2c37713b67,
  0x7bc33337b800177b4a2307b448337b43a5e7b3b1717b344307aed1727a9f9d17a882117a513637a48c847a360a27a360757a328357a18b2c79fd03b79f815079f80db79ee47d79c100c79be8c979b9c7b7994b0b,
  0x7dfa1eb7df93ac7df716e7de42d07dccc3c7d743097d4c3d47d45b057cdccc47cd4bb87cc72ec7ca694c7ca69147ca64577c9338f7c782a07c6914e7c5d0c07c549607c49c327c340737c23c6c7c12aa87c06ad5,
  0x7ff8a9c7fe2ba07fab9a27f6db727f47a9f7f31bfb7f3098f7f309377f1c10b7f1c0d67ef89d87ed99de7eb9ab07eb3b227eac93b7eac8d07e6741a7e392a37e38c857e282967e19384
]

private def fiberData58 : List ℕ := [
  0x2ba12d02b3c09029ca63027ca14026a08a024cb6202329ef021002d020b2fa020a93d020a8d501ff21e01cc91501993cf017bc7e0176c8801742440102bd700fdb8300d230f0053a690046850004684c00042a2,
  0x56d93b056d8d00550c180550a7905509aa05258a90509aca04f228604c6c3e04bfc840485480046a30d0461b5004573d60448a82043c0a1041fa8f041bc980401c0204019b003c597f03a819b03a812b0356ac6,
  0x8630f808092d007f44c407cd200079c0d8075e8b4075e861075e20807341fa0731836071fafb070bac707061dd06fd1f006d803506b21c7066c31d061d0a2061d0750603b0405ea35d05c4c4f05aa4bf0597ba2,
  0xa7729f0a4ac040a4ab4c0a4aa800a39b180a264120a263420a262750a244b20a0947209cdca009b73e209988840976b5309694670911b1609063fc08fc35108bdc1b0885195088515c086f9e80863c49086312f,
  0xd0bc2e0cdf24f0cd80cb0cd806d0c9b36d0c9aa380c9918c0c929730c929540c812200c779b30c0f0010c0cb310c02be00bd695f0bbd1170b840330b394060b3927d0b391b10b381720b2f1330b2e2d50b2b4c1,
  0xf8b4420f7c9520f77b290f6041c0f453590f1c2e60f0746d0ef210f0ef20ed0ed61d50ec54250ea823f0e5d1240e5d1050e4d8400e49c050e49b4e0e49a7e0df7bbb0da4b700d7a8970d293a70d24c680d12bb4,
  0x124c8f9124344c12408731229bfa121289b11fec4b11d9a8d11d095d11d09251179b8a117393f11552591123c7c1100a2510b793910830a810830871073a0b1012808100489e10048760ff43430ff426f0fa4aa3,
  0x146dbf0146ac2013f131313ee48113db2ff13d22ae13cfcb813b3c60139b146139b0e813992e113828bf1382890137ca62137948c133d983131e9a0131442712f11ed12e422712e33f8128f3de127a8801269ca8,
  0x16b190716973d41696296168b0fc166631e165e1111647aa41636834162cc0b162cb3e15dd19f15d9cbc15d50be15be2f71555a4c153d2ed152d4a4150038b14de3f41493078148fad4147e899147e862147e84d,
  0x18de14318de12118c038818b28bd18b28721897a0c1881c6b18644b0180a0ee17fd9c517f2c4a17d43b217d381b17b7a9c178ab081784803172cba81710b1c170b11b17049e516e6ba116d49f216cda2816c04a5,
  0x1b673a51b551d61b374a21b10a521aca1581aca0fd1ac71ca1a9f34a1a4ec9b1a4e9751a3595619e58ff19c09d219b8a92199d9cb197bc4d19619e2195eb99195914719591221958c891930ab4192d487192bbc3,
  0x1d5ab871d554521d4e8291d28c391d2807f1d1d46c1d1b2eb1d1b29b1d0a1b21cf7c761ccc3481ccc1a81cb09ad1c9ca261c890a71c890831c699eb1c5d4511c36ab71c234011c2334f1be24281bd62871bd04bb,
  0x20373b620188d91febc3c1fcea491fc12a91fb440f1fb08411faa3e81f6c00d1f6c00b1f6ab6a1f6a2881f4b3461ef83a91ef4ad91ecf9c61ebecb91e631061e6216a1e619a21e3209c1de739f1dc58931d8c010,
  0x2252bc42226bcd2215011221500921f3b7121e494f21e48df21cbb37214522c2138241210a41a2108cb120e319c20dbb5220d488d20d486a20cd4c020c52892092191208fc62206912a205d3822053c5320402f5,
  0x256f8e42536828251f99224f84ae24d8ab924d22cb2488c0724889ae24823af245c3ef242b8d7242b30723cc21823a7bc6239fb2423902132387bc7236b06f23173d1230f232229f123229f101228bac92257bb3,
  0x275dc08275da7f275d9af273397c272f306272ab23270ab3326f883726cc40a26ca16e26b5b1226a715126a5b762693c9c267bab826190e6260737925f32db25e4b9025b705925b494d259ea602571134256f974,
  0x2a6c2e02a450302a402772a3b2052a1c9b72a172c829e8b2129cb9d329b32912982bfe297fc1e29532352944ab329244ac2914434290a0ac290a06828eb24828739ee286e89227ed29027ac3642784b73277e31b,
  0x2c9d04b2c942232c853bf2c7803f2c6e3dd2c698c22c698a42c232dc2c19c112c19a722c199bb2c071d42bac38c2ba526c2b9c0602b631402b5a8d32b3610c2b1bb982afd01e2ae81ec2ae60e22ab4b852a6d199,
  0x2fa99382f963652f86c8b2f623e32f4721d2f2fba62ed68062ecda8e2e8cb862e7e3bc2e252972ddf4902dbc4832d8d25e2d6a4592d5b1f82d502af2d40c262d37bc82d119c42cc8af32cb19862cb18e02c9d054,
  0x31ff03931fcb0b31edc5c31dfbb731ce3603173caf314c3723147a2b31133c230c98b530bba0730ab87e30ab863307e898307e85e305bc00305aa5f3044b7a30433933015aa62fefbb52fde0c02fbf8962fadb2b,
  0x352f35c34eab8034ad2bb348f858348f84a3454c96342787434100b733d640d33d633a33d628433d2b1533b81de33a2450338239e335891f33098c933063eb32fb97932c3a16326a981326a91632670eb3220807,
  0x37681ff372fbbd3700ad636f435636f14b53675b4936759a536632ef36602f23642c383626bb135c822f35c733835c71b635b20e3358dc193584294357c204356f8ae35541e735400a6353d8a535333343532c55,
  0x3a1c25439ca94239ca8e939a61e139903783978be639772b539719a339702cd396224e394e38e3936bc9392baa838c19cf38213dc381c395380a1f137feb9b37f8c4637e713137e70f637b613e37a293537999d1,
  0x3cb84033cb834d3cb0c8d3c9e1203c991f43c674483c109623c108f13c0928c3be78ea3baa1a13b9fa533b541d73b1822d3b129783b128e53b032d83b002ac3adf81f3ada1f93aaa1d83a6c0ce3a4883e3a39394,
  0x3e87b753e8711a3e870dd3e6a3f73e523103e4b1093e4b0d13e438b93e438713e2d9503e2d8db3e280233dfcb283dfa4aa3dee0aa3dda34b3dd80b33dd805d3d7abd53d5d37b3d543773d372c43d334613cbd32f,
  0x40790f04073b574066b9a405a303404e09f404e0944031877402702140230263fefca73fdb0143fc5ab13fa72bf3fa32213f7c9e63f68cb63f2fc403f1aa223f193273eefc953eed94b3eed9103ec10fa3ec013c,
  0x427c2da426da47420e47141dbb9741da98b41da8f541d4c6f41a0431415829541160044113c0c4113b3d4113a85410dbaa410d9fb40fb97140f912e40f7a5d40bf38940b528140aab9c40a31b840a22434079163,
  0x46ad13746a180246699cc4635a684526c6444ddadd44d3bf6443a07044378c8441e2e84414b61440210d43d2a4b43b289a43ad99043ad93643a215a4371250434fafe43459df432ea6642b522a42ab2fd42924bd,
  0x4a34be54a219e049feca649e317649e311e498dc1f495bbfd48c9bb948b72424897b174873a4d4836a5c47f91c147d53ad47a081d47a03ff4774c35476588e47552cf46f81bf46e501846c8b3246b344e46ad18f,
  0x4c26b224c1e2c54bfac454beccb74b9a87c4b5fb474b5f9a94b59c374b4dc7f4b4bb6b4b431284b252654b21ae44b1245a4af61f54aed21b4acf00f4acf00a4acaa024ac200c4aa4c444aa2be14a71c6e4a45bdf,
  0x4e342464e3123d4dff97b4df516b4dcac924db94664d8fa7c4d890c64d890894d76ace4d41c634d1ec774d0e1fd4d0b8164cf8bae4ce4c7a4ce326a4cc3a9d4c82a104c744694c659f74c4eaf14c3fa3c4c28900,
  0x51df9e451b68de518bc2251388f3510816f51080d450f201c50eab6750ad17e50ad14450183d84ff34914fd3b6e4f273ea4f132244efe3014ef11da4ee1aea4ed6c2f4ea015b4ea01274e7e3a44e7346a4e43ade,
  0x53b34b453ae42d536fb3c536f9b4536f800534d9d05347193534715e533c89d530c9be52d4a1552d249352d22a552ca48652a81fc52929fe528a293526d0c5524b43f520bbf2520498a520496751ee4a351e4cb3,
  0x562503155f848a55f442955da3da557a45b556cc825569c8f5552c33552f1cd550c47854d015754d00fe54cf97a54cf91d54c202b548624a546a3145469a5553fd26d53db1e953c34c353c014153b925653b523a,
  0x57b501957b2b11578f08857730865773079574ec43573fc10573fb44573fa7357351c8573402a571b0155702c9a56f232e56e4b5856b42a1569205756920465683964567982e567496d56748cf565aabc56490cd,
  0x5a3b1ac5a24a5a5a103c159ff9f359db2bd59bba0f59b702c59a79ea59664ad595537d5948c3a5947396592b825591fb91591f18058ddafc58d616c587ab2c5879a8a585805c5849b5a58243ec57fb33557f7055,
  0x5c1723b5c15c5f5bc83025bae3a05b96c305b841895b840f75b79c365b6c9885b6c9695b669665b669325b543b05b4f9455b42a1a5b2f3e75b2e90a5b0f8495b06c415af7b1f5acfca95a8cb055a8a8c75a8a885,
  0x5eb18205e802e35e4ec9d5e3f3d25e3937f5e310525e310435e012f65de62985db79db5db28ca5db28695d4f99e5d1542a5d0530a5cf8b7c5cd69085cca1985c86c9e5c8588c5c8586e5c7cbd05c4990e5c1a479,
  0x6163ab0612494e61089ce610884f610884860b9a0e60af93a609301360902ec60768676058a346010a1c5ff998d5fe43cc5fbd2705fbd1ba5f7a9f65f77ad35f45bce5f0b3ba5f04b5f5ef13fb5edb9dc5eb1959,
  0x640582263a68f263a605363a6047639bc2b638fac3638333063353f5630d0b8630d0b0630795563078fb62e1a3962c1c9462a099a62a092c628ea5162634c26247adf623e8bc623e8af61c4267619c94a6164866,
  0x665da2966313f166033e965d686465d0b1965b525865a419665a410265928e765622f4652b0b66510bc5650c21164f0c5464eeb2064d52be648bcbe64873556458368645445e644738d643dbcb6425161640b1bd,
  0x690bc1d6905aaa68f1ca168e3c5768cfb0c68ad92668ad9036841832682faee68192cc6812bdb67ee83b67e0bab67ce16567c68246718ae766d2b5466cf97766cf95366bf29a6696be46692984668298766828f4,
  0x6ababf96aaa8ba6a83bb86a54c2c6a4a26e6a4a1bc6a26cba69fe97069f930069f688b69cb04e69cb04469b292969920bb6992091697583a696e22e6965038694a9a4693db41693da74693c94969323be6912a8b,
  0x6da79306da51946da51046d303366d122196cd78826cd787a6cbcb7e6ca74146c9c35b6c83b746c713ca6c6bc3b6bc88516bb82096bae1826bae1126ba6c476b873d36b5bc3d6b24c7b6af205a6ad6ba36ac0a30,
  0x6ffe18e6fef9e36fc10b26fb02ab6f9b2646f95ae26f784756f490656f1039d6eac1c26e982316e8f36f6e862366e7d2f96e73c706e6640e6e109c96e03a766de731a6de329e6de1c156dd1a376dac8b16da7968,
  0x732026b73058cc72edac072dca4072db83c72b48c372b48a0728d2f872438a3724389571d7bd9718b8277172b25712185b7115c9970f321f70cb94c70cb91470ba99770b89c07088aba705fc327038a577037c97,
  0x766b8ec761e2d1760f8d275f947375deb4075c0a6175be05675be042759abac759a91c757c8817576a06755047d750c8c174a5ab6748b369746a0ef745923e7456a33740236c740181a73b7c857379345735f465,
  0x78fb2d278f22e978ebaad7888ac1786980e784e423783bb0e7837c24782891978288e177ff2f077dbc9f77b499d778611877170457715339771528376f5b8476d581776c82d776b18ad76a983d769f86b766b913,
  0x7ae33ed7ad33097ac2c587aa29607a638c47a3bbf37a259d97a1a90b7a1a8d67a0c25b79e3ac279cf35e79ca20d79a920a7988b3f7980413798027179801b97978a45797397d7973948792c33b792c1b5790da17,
  0x7d8fb2a7d873637d5cc217d559857d558dc7d47b927d053817cf02a77cd64747cb73c07c600127c1db667bf2c567befa7b7ba5ab27b7688f7b6f2037b6da017b1ba787b1b9ab7b1a4167b1a1a67b194ab7aefc8e,
  0x7fe3aa07fa9b2d7f9eae57f9982f7f5b0da7f533ee7efac5d7ee607d7ee605f7edb0057ec09c37e7238f7e134177e1327a7e131a77e0d07b7df2a127debb267ddd8ab7ddd86c7dcfa99
]

private def fiberData59 : List ℕ := [
  0x37a2440328cb602fb97902f319f02dd997029c93f028829a028042d02681f60259a2502530cb025306d024b16a023acae02139ee016887c013bbb6013048600fca9f00ce3ac00c496500a341e009e32a007d3fb,
  0x598baf056a476055907f0551289053cc61053a08a0539c90051d970051b02b050d13e050737805048e304e816c04b7b0504988c7049888504904b80473c4404708fc043fafa04182e1040549d03c91da03c5a1a,
  0x89b8ba0891a470839b1c0838b0308348d8081f31208169b307f036007d81c9078f35a07891ff076089c075fc7f07281b806c32e806b107b06a29fa068cb15066c9b2064435e05ff32905f4c4005f22c205e6055,
  0xa6b1900a6b1360a628bf0a628900a5dbf90a5029b0a2728a0a0e3fd0a0b80c0a05c4a09db40f09a499509a495c098b1350973b01095081409441560905ad308fc0aa08f6b2e08f49a308e39ea08c9b26089da33,
  0xc28cc10c09b240bf936c0bec3e20bc4a400bb544e0baa1e80ba89090ba88d10b868a20b868750b863f60b834770b1d9f50b13a5d0b1193d0b118d50b0aaf20b0529c0ae5a810ae2c600a9c3cc0a81c310a73b54,
  0xef3b1e0ec52c40e771ad0e5b8880e40b470e409a90e281780e280e50e22c2e0e1b2760dae0840d92b650d85b710d7d3860d722610d3cbad0cfb4080cfb27f0cfb1af0cef3970cc12b20cb01c40c73b220c692e0,
  0x10a70fd108c946108c8e81062141103cc16103c9a61035231102aa660ff981f0fdea050fd723b0fd12290fbb1d40fb68fa0f9030d0f553d60f4998b0f498f50f41b9e0f3d38c0f22c110f22a720f229bb0f1f37d,
  0x13e630413d30671352376134f2a9132e1801317124131710513103e512e612312e610112b895012b88db12b52ad1276300126735b120a32711e4b8a11ad3f11199a3f113e89a113933510f79e010b792810a7158,
  0x167dc001678cac1668c6b16684591665aee165baf81653c32159c985159c8dc158ec781575b7e154c3d81534b7715303a3150b88f14f12f914e903314a53ee149d2df146534014359f714042ec13ffcb913fc22a,
  0x1878b9b186a46317ef94e17cb81017874ab17869f417690341767025175a140173c01b173a46e171995517198fb16f410b16f40d616eb3db16e746f16ce29816c518e16c3b0b16bcc5e168e0be168492f16848f8,
  0x1b3b8691b3199a1b3192c1ae23891ae09911acd3371acd0cc1abf0041aa74bf1aa639a1aa5bf81aa58701a6ec751a47b841a46b571a3aa2e1a038b119adca71995bcb19679cc194c3a2192303e192220818c00cd,
  0x1dd01d11da7afd1d9715d1d971251d838ff1d823b01d7c8a31d7c8951d7a8b51d6a0d91d041921ccf02e1c6b2411c1449b1c122921bc708b1bacc171baca7a1bac9a71baaaaa1b8c4a31b7421b1b4892d1b3b8ca,
  0x20048781fcf43e1fa62181f9f8ac1f9f8681f658261f4e0231f168511efea5c1eefa641edebdf1eb88f21ea39931ea395e1e96a221e7ec7e1e6902c1e54a451e510021e4f48f1e3aa171e1b2cc1e103911dd9a4a,
  0x22a60df2295352228094c2280914226daf4222fa0321d125221ac4c0219894a217b91f214fae721361c3212828820b394520ac47d20a18a6206b038205e0002052b51204f23d203038e202fc2b2029a5e2008259,
  0x25e31fb259b00f259b00a2546385250102424ff8d324eba8b24c925124ab4bc249d1d72483c24244f47c2423c8b2409409239dc3d236c0ee23684212335c472334428230fc3422f7b6422eb36922c93ce22a614f,
  0x29138a129134a229021c2290100d290100b28e88b628933742825be727fe26527f4bff27e723527e042c27d2bd327d12c82786bfe2762b9d2758b61274205a26fe2b326d50eb26a78ae26599e425fcaac25e9a49,
  0x2c8010e2c7f3082c5f2f72c3f9df2c3ab872c104532c030542c0304b2bb4c5c2babb312baa02a2b9dc722b8f3212b7e9622b7e8f12b650652b182c32b10a202b0915a2a78a9d2a21be8298ccbb296c4872944c30,
  0x2e623432e6226f2e438862e438792e0db882ddec462dd9abd2dcccaf2dc91ed2db5a3e2d66ba12d6401e2d63a022d61c4b2d502b02d422962d399132d398ec2d23ade2d0a9c72d090972cda9db2c968d72c9320d,
  0x3087395307a919307a8e13068a103040a67302d97e302d944301a2a2301a1722feb3c52fa50302f9a8532f9a8472f930ef2f569dc2f431bf2efb8172ee34972edeaed2edc3b22eb61602e9ecb52e95c952e899ec,
  0x32aeb06329fbd7328d22f3263bbd325caa4324d406324d27d324d1b1323fc0c323fb3d323fa853236bd93236bc2321d91532053b532012d632001e231a40b831a40b0316e44d312093931003cd30b700530afc5f,
  0x3576933356b20b353c97a353c91d35243d134f9aa534ef40134ef34f34d5ae634c1c1f3469c293447a4d34303ec342649233bf3d4339fca53394a283355129334c02933370bb333709132ff1d332e029732dd0c1,
  0x388133a3881284386bc04386bb4c386ba8038308b237f485937bcb90377613b37760d03761379375d3f5374bc4337392e5372a052372a04336d61d936971ef362c098362c05e35dc01335ba34835ba1a835871e6,
  0x3af1c413adf0a83adf0873abdc3b3a9f9383a5ac203a52b503a3084e3a308443a1d1d23a131963a131023a0ab8039e0aa339d697139b39f339472cd3930b5638dcb9338d10b7389c96e389c8603898a07388140d,
  0x3e2b2ca3e251a03e0f3a63da71e93da53e63d78a863d38c7b3d322cf3d2c2093d0f24f3cd93bb3cb80353cb541c3c838083c8226a3c7cb2c3c634b23c0dc0e3bef28e3baf1e73b0f89d3b0d4653afd9893afd8f7,
  0x40aaa94408e131408e0f6407ea2340261c0401236e40104583fd32373fd20c63fd20893fc8c123fc8b423fc8a753f8e2b53f83cc43f5bc2f3ef19993ed44743e779e13e69aeb3e6816d3e680cf3e590e23e2ba12,
  0x43da18143da11643b1462435d00743581e3434aa5a42fc367429d8b4429d861426eb6d42442f3421fa394215a1542093c341baa994197ab641898c5416d31941410ce4130aba412322d40fea4e40ba9cf40b640a,
  0x460c9ce45df09245aa1f945551fe454da46451dc9f451b4a04516a344513096450845d4500bef44cd09f44cd09444b933c44b91b444b4873449c0ab449c06c44962fc444bb5d442899e44119de440c26944034c2,
  0x48f99be48ce02048c1287486410c483d436480021e47dba2b47d5be047874b747844854773a1447734c3475f8ad475e186475e0e04733ace470eaab4705194470510446ff11a46ff0dd46e247946d9c9e466ac56,
  0x4ce52c14c312d54c1a4504bfeba44be496b4b954644b714224b5a4674b24c4f4b1e83f4adda0a4ab521d4aac2bb4a54b1b4a3e25849dc96649dc93249bc1a149b0bfc4999482493cb284934a114928b3f49213f4,
  0x4f131ab4ef61c64eeac034eeab4d4ee93104ec33aa4ebe9844eba1684eba1304e9cb2b4e2f9764e2f91e4e1f2b94e19b624e0b4384e0ac374debc254de1c834dc92d44dc42774db9bb14d5b43c4d1806f4ceeb7f,
  0x509499d508c8da5076c055076b4e5076a7e504ba6e504b9bc50468c95037b6b502831f50102c6500c9cb4fb297f4fb11204fb044c4f9712e4f8a2564f828494f720744f5c2704f5c1ba4f1f03d4f1846d4f13278,
  0x53163d552ef38152c8b3952c8a83529e0315284ae9527db9f52483685245a5b5239a27523310f52330ed51fa20151e209351d123c51c490051823f0516f1f05119394510718a510716750e385b50b62d150b494d,
  0x553d49c552b1fc54ff01654a7a6b54a32d2548d90d547ba8c547804f54780485467a7b54608c4545fbdd540ba425404bb954033e953e0a1953d236653b19f153aaa575386ab85385a5f535cc3a5352812534bbba,
  0x573388d573386a570a09b5702bbe56f820656f186656deb0a56d0c6856cf31656ce14756ce12256be22156af4b4567fab7565248d564b21c562d45b56292bc55bfbfa55b716355b70f055662915560494555ba54,
  0x596e3b459564235936be459340d259201d058fb46c58f2ad958cd45758b631158aac27588b435587b182587b1125870b465849413584927158491b958443585833827582218758220f457fc80657ee3ae57702ae,
  0x5c1938b5bdb0a75bdb0835bd6b345bcd3455bc64695b7ab185b6c4025b6c1b05b5bb8d5ae54bd5ad743f5ac53235a983ea5a8583c5a7e1e55a3c0645a264145a248395a1948a59eaae359e9a8259dfc1559b5ba8,
  0x5e1a3c15e0784d5e003a75dfc8365dee3325dd21735dd21545dcd9fd5d7ab6f5d6691b5d64b0f5d422a15d41c8e5d362135d26b985ce91265ce91035ce88325cb8b9c5c93a305c8424b5c34c2a5c2a4075c2a1ae,
  0x6041236602633b60261b560062fb6000a905ff63835fee2e25fb11d85f721885f721695f5f3c45f5a3365f518de5f3c35c5f112c55f0416f5f040d45ef64525ead0815e68c0b5e68b3e5e682c05e523a05e41c70,
  0x624d040623718c6209a4c61f881c61f33bc61ebb5361cd13a61c115f61be81161be80961b3a2461a531a6163845611c2a0610c3b860e0bf760c63de60c44a660a2c1060a2b4460a2a7360a02af606ba5060461ca,
  0x6559921654ccb16543399653537c64a6c336475a2c6457238644a082644a07a643489e643487664279a463fb95163e614b63e611063bb4816311bab62ffb2d62f4bb362ec45a62dc1f8627a30c6272be36265964,
  0x67aca7967ac9aa67a8c9a678b8a56751880672f4ad6721abf670fac766eb06b66dbb1766cda6066c01d666b9c73668cb2f666a1086662bd266592536648c48662b1c565f495265ecb7565b1a0f65aaca46559943,
  0x6a74c1d6a423926a0432569b43c769b1382693bb09693101d690eb6a6905adb68ec2cb688d106687f0bc687f0af68731d56864c396863028685529368051eb67ee4a867e18c067e12d067c3bda67bfcba67acc18,
  0x6c6ec916c429616c2a1ac6c2693c6c1ab026c049bd6bf6aff6bf33a96bd0b136b9c0196b8910a6b882006b5531d6b14a0e6b144986b0cbdc6afdc266ab9c996aaa1746aaa0e46a7d8586a7d84a6a7788c6a7786e,
  0x6f359a26f3298d6ef4ab46edeaf06e90bed6e7c3f26e618c36e618a06e531cd6df8b386df89b66ddb1dd6dcb97d6dcb9486dc2c846dc1be16da2af56da04556d862956d2c9776d2c9536d07beb6cafafe6c8cada,
  0x710237070f9c4270e92a870dba9e70ba83770b4b7b70ac45170a71c87097a55706b19870533f37051aa6704db8f7041b73702846a701c41b701992a7018917700220c6ff88c86fe89426fe88e96f77c896f38801,
  0x737c4a173703637367818730ac80730826c72f802272ef95b72ef92772e8a7c72e3cb372c095772c08fe72b03bf725cc717220466721f28d71f544571f3a8f71ab97b715a4aa7139ac97136a63712f82f710aa3a,
  0x75fa21675d307d75d305f75ca09975ca0627597af1758283a7580bb77570b14754ec54753307775272dc74d6b5974d685774d6846749991874962dd747899c7456ba573d234b739899b739892b739780e73802be,
  0x77cbc9377c64b077b9134778a1c17785041778107e7781063776fb967761262775c83b77534a9774997c76b2b7a76a7bca769088e768e349768e1a57673c88764730e762c35f762935576240f976099b775fac7a,
  0x7a7b3727a72bc07a6c2f67a1ea327a09bc879c78a9794eaa7794334a79234be78df85078df84c78d710778d68ea787697578628bd78628727853bcf7853b3078122b178102d877e411c77e40c277e40a477e0268,
  0x7d770567d770427d292e47d258217d078157cf048c7cea0b97cea0717cce4197cc19117cbb21f7ca8b417ca8a747c70aea7c5818f7c581377c47b207bf881a7bd1b077b7b3d07b4bc1a7b4805c7b1d3c67aac0e6,
  0x7ffa2267fe81f27fe38b37fe385d7fd94967fbc1497fac2047f758037f61aef7f552437f430f37f199837ef50e77eedbc97eba9597e8fc497e84b337e3e2d77dc7a6d7dac02d7d82a48
]

private def fiberData60 : List ℕ := [
  0x23038a01f331e01e283701a535201a12a701651dc016199c01590de0147c5d01412cb0113ae5010e86f0100403010034d00fa8b700f287c00efb5f008c865008aac1002f106002c827002a9ce0026c8f000936e,
  0x4a222b049fb6b0497414047cc210401b1a03fea6303d14810379a1103470ca03470690323311030b22402fcc7902eba4c02c10bc02c10af029faee02963d00294acf02843660281a3d027501b02631fb02612a1,
  0x6c63ab069c29f0698baa069319406931040676a65062b07f06214a9060034706001a905f5c9705f547c05c424e05863810581bcf057c313057a0200567bc80543002051812804fdbdf04c8ae604be41d04aeadb,
  0xa0f37309e20bb09e2091099e336099dcbf09951bf095c2920933c31091b08108cf05b08c71e408b61ad08b289c088dabf0881cae087bc3408761d30864a0b07f641c07c2af807bc00807a4ac40790a990704254,
  0xcb70150c8f40d0c8f33a0c8f2840c85a0a0c7eb790c71a7c0be5c180be5a790be59aa0be4aba0bbba900bb5b3f0b7ab3b0b7a9b50b71b280b5ccab0b564840b1c1e50b08ca50ab13220a401a40a274a30a1f96b,
  0xee54470eb728b0ea93150e7811a0e780dd0dfba150df1a940dc58c10db098f0db09370d9b2170d554ba0d4b2b90d469e90d2b3db0d0dc680cfd3fb0cfd1c80cfc93b0cfc8d00cfb9130cfb8ec0ce2b370cc8964,
  0x115780d115780b11453c011263f4111ac0a1111159110700e11044ad10f282f10e2bbf10ca4aa1087a4d1061123106110110522e40fc71d80fab3070faa9e80f5dc780f422690f40c770f1313e0f0b85a0eff29c,
  0x14b5b1014a22a014a135314908c914774be1476aed145aa78145a9ab1440c5e142802113f590d13ef88f1348b0612ddab212c005c12ae3f61275a14125c47b12481601208a1a11e42d511ae487118890a116d935,
  0x16cf15e16cc39d16bf1ac167f17e167f144167c907167bb35160b1a0160537b15e1c0715e19ae15a19d715972301591c5f15882d01587a86156723515460841522c6514f19f114e994214e98e914e0b9914b9266,
  0x18b8071189dbba186d8ad185790e184931b183633c18361b41826aec181e87017ff2fa177f35d17718c217718a4176cb7e175998a17599671741c111741a7217419bb174001d16f5c9016e9cb716e0a4016cf193,
  0x1ad2c0c1ad2b3d1ad2a851a9a4bb1a961ea1a743c71a681de1a63a561a0c4891a08c3c1a02c0919db83a199fbe11989be71976b5e1973a9e19631cb19603391960283192c1cc191ea5718fab0c18d0a0c18b80b9,
  0x1d723ee1d543e31d2d8a91d0a9491cc48f91cb13d81c9e3051c8b96e1c14a3a1bfb0041bf83431bf826f1bd948e1bd69711bcf42f1bc49901bc49361bb72231b9303c1b34a071b2c1701b289e71b019eb1b013de,
  0x1ff30d11ff2c761fe10171fb32601f9bbec1f82a031f75c951f623a11f4288b1eec9c31ede3a31ed810c1e922f31e8a8601e653ed1dea0b61da841b1d97c451d9487d1d9485f1d8c9e21d7a1241d7a1051d79c3a,
  0x24a9b5724a82a82498a58247333023892af233c00722d53782299b2122934a82283424227da97227c89d224fb56222428721cd386210e3c120e83ea20e793120e78f620ad24120808452052bb2202e1991ff3109,
  0x2634139261f49a260d119260d0e125d342c25bda0f25b2c802596ad7257a474255ac7f254f417254f27a254f1a7253a02325332b6252e8aa252536f2513b80250cafe24e34b824e320224d911124c293f24c0a48,
  0x28a526d2896b23284db0d283e01c282dabd27f92c927dfa7b279f0a3279f095279c3d2277eb2027372dd271922e270ac7226cf9d926b240e2695af12688a9626782fc26670c726670852657073264daa526450c0,
  0x2aeb0242a888192a77af52a6b87829f582629ea3f329d0c7e29b738d29aa1be29a4b9029a3a50299f163299f0f0298488a297f8a6297a2d82944161290207e290206328ea19128cf4a228b4c1528b201e28a88cd,
  0x2ca01782ca00e52c6e25c2c6c3ff2c648a22c648752c5e9fd2c20b942bd3ba72bbd39b2b7fc042b7fb4c2b7fa802b76caf2b758542b7584b2b602382b580da2b53b712b4dc992b4c39f2b40a442b3e29b2b20c32,
  0x2f393e82f3224f2f0f0c52ec602a2ec1c402eb23fe2ea822a2e9b3a42e963032e5f2272e5335c2e4da3f2e24ba92e0e9562df03852dc92c82d9b2222d8f3622d0aa592d03a262ccba932cc81892cc80f72ca889a,
  0x31c409031c314e31ac1e6318794031249f230a208e309ba5e305e3273048b97303a9653015a8c3008c662fd44602fc91e32fbd3492fbd1a52fadaf42f853af2f7449e2f6889f2f688942f671c02f49b482f499a8,
  0x3469ac23464af7345311f344fc333409b7c34052cc340323733ae02533628e3330ca423305857330584632d3be232b928e327243d3265c6c3240133323d358322f201322481f32212bb31fec5431d136731c40bf,
  0x367441636741a63663bca364f053364f047364e2e835f2b9535ecb0435dd03435af2ae3553c123553b423553a753546c5c353b298352b166352b13235201a23519b2d34f01dd34ef32b34df07b34d4b8834b3491,
  0x399098439452de39388a73938883390397538a015d38a01253862c673857ae3382d4b938182fb37d04b637cc35937be35037b9bce37b1ac537a8bac37609683760930372023b36ff85636ff84236fdc4436f6c5b,
  0x3be23c53bb989b3bb640f3b988b33b9885d3b6da463b5d3f73b2eb193af5ac03ae9c503ae3bb73ab58f23a9e4013a9e34f3a94a313a3d9263a3d9033a25ace3a158d73a0aa9a39f5a6739e729d39d7a6c399f3c4,
  0x3ec7a5d3eadc6f3e7ba2d3e203e43de93023de497f3dc0a0d3daf0fc3da74c03d899f93d3e0b13d393a63d2a83d3d281003d0a2a23d068963cfb4233ce13a23cbda343c9e8513c4f04e3c4f0443c3c13a3c09389,
  0x40d381440cf33340c53fc40b50b440b5061409f91c408632f4064a474060bfa405baa940498d9401a4b44007a1040069c940053913fff2ac3ff1a293fe43d73fda1f03fc9c003f962393f6dc8a3f2c9ca3ed9475,
  0x4521181452111644ca49b448d482446d893443f1a34415b3443b694743b6922438948b42dc17b429b1cd428d06b426917941ceb0e41c1c0641c1a7d41c19b141ba18b41ba0f5419131441568b841568b04153253,
  0x47fd331478b4a7477cc57474c4a4471b0ce46fbb8346d48ea46c521246afb93465ca3c463d917463b8d846351984627c37461b8ac461b86846143f245dd17c45b5b9c459bb8b4597bbb4589ae145458c44535464,
  0x4a90bb44a65c924a569924a452e949fdcc249d63dd4968cb249468164942a21492f1f848f4aa348e925148e72be48a7a6148a516f48a50d448971734897154488e108488cad94850bb0484a39248449d64834bb1,
  0x4d060d24cf28294cdb82e4cb42494cb14424c851154c7802b4c663e94c2bb084c1e3324c1a4834c11c0b4c11b3e4bbe4c14baab464b821804b63bb64b4292f4b428f84b4188c4b4186e4acb3ad4aa88314a999c5,
  0x4f862954f8442d4f4ca1c4f3e1764f3e11e4f2196d4f218cf4eed44a4e64ac64e5dbb84e509974e4793c4e30c2e4e094414dec2b74de03ef4dbaa364da1a5f4d9b19b4d9b12b4d7b9294d56aa64d36ab84d1d453,
  0x51d896c51d036151ab2ff518b4595173ab3515faea514e270514e1ba51342c3510d49450f837a50f23b550d119a50d112c50cc08250cc07a50a9a8d50a14395086aef5049bd550468a54fd3b254fb7c984f8b96a,
  0x54b2813549acb0549541a548e03254790d354748cb547486d541e200540135b53e030f53d3ab153d33c353beb2453b72df53599ed532194c532191452ee39852ec9b85239316523728a5223058522304a5211141,
  0x57b48a057ae0a1579f1d1576cc625768c7d576787757424c3574041957251b357133635707c6a56dc2f956cfc2056510a85651087565015156369c15629bcd55c4b45559628855884bd5586b4b554b19e54fcbe5,
  0x5a20ab45a1b3a859b2452597a838594dc5559443f959343b3593131c59253fd5909a6b58d2c3858b432e58aa152589d488588e0ba584e11b57f242957dec0257de9b057cfbd657cfb9657c895857c88fd57b48c3,
  0x5cafbe65c9f8b25c951da5c6a04f5c6a0485c614ac5c54c1e5c5343e5c421625c420f15c38bd95c1bbc65b9ab175b8a3ae5b6d1875b6d0f45b592625b3038f5b29a825afbc225a9237f5a769d55a72c7a5a38022,
  0x5fb230a5f9aacd5f858335f84c9f5f713cb5f4daad5f3632c5f0a3405ef093d5ef08d55ed68995ed68625ea02b05e61a685e5c8495e4803b5e40bbd5e1d1ec5dfa0f35dc68925dbebcc5d8346b5d80b645d122d1,
  0x612d3a0612b950612b8db612483e611e8ff60f7ae260dac1f60bf10b60bf0d660bea1b60bc2d360a4a816064b77606310f60630ed6041983601e8ee5ffe0395fec21f5fe24a65fde3685fdb3da5fbf9435fbf921,
  0x637b341637b274636e2d4634db12633244d63243f16317c4f62be43b629da91627c48d626cc5a62673f56249888622f92d621718662170e0620c1ff61d41cf61c9b8c618e0596187a0861832f0615d995615d95c,
  0x653c9b66539b72653943065222b564f618e64ee92a64ba3eb64b3c1064b3b4464b3a73649726e64971bc64943f0646645164609b76438aa4641e01a6419aaa63f9c2763f046363e3c9663b3c4663a24a0638c945,
  0x680bb75679a4286792bb96791867674f918674ac9366c92dc66c780566bfafd66acb5166aa040669600c6658028665103566438006637a166610b4a65eaae065e8b6965da018657601265509db654946d653cb38,
  0x6a510726a0224b69fc46169cb41369cb27169cb1b969c8bc269be03669a38746974ae7693b1f66918a32691809e6918076690f9fc690f44368fd0cc68de80f68de80a68d617d68d614868cc14668cc0e868cb22c,
  0x6be18556bde0866bde0796bd30666bc203f6baf04d6b972f26b83c586b4ecbc6b261c26b219386b19a4a6b16bd16aca1ef6aaa2286a92be06a929966a929026a8994b6a899106a772bc6a67a206a5fbf86a510bd,
  0x6dab1c66d9b4496d8e1d46d8a1a16d828306d819fa6d414056d4134e6d4127e6d321826d321126d2eada6d138c66d138896cdd0806cc02ab6cba0e26c8995b6c899276c6a0106c5d3766c4ab6a6c3543f6c338fa,
  0x6f2e1ee6f23b9a6ef70e66ef5b706ec4a056ea2c486e9535a6e9295a6e79c256e593556e3514a6e248986e2485e6e173656e13a096e0d1726e03a2f6dfec856df518d6dee8be6dee0526dee0436de93d36de48c8,
  0x71cb4a171caa3371bb25b718eaca7185354717ec9d717749c714eb01713dcb5713ac4c7122b1d70fdb0970b299f70752d2705992e701946e6ff5a256feb17a6feb11d6fe9bd46fa80646f6ea066f6b18c6f540ae,
  0x743fb6c73d28ef73caac773c5374737e82c737a14f737a0df736f8e772fb08d72fb06a72f036d72d7b8272d382d72cf94d72c7387727728f7268245725f42b7249a5272378eb72349b2720000671e181171e1809,
  0x773939e771db2976bbc2676b58ab76b586c76b285076b284c7615988761596975ef38475d840875d827f75d81af75c727675b423e759015575900fb753a157753a0fe752347375104b374c04b174bba1d7477b8e,
  0x79ba98579ba8dc798fc2a7951a647949c8679471c479461f779373c978e94c478e5ad678d62f678c284178779c7784b974784b8e478449fe782f26a78041bd77f197777f195377a9a18776eb6077613267744003,
  0x7ce23007cde44e7c9f4707c6637d7c5b2eb7c174357bfca137b973a57b534697b4fbdc7b302557b0ec367b0d48c7afe1f37abba5a7a68a897a5db2a7a5ab1f7a4fc717a40a047a131f579fd8b579ec1d079c3934,
  0x7ff63bc7ff2a0e7fde0977fc51e07f8c2777f7744b7f701f47f698017f4d1df7f3395f7f30a197efd19d7ea49e17e844567e662437e57a1e7e211d27d92b0b7d4bb187d1f3be7cf7920
]

private def fiberData61 : List ℕ := [
  0x2d942102bba3b02b70e602a4aa902909e40274215023e945023216c01c6c6f018fb7d018227c01468c500e2c6400d114700d112200aaca0006300c00260ab002606c001b3b400130b6000d054000d04b0003051,
  0x5590f705573670551180054f4460522a5e0510ba40502c3104e0a9704dd4b404c4c3804bd02604abc27049193e04783a10414c1a04023fb040201a03d243e039b39103934250386a0d0357b1f034518e02ef467,
  0x705a4506eebef06caac006c52300696010068f3f8067ca4c0641c45061a13c060404f060404805de41605de1a605cf3cb05cb25d05c60b105c183f05988a9058395d0583925057a0060569bee055c9520559189,
  0x90f3cd08fb02708d98b808d98b008d43c208ce17608ce11e08bec2408b8b0108a8b5c0894258088e3b0082a359082728f08208c308208a0081e1b208089dc0801cc107c622707ab998078625f078083b0747ae4,
  0xb688d90b681990b2d4630ab831a0aa61e90a7a4280a410920a2daad0a284890a233f70a1f17509f592409f590509ee1c509d93c809c33f509ae0a309ae095097502b096d93a095f351093cba3092fad6092a2ca,
  0xded4a60dde3020dc9ae60d9211f0d84b820d5a3340d508fc0d2b99c0d123450d09c050d09b4e0d09a7e0cdd2690cd021e0cae1170c99bb70c8ec960c8b1f10c8339e0c7bc730c65af50bc606f0bb232b0bb0c77,
  0x109cbdb109739d107d9e5106097e1060944103ab690ffc24b0fae8ce0fa1c3c0fa00de0f991be0f9749e0f7a49d0f761c70f758490f0992d0f07c7e0edf4710ed02df0eb28c90e9c0cd0e9a1c80e360050e05400,
  0x13983d8135731d1352191134fbe1132a10f132a0ed13212a3130835512984af1287434123e4bc1235a0e12292161221323120ec1d12081e011f1a2b11b823e11a535d1180b8b115fb00115530610f0a4a10ccc40,
  0x166588b165fb7b16408a51633bce15c1c0d15c1b3a15c1a8415bf3ae15a1000156e2bc156d3561569a3c14fcbfa14f53d014e6c8514c48ee14b92e014aa20b1486888147b03a14551e71423be413db31413cd1f5,
  0x19409e318ef01518d481f18d10ff18ae2b618ab0c718ab0851882a6a18789ea1871303181590c17de9fc17cbaf917b497f172500f172500a16e716b16e022116d31d716bbb0716a2b65169c16e169aab3168a2ff,
  0x1b99b881b898861b898791b874061b8727d1b871b11b74c2e1b6cac31b69be51af1ada1adb26b1ab9b751a8a9c91a7c9811a7c9161a6910e1a572571a3f09a199f4a21999b04194e348194e1a8194d25b194d141,
  0x1dce28d1d98ab21d8516f1d850d41d5cc531d5b4561d3c08c1d3c06e1d39cc21d30c9b1d082541cc21f81caaa221ca63f91c8636b1c7dbf21c71af01c6bcb21c2418a1c241671be38b51be037f1bd0a281ba2a40,
  0x2057298205295a1fc799a1fc792c1f9d32c1f8b4681f86c721f689881f689691f1ba921f003581ef4b1e1e8bc8a1e6c8231e69bbe1e624911e61bf01e3b2a51e213351e17b411e17a741e0b9fd1dff0a11df1965,
  0x2276ae1226f8c2226f8a42257a56222a098222a05e222797722279532211bfc2204050220404c21ae0bc21ae0af21a4ad4219ac5e214840221481b021271a020e018520e00dc20d1a8a20ad4932066a0620583c6,
  0x254db0a253ea8924f88a824f888724d649524ae83024a949a24a717424a70e42494ba8245ec13245ea71245e9b923f39df23eaa65235b939234144122fbbfd22ed8c822cc34a22c2a1c22ab311228918f2289137,
  0x2883042286914228690e9284ab6027f72dc27e433727e407e27e406327d137127cf81827ae82a275c16d275c0cf26fe3d926f721326a3ab0267abb526142f425ea3e625bb23625a99d525953812590cb5255714d,
  0x2aeacac2acfcbb2ac71582ac70fd2aad9182aa94142aa63732a959942a959042a929d12a461d82a3907b2a2428729b8be729b0bf629aec0429aeb4c29aea802974b832938c6528f3c5f28e1ad328c9c1f2883056,
  0x2d870162d6a3a92d5da432d3989f2d398942d0d8bf2d0d8902d089d42ce7b642ce282f2cca4702cc78112cc78092c9981c2c969fa2c798142c4b3892c3abe92bad0ca2bad0692b934582b6daa12b678742b3fa31,
  0x3088bbf302317c2ff0a882fea88e2fc69862fc68e02faa3af2f7817b2f6d9402f6229d2f1eab92f101c62f0c1312f0c0f62ee7a592eb04202e9f88d2e9f86a2e89afe2e3fc872e193992e03c782dc51782dc50e5,
  0x3295224327bc8132670ea3266035325f89d322bafd32233bb31ca045319fc76317e2a23167ac63158a2d315202c314db4b31352c931321cb312486b312223231149b73110a01310a02e31088b731063a630d7ad8,
  0x3486394348044234769e234740ad3456357344db26344a84d34388603438808343435a33e42eb33df20233cc08f339ebed339baf633889d0336fc11336fa72336f9bb330f31b32fd05a32eb0c432b294b32b2910,
  0x3736930372031836fa00d36fa00b36f805836f804a36a3084364413b36440d036062a735eb10735dc91c35d3b8535cd3b2355212f35520f83533a0f3509a3334f8a9634d423a3498ad93495b3834959b63491a9f,
  0x3b993e03b8f9e63b643723b38bca3b2f0643b0ba093aefbdd3acf4663a8609c3a559bf39f482439e681939a60d8397747a392ca5a389619e3875c6138352ab381eb403816cb637be134379a43337503533736968,
  0x3ed4bd33e7a4263e799733e799543e72cb93e6d0be3e5c40c3e5c33d3e5c2853e572c73e4f1793e09b0d3dd3ac53dcea143d703fe3d6910d3d600653d45c353d409ec3ce93793cb58323c359c03bfc3323b9dbb3,
  0x418507d418505f4182a124174a934159906413689641189704101b1540e59cd403f2464037412403734240372753fde3963fc7a8e3fa142a3f572943f4cbc93f443923f40ad13f3b4573f26b803f240773f084ba,
  0x431e820431db294313aa0430903442e53e342deb2042d0a9942cc0a742cc08342ca9cc42b1be8425b4ab4255a52421881d4216a504214aef420f30b41fd94f41fd8df41f61bd41f331941e530541b12de419dca8,
  0x463a8f946199824619912460601e45d329a45d1b8445750bd4575072455e44a455532f44ea98c44e0b3c44e09b444e08b444e086144ba48844b182244adc98449e447448d3224433866442222943c32fa43bcc8b,
  0x490aa4948a69c348412cb480895f47b6b7047a33134796c79479533b47951b5478e05b47522ac47498ac47498684745c5d4722078471813846fac0146fab4f46fa14346fa12146ca0eb46c20ba464caba463c9f3,
  0x4c364b14c34a634c27cae4bc7ac14bbc1664bbc1324ba42ed4b653ba4b648a64b620cb4b6206d4b421f74b373164b1b4c04b0687f4b052f34a8b42f4a4d29b499828c4963b09495fca44956c234937b5b49342ce,
  0x4ede3124ed58674eba8814e8d4844e8329c4e6ea5c4e5c8374e3b45b4e34c944dcf1554dcf0fb4daea6d4d9ea474d90ba04d5dc444cf1b7a4ce6c9f4ce389e4ce38764ccf1ca4ca64744ca4bd14c803ec4c79497,
  0x50c508250c507a50b241850b227950b21aa5098a6250834a950710b2503d2ae501140f50009f64ffb3f44ff2a784ff29ab4fd38c64fd38894f863b14f8021d4f793524f1f19b4f1f12b4f1c9904f1c9364ef022f,
  0x53119ef53022c252d299552d295c52cb11552bf23f528ebb65263a485260429522c30e52131ed51f740a51bf3df51964925194b4951949a55191a51517703151748ef516d3465131ae7510f39c510cb2150f02ec,
  0x55ffb9855e7c7c55a712855669005540363552c4b754f8b8a54d84bd549ea905499a86549347b54573c5544fc3d544b83e544099754112d7540a23753f844d53e1b5e53d6a8253d317d53d31485380bf15339234,
  0x58099fb57fc1a357ed29557ac19657ac10257932be5789328575c18d5759802572e44857273ac571440757141ae5707ac456f937e56e885556aaa7056aa9ba569f870568e8da568ab8f566aa2556359c2560d07c,
  0x5adbab55aba8175aa59205a629b35a5045a5a492415a141ce59fd81b59dd93d59dd8d5595d8c1594ac03594ab4d58d99ac58d89f258c923858a9af858901d65883a07587d3b9583fb955827a185815baa58129eb,
  0x5ccf9835cb99ff5caf3615c911925c8c3cc5c5cb085c459de5c399cf5c190215c044175c0427a5c041a75bc02665b62c1b5b5fc7d5b5db7c5b4b2115b29b395b29a835b298595b282085b2523d5af21355adf933,
  0x5fb3a005fa91ad5fa23865f7280e5f4f97a5f4f91d5f293745ec74105ec73445ec72735ebf9115ea0c4e5e8facd5e3d4395e240935e0d46a5e06b275de38075d741935d7415e5d5e8285d4cb9f5d08c995ced080,
  0x62229146219ca3620b0cc61f7268618e0046155c09614eab4614591361458ec60d943060bfa3960b8c6060aab6c609a4be60952646063bde6062b3f604d4c46017aee600c8e7600a0a2600a0755ff42c85fe6397,
  0x657f8aa65673256531ab1653129e651cb8e64cf1d96449c5463d5c1c63b090a63aecc36398c366396c6e638a3ad6330210632ca20632c26c62f899f62b9ad062b84aa629cacc624a48e6248ca5622ba05622294c,
  0x67d482d67d1afb67a7455679c025679334767931a9678921b671914966eb3a766e6cb366db9a266ad20c666d3b866679c4665d0e3665c3c4663e1a166213a565f02e265e52cf65e220a65cc32465c42a465bfbd6,
  0x6a7a8f06a4546d6a05b2d69bcc5c69a9393698e2e5697714e6973b0f695cca76953a5369440b96944071692724269253d5690d1c168df01368cd3a268993c1685db6e683e040682a1da67fd36867f728b67f22bd,
  0x6d418466d2cc6b6cf5c4b6cea0b36cea05d6ccf1266ccf1036c8e8ae6c8c39b6c5421a6c264bf6bba2266b8b88a6b7cc0e6b61a4f6b549626b548f16b4d9db6b023336ab84156ab598b6ab58f56aafbeb6a7a963,
  0x6fdd9af6fdbadb6fc88976fc244f6fa892a6f923106f383d26f36c696f2b41e6eff3cf6ee83ab6ecd92e6eb40f36ead3da6e4139a6e081086dfc2f26de491b6de44ad6dcd4836d8a8d26d850fa6d46a776d41857,
  0x71f685271f684371eda2c71d517171c516171689d3714bb6a710f04e710f04470ef31c70d987370ca85370ca84770b6b0c7099b437099a6f705b46c703e90b703e8d670263d470162fc6fe82f76fddc086fdda7f,
  0x74bd4497450a447424c3f741598774158f47412b3073ffb8773f00e2739438c739038d73644827352c32732d8f272fa8d772bf2b772bb1dd72b924d72b0b6672a23c3728b3c07288c8c726829172022e971fd22e,
  0x75fa1f475e800175e495b75e492775df33675df09975df06275d09b875bab6275ac48f75649d275629517561c3b755caf17556ad5754d459754ca5575493f37529c86750382974f43bc74ccc2274c795774c78fe,
  0x7729c517722836770daaf7702c0b7702b3e770281276fe94676fe8e876e105c76cc91976cc8e176c435476c23d77683c2c7682a617676b5076721e876332047632c19762b150762b0db761e96a7610160760332e,
  0x799e1727991b78798309b796d0397952be27942164793449c792d47f79239e178bb1f9787c9fe787714a784003d781626e78161bc781611a78160dd7808c5277f63bd77c1ad277bec2b77acc4c77999597766281,
  0x7b9faa67b9e9567b96c507b7c8387b582607b4643a7b2b9097b2b8d17b22abf7b0aab87afa0337af34b87ab12e87a4742d79ef1f079d88bb79d889179d849079cd22379caabb79c8a2a79c7aea79c3a1979abc43,
  0x7d6eb177d6eaaa7d6848d7d53add7d432037d25a177d2336f7d203907d1c99d7d0d3777d0c35f7d041a47cfb03c7ceaa357c7bb317c74b767c724757c6f4377c60cb07c5627b7c3a1297c333dc7bcd4807ba6462,
  0x7fe41847fcb21f7fc8aa87f988417f8e32a7f8c8c07f5236d7f301237f301017f2f4a17f22ae37ecea677ec32767ec00037eb21ee7eb10d37e8e3c77e53a4e7e2493f7dafbea7d773ff
]

private def fiberData62 : List ℕ := [
  0x2214a6021c918020cacf01f589a01ec3ce01a816501a135d018eb01018e2650182ad501789eb015f2e8015ac580120a3e011b05c00f89dc00ea35300a188c00a186e007da570068a3c00554a3000f13b000f0d0,
  0x58b2160583822057fa0a057ba2205443fd054416e053b36f05199e204f1203049437e042eba704021de036f15f03542a103299d603251a002da88202da87a029b9d0028d050028d04c0271054027104b024d31f,
  0x75e309073f4c106fc03706e421906e041206e034206e027506c3bf2069a8650696988069696906944b10690bda06648ea060017806000e505fab7f05f831a05f305b05d788a05d3c1705d3a7a05d39a705a410e,
  0x9e132c09d830d09d7ca409ca3a109b40ca09b406909863c60941362093339b0931359092a3950915b3509150fc090dc8908df89908df86208644930839800080e38207eb2bc07cd9ce07c9197079fa78079f9ab,
  0xbe736c0bda4b80bd640e0bd624d0bbfaa60badbe80b8ba4f0b85ca10b78a1a0b512770b3c3df0b289950b2895c0b11aad0aeea900aeda890ae31fd0ad0ca90a8422d0a38c630a2e25b0a2b21f0a162c50a13ad7,
  0xe2ca350e27add0e092f70dec4610dba3880d573a40d230300d1f10d0cecac90ce92b10cd73f50ccb93d0ccb8d50cc6ada0cbdb470cbd9a90c853960c794440c684af0c5ebe60c493380c491b60c420250bf72be,
  0x10b991010af2e410aca2110903a5106fbd81019c9c0fa34ad0fa0bf40f86c310f5d2970f4ea420f36b220f302de0f2918f0f291370f2128c0f092670ee895b0ee89270ee3af50e99c7e0e8d03d0e7114c0e71114,
  0x138a8ef12ed8cd12e626012971f5128bb691284aa312753b5123f2af1238a941235375122d020122c962122c8f1122606b11bd80711b8a86119c8401166976116691e1162198112dae610e8cb710dd32410b994b,
  0x1575a53154900f154900a153518015341b2152e8661526b2d14f699c14c680c14a309314a212a149e19114981e8145e172144242f1434a12141db79140586f14043fb13f734b13f0b0213df92e13c117f13a28d7,
  0x181b46717eb89617df10917df0d117b3012174226a17313311723af317142db16e505616e504216d890016a587b165c134163aac316378ae162c482161b11a161b0dd160ca3815d99ff15c781615be11515b7b23,
  0x1b9946d1b7fb051b40b931ab8bbe1a7f3411a7f2741a72c911a67a8f1a3ac5b1a391771a391531a00ba219cb3f919b9b3219861c1196f9fc19038b618ef2e718cc469187dc78187da55185500218532a9183026b,
  0x1f2ea881e931f61e85b121e82c971e169751e0bb831e0bb131e0a4541dacb511d7609d1d6f3f31d4b0bc1d4b0af1d131f01cfacbf1cddb6d1cceb9c1c8fc261c748be1c6c9811c6c9161c408c41bcb8811bc1928,
  0x219142d218046a215b8cb215b86d214ba20212eafb2125a5e211a44520fbc7b20df40720df1ae20c444b20b143d207dbb1205a39420528212001c3c1ffc30f1ff389e1ff38761fe91d81fa2bed1f89cae1f483e5,
  0x23df08723db4bc23d648f23c23162372a98236d1b32365b3023498862349879230208022eb41322eb27122eb1b922ca8c122544b5224c9f32249077222b031221887e221886321fd19321fd15e21bfb8921a5ba0,
  0x2642a852610098261005e260132b25ed48c25df96025c8b8e25bac2a25859d32579b9925049e425030bd250307224de19a24de12c24ac3cf249812d248527b245d22c24191d42407c09240633c24061b423df0a8,
  0x282a0a528152bd27f998627f98e027dcad627d71c827cfa5827c9b5727bebd227ab82a27a78f927989be2795ae12760a01275dbb8270d3f12707c9f26d101e26c0a6c26be0ff26bd2eb26542412642c0c2642b3d,
  0x2a36ab72a351f22a32b842a01a3929f4c7229ca47429811902981136297c8f32968acb294a1bf290649a28b72c028af81d28ad35a28accc22895a3628922e9287d43a2867a452860826285b87028381472838122,
  0x2cae9732cae9542c8719f2be58842be3af02bc800e2bb3b732ba7c192ba1a4e2b8982d2b6caba2b562482b4d9742b4d8e42b46a4a2b22c3e2b1f3602b1f2372b0fab52acb1ee2a5829d2a4aac12a409512a403eb,
  0x2f8c2d82f880aa2f762812f5822b2f3f8592f273112ef91c32ef8c5d2ed51842eb79db2e5cba82e522762dff97e2dff9442dfc1d92df9a0c2dea2442de61572de60fe2dab8da2d858172d5c9422d5c8e92cf2c32,
  0x3139aa030f68c330f68a030ec37230de82b30d08b230c61a430afb0630a529c3099213308f449308e155308e0fb308c94d30718b830718b0305b414301d1e3300980430088102fc53c82fc11d12fbe11c2f9f15a,
  0x337d37d33413cc3339295332344a331b0133313be0331120832cebfe32434a8322b41531f21fa31ed4b231ea02431e2ab231d2bc231ce0e331c42d131bca173199b4831999a8318dcc0316248e315d0bf315d090,
  0x352f126352f10335063d734ca94334ca92134bfb0734adb33348f229347caf934703aa345c3003459b7c34584483450bb4345001a343588e33ffc0633ffa7d33ff9b133f69d233d0a2533c840133c834f337e9c9,
  0x37c5a24377b39137518ba3728cb436e649536b83ab36b683c36a248836733e4365225c3640499361bbcd361597b35e8a0635d0ca735cf40035b3c7c359e0d335799a13565a523565a11355636b354e3e1353d3d0,
  0x3a2fc7d3a232df3a22abb3a169ca3a0713c39e59c239aaa6139831cb395909f395909439533873951ae23914bac390734a38fe3ec38df84538d9bc938c0bca389f4943896b2037e2aef37e100137d91fe37cf09b,
  0x3d009233d009013cfbb1e3cf0b5f3c9148d3c889793c5faf63c301a33c23b453c1128a3bf4bf73bab42b3b7c41c3b6e98a3b6e9673b6c0513b6739a3b4c8293b12b7b3b00bb73aca8333ac78783abf20b3a3244d,
  0x3fff2fe3fe12b03fc082f3fbaae03fba3783f9e01f3f8da2f3f668de3efc15d3efc1253eb825a3e962153e619e13e582303e474623e42a0d3e36b343e328033dacbb03d733193d68aa73d4e2513d4d4ab3d1f2f1,
  0x434a0ab434a06c4320a66430536742ad90b42ad8d642ac8184290bdd4288a914217aae41fc01441b386741919454176afc412c1bd40d241e40b995640aab4940aa9a540968a64078039407604e407604440262f4,
  0x45b348545909c0455524c452ca0e4520b9d44f4aee44d3cc444bb96c448f966448f932447e8d24473481446b38b445a9fb4441bc04430b3b44309b543e8cac43c792f43c78f843ab35b437f958437f8fd435a3a9,
  0x48639594845acc48263c448183ba480ca3447fd17c47c6a4b47b494647b48e8477403a4751b04474bb814748c6f473132e4687c754684b86462307f461c434460d924460d90545ed99445ed90445d644245cdbd9,
  0x4aa58df4a9b0a34a9b0954a55c114a55a724a559bb4a4ac304a49c834a442004a27bff4a17a054a059634a058f049ea8cc49e3a2a4990a32494d308493084f4930848492921c48ec11948ec0e148bd2d94894c29,
  0x4ca842c4c8b9d74c6e33f4c690d94c520534c520474c4b2474c4008b4ba3bbb4b984234b9813a4b8d4b94b8ca964b8ac204b85a044b814594b5a4284b542634b511f84af92dc4ada01c4ac28ac4ac28684aa594f,
  0x4ee62934ec32184ea12a44e630b14e459134e458ec4e3325d4e1ccbb4e12bea4e11c644dfa2b34df63284dd83d44dc81b74db6c044db6b4c4db6a804d8d9f14d639e04d403504d339cd4d0135e4ce7a284caac35,
  0x50d31df50cbb6150c441850c427950c41aa50b9819503c368503885a500190c4ffb4104ffb3444ffb2734fe34374fdd2024fd990f4fd98ed4fd42c64fb0c664fa9baf4f903ad4f5e9354f250744f1cabf4f190b5,
  0x537b44c5353961533d29a532aa5952ed02352ddc4e52dc8a752dc88352d099e52b8317529f40d529f33a529f284529b2c252871ad5264a9f520930c51e7b7a51c0a49517a041512304d5113b0a510f09750dec41,
  0x55c29c455ab41d55a38c655a38895550b1c5524473550e1e654d1a1454c138f54953bc548808d548806a547f968547f9305477c53544baca541247953f43c753f08c053eb43653bc35653aa138539221b5388c7a,
  0x57c227f57c21af57b783b57b5ba657a1452574c16f574c0d4572fbfc56e9a0756d42f256bb0155688c055688b4e5688a7e567e28d565ec705641bf65641b9256314b655fea6955fd43955ec98255ec91255e1326,
  0x5b150db5b0db585af6c1b5ab29715a942505a893d15a683b95a4f9645a3881b5a1e0325a11a2e59fe2f8597cc40594825459390735926a2758b53bf58abc335876484584c835584618c58460065834a0f57c2408,
  0x5e003215df10d85dbe3375dba8495db598e5da02d35d57c3f5d442825d0c07d5d0c05f5cfeab85cda9925cbf14a5c9abb25c8b3d65c65a3d5c4a1c65bff9b85bbe2a85b83bbd5b739855b738dc5b2ebd35b15150,
  0x603626d600cb39600ca835ffc8085ff28e75fc24685f9f31d5f7840f5f639ec5f4a9965f4a9025f4a0275f3488f5f2e9835f059ac5ee62ec5ec03185ebe3dc5eaf2875e9f0645e75cb35e231705e1487c5e08b90,
  0x63c70606399a9263923e96386ca2637f425635c19963342ed632daa2630d0f26301b4062b948062b2424624e4866245b7761c9a406164b436164a6f615b30b6126bcb60fa91f60ed477609c1ef6076129604b325,
  0x65b0ca5659b385658bc38655ebae651510764efc5764ec03f6486108648423164682d26460058646004a64518ad64228bb642289164068eb63ed8b963ed87163dc2ab63ce85563ccc0263cc9b063c99d563c89ea,
  0x67c2ad0677c931677c8f6675db6a675c89267568b76749b15671f30e671b93f670f2e367052ff66ef3c566eeab666d736566d583666d4c5166c4c6066b548a669f139666d29b66118c565f7c2165cf96b65b7b9f,
  0x699f4ba6948857694884669154506912bde690d011690d00968ea2c768dd8b468dd86168a9b6468991cf689839e688bafd688abc3688849b6868be3685baaa683cc9868379e56834ba367fb46567f7b9867cf8ce,
  0x6cecc5e6cd8c226c9336e6c471dd6c43bfa6c1fc876c141406c098c96be53556bcea236ba79496b6ecc36b6b9f46b398fa6b38bb66b1f0346b0e8ee6b06c3b6af31c76accc6c6a6dbee6a0234669be33669b799d,
  0x7077256705598d6fea10a6fbc4bd6f9eb636f8fc466f7a26e6f7a1bc6f4419b6f4412b6f2c1116ef63f86ee5c5a6e9a2ea6e6ac9e6e0b1ed6e054b06debc566dd29896dd28f76d97a1d6d74ace6d5b25f6cf0ab9,
  0x735a0cf7359a997348ab472dfa3f724bc0a720c1e771f537471b7c2e71ab98771ab8f471773b371649da7159b297156c8b713283e712ab547111a1e710731070f328e70da91b70d1ae570cfc4370a991770989c5,
  0x7596447756e2267567906754017d7540148752aa09752a14e751a9207512852751284375088c275088a474e688874e2303745698b74568f5744b327743c403743c34d741fb52740e9f774053ef73622a5735a16d,
  0x787ab1478758a2787587578461e97752a7077529ba772b13e771815276e20e276d6b8c768d26276801cc7671b1b765338d760829e75fd45f75e626875d382e75bda3b75b623a75a4b97759b0e675980c77598085,
  0x7af90287a912ac7a883e77a1c38a7a10c717a013e279fb49d79dbb7679bcc7f799cafa794fc0b794fb3e794b2cd791189c78ec9f978e6c5578dca4678cb4aa78c7ac878b8c6e78b041f78924277890941787f4a0,
  0x7ca0c967c9d3c17c6897a7c6891d7c6416a7c1a2d47c18b707bfe2437beccbe7be68387bcf0c87bcd0b37bcd05d7bb20057ba4b667b951337b8a28b7b740a17b684907b6080d7b6080b7b394927b1fb2a7b08264,
  0x7fb8c5c7f9c4167f9c1a67f6ab5c7f63c6b7f1ec1a7ea72337ea68a97e571a27e523d57e262107e153db7e13b807e0d3717e0c4767df832f7d4427c7d3b44f7d32bf07cef82c7cedac4
]

private def fiberData63 : List ℕ := [
  0x20f8f001f139c01e4a7c01838b801838b00182139017b4a4016621301592f4015521b014b3c701181f7011493400c10a600982a800948a50068ac7005faa500540530054047003c1c600143eb000c0390003b07,
  0x3ef38003c33ed03a345c038f17c037932f037396b036f8ca036f869034c2a703261c9031e80f031e80a030b988030b96902f128902e826402e385802e384a02dc4b302cdb920266bae02241ed02210da020f963,
  0x6b19fb06a915b06a91270695b9b067719b067712b061e45e061cbf30610bb3060311805d740205d71b00541b45054030505259eb050aac404f647a0494350048c4a304611c1044dbfe0420b810408b5903fba0b,
  0x8be1ac08a636c08a4a35089c1e20857c370855a040824397080100e07e3bc207dc23107b98ba079ea4f079d018078e06707791200727ab0071732706e541106e527206e51bb06bf0cb06bf06d06bc18706bc0f4,
  0xb2a86c0b25c470ae9b750ad18c80ac04150abc9410a8f0d30a7d4120a7d3420a7d2750a784ba0a6ec340a4a82a0a31b2e09f02d209de93809c63a2099800c098e836098940d098933a0989284095a9d9094b99e,
  0xd0200b0cf024c0cf014f0cf00df0ce98810ce109f0ce10940cb63b90cad1a10c9fc000c7092f0c708f80c64b2d0c5e81d0c460820c4607a0c2aba60bed9d40b9a0bc0b9a0af0b6798b0b678f50b651710b2a8ab,
  0xef2ca50eea4c20eca9a30eca97e0eca9440eaec940eab1760eab11e0e83c2b0e312d70e260ce0e041610dfaaec0ddd8640dc91620dc90f10d8f0400d8c2e20d7ebbc0d7a41c0d76c450d6d9dc0d38a050d0200d,
  0x123928d1219c2c11ee291119647b1158238111c946111c8e81116873110a09d10ecbd810e899710e03ea109a08e108f3b61087c8b10449640ffe2a00ffdb480ffd9a80fc2ad30f8c8550f473030f41a140f23207,
  0x149701c148dbcf147637d143a2f0142b29d142a9401420aee13c52ea133f09713238e71322a5c1319be812fe04512ee04912daa4d12c0afe12b225512a4c69128839f126729712523d31247224123e2f8123e248,
  0x18b2aab18638d8185db7817bf85417bf84b177882d176327017631ba173bbcd1707c6117051d216f38ae16e52bf16d431116b8a4e168e0c916803ec1639b0c1632ab315f522e15df0a815df0871594c9e151b357,
  0x1b4f3da1aff9ff1afe9da1ad5a361ad2cb21ac54251a7526d1a5abfa1a49c9a1a2a9681a2a9301a26c9f1a253081a203721a1a4311a1547419e534019dda9f19c2a1919bcb82199900319662af195e38d191ab90,
  0x1e6204e1e620441e4fbe91df0acb1da13e01d832fb1d77b121cf688a1ce297f1cd80021cc5c481ca18ff1c8d3fc1c5f87c1c5c1941c5c1041c3f0bd1c3f0721c0e0b11c04bf11bb84c01bb19f51ba73f51b7c31b,
  0x20ba846209f9f3209f2d5207b36b204a16e204008c204006e202228e20124a720051ee1fe3b1c1f994761f93ba71f6da091f26a2f1f164a11eed1ca1eecbe61ea81e91e9e9d71e89b8f1e83bd01e830d21e7ec33,
  0x241c3dc2407a0323ec172237b278237b1ab233541f22ed9ad2295cb7226aab7226528f2265007220633621a8bc32162b2b214b304212fc17212fa7a212f9a7211937421152c9210446a20d311520bc3f720ba857,
  0x266543926509802623499260f49d25c5bbb2585c3525824b5257ebcb257b473253129e252fa252502b9924ee03024c4c4424b6b3824b69b624ad97824ad8e524a9ba8248c25d248b9e72485a3924793132441001,
  0x2876c6e286eb96286dbc82863a302851a3f284981a283b2b62816816281644928028ee27d2bce27d1ab527bcc7727b2c3b2788c682751a872733c67271eb3b271e9b526e2cb426c610f26c60ed269a9b7267e3b2,
  0x29d8c8629cf86f29bd44a29bca8129b70ef29b698c29b196f29b18d4299591b29933b5297e35a29402cc29343a9292718629270e02917475291339429023c428d3c0828d3a7f28d39af28c53d628b91112884804,
  0x2b9a3352b4991a2b498dd2b44c6f2b3b30b2b2d15d2b2d1252b0d1c02aea9d02ac90c62ac90892abca2b2a8d1e12a86c262a84a862a7532c2a6194c2a619142a489ea2a390202a38c932a26bab2a0040a29de2ad,
  0x2db42342da9c792d9c1982d91a182d750342d404ae2d3c13e2d302452cdab692cc925f2cb99262cb99032ca74a22c988d72c8bb222c46bfd2c3e9732c3e9542c102412bc54182bc52792bc51aa2bbe3342bae316,
  0x3007b212fe38bf2fe38902fe18e32fa9b772fa1ab82f8307e2f830632f7dc832f6cb732f663bf2f409962f409022ee2b152edf2e62ec743e2ec29892ec28f72e718132e504c32e20b012e04a5a2df22bd2dc2cab,
  0x329ccb83225070321b8a132089db3203c6331fb20d31e6b1f31beb5c31b2c233188c1e318101e317fc463178c1d315901531212a13115c4c310529530f5afd30d9aca308bc8e30721793030917301292a300bac2,
  0x351238534e420a34d6ad8346ba2834429f9343838c34090e233ea3f033cac7833c63c6338fb173361908335096633509323336924333690533310563331042332ab103325bd933171cb3308b7032f730232d214e,
  0x37f52e837f1c0537f1b4e37f1a7e37adba3378c42a373fb53372633937262833719b79370bb3336e9b3136d8b2a36d2c0f36d1c0136d1b4f36993613694294366108f35cdc9035c533f359dae33544ba13541975,
  0x3b09a203b068b43b068613af18783aaecb63aaba2c3a624b13a2aa623a241603a1fa0f3a1b1b23a1192e3a072523a0399139eabdb39d32a339bac82394c44e39383df3927aa238eeb1d38cfb5b3889ae538191b8,
  0x3da51163d962b93d852493ce39583ce38fd3ccfc983c8e3aa3c5c8eb3c32bfb3c3089e3c308763c1d93c3c1390e3c02c9b3bf70103bf33523bcbc953bab9df3b7f1e43b6e1e53b628b93b628713b551c73b44a15,
  0x3f403543f2d0983f2d05e3f1fada3f0dbde3ee04663ecc37a3e93a983e938cd3e8d2513e7f4c13e1ebc03e029283dfca063dec43d3deb0863deb0793ddd2d93ddb87d3ddb85f3dd296a3dab0603da79293da5181,
  0x41e803d41b72a641b21bf41602d1414fca6410f3ca4100a0c40f934340f926f40db24b40b709940b7062409a87f409910a40758c240758a4402811940280e140053983fd73263fcd9f83f75c573f508503f5084c,
  0x442f43644168f944080c043d9acf43d545f43cdb4143cda7443a788043a42fa439cb7f437328a435f15143510234319b6d4312037430c29b43091e042e2b4642d531842b5458427ba924272993427295e4270222,
  0x476a81b476780547624ac471336e46e182b46c221c467d143467d121462a26b45c7b86455badf454ec704541c0745419ae4524a96450395545038fb44f738a44b33dd44ac9fe448909b44709a2443f98a443f967,
  0x4a1d26a4a1d04d4a0293549ffbb149fd18349de95949b019a49b012c498ab06495a3d749532f74949022493f1be493e3a4490895049088db48de3b4483fa9c4821bf6481d46b47b9812479f261479b48f479aad4,
  0x4c5e9494c4eae44c2c8414c0b42d4bea9d54b9d8f24b7b8a24b7b8754b5a23b4b5288b4b2945d4b18a7b4af7c104af7b444af7a734aea3284ac9c044ac9b4c4ac9a804a9719f4a93adc4a8c2424a872ac4a79824,
  0x4e392174e32c094e311844e261994e013634df786b4ddc1a44db62aa4d830284d6f2f54d264964d183f24cfa9d64cf1c9c4cd995a4cd93d24cc085a4ca6aa44c992404c98c424c8c82f4c80ca94c7d8c74c7d885,
  0x50ccc4350c225e50bcc5950b0254509810c502e131502e0f65019a214ff51d34fe84ad4fa6ae04f771e64f48c1a4f482324f4487b4f2ec544f19c7e4eb44204ea08ad4e908c34e908a04e7910b4e790d64e659b3,
  0x5344c3253390e653283c5531848852bd9e852a50b55273a125263464524e9cf522d02e5202a5951f036a51de16d51de0cf51ae462517d290516d1565164a235163977516395351544535148a66510d123510d101,
  0x563e3ef561bb1e560b4385569ae95560c8c555e17a555e11d5542b515523c4d55078ea54b1b60547f9fa546e107545ec41544f332544a15253c40be53c093a53a799d539c9d8539699c537928c5351c1653519a6,
  0x580aac057f79ec57f109c57c30a357c309557ae85c5787a655776a1f576b092576a28257593f85724947572492257231c856f219256eb1dd56d540e56b8c2256a291f5695af6567b25756608b7564932456442c8,
  0x59dcbe759c5c3059b91e359b6c91599488d599486a598010d597518559750dc5972250596c831595c0de594fc85593828b5925395591a2db590c32358f195758f18fe58ebaff58cb8b65896c8a582242e5810484,
  0x5de82bc5dd2a4a5d9b3e25d882a95d7b1d15d67c805d65cc45d0047f5cd994d5c961a05c7ac1b5c792605c398cc5c2e8885ba2b305b8d2565b631fd5afcb625ae21455ab78745ab1ca85a9483b5a539ce5a3c92d,
  0x605bb64603b852603b8436036a02602942f601b43f600734960071a55fee8255fde2995fdc4a05fa783c5f5f1de5f4b9cc5f1c1095f1c0d15f108f35edcb835ebfb875eab2ef5ea7a885ea3b8b5e663665e2abc9,
  0x632221d62ef1f462e6a2d624726c623b2ce622dc5261f6be461a3c876180ad661599f1614421e613b011613b00960c73b860c3b4760c39a9608cb0d6077833607311c60663cc606444b60611906061136605f489,
  0x65a5cb96580429657c3d16578b5f655e37b6554300654d3586523be365142b264c3c1964ad267646f3ff645ea5b644e2f9643935563e683563dac4f63da30a63d504f63d5048639e14b639e110632b4716328b5d,
  0x68442c6683636568108b3681085d680894268088e9677fab46752b6f674d8ac674d868671629367008aa66f406566e920166d034b66bb83866bb2586676b9e664a826663717066353886622caa66069c265df451,
  0x6be4abe6bd72f26bd314a6bc2caf6b9697b6b6a1ef6b64bbd6b634506b2b89a6abdcbb6ab5bbe6aaf3846a68b096a138c569cf2dd69bcb7169a0c14698f808698f32568ec83268e1b2068b99cd689746d6895866,
  0x6e7103f6e67a106e2fb936e203196dfbc566de04406daa8276da61826da61126d700a76d700836d5145b6d50a6e6d509bc6d363af6cf6b4a6cea2f36cb19f26c923ba6c672436c581136c580ec6c4518e6c27b37,
  0x6fb8ade6fb58146fabc246fa9aba6f9e1c36f8c17d6f8c1486f862eb6f8245a6f80c816f458196f3a22a6f380596f2198f6f219376f13cbf6f12b0e6f06ba56ef2b296ecfb7e6e8c0296e78a1a6e74b1a6e71133,
  0x71ccba071bb40371bb34d71a689671998bb7199891719793d71978d5716437c7156a0e713146c71299067127bee70fa98d70de16570da2ae70b333c70b31b47046acd70390b2703213f6fe62d06fc0c726fc0a44,
  0x750630f74fdc2874e839d74bb8fa74b32e7747dbc17459a6874278c1741247c73c9cbe73701bd735bcb07307a4672f4a2672e5a1672b723d72a800072a63f47270b76726dc7d7261ab171f443a71ed09371e9b8e,
  0x77d4bad77b8233779e35e772f2c17700cbc76f0b6876ea9fc769e1c576959c47694cbd767da63765a8067659413765927176591b9764823a763db9a76141f6760c01f75f80d975e943c755a03e7547817751a3ac,
  0x7b2ba3c7b272697ae04557adb1f07acc02c7ac82117a793567a2327679ec3e579e98c479b505179473d4792a021791ac06791aa7d791a9b17905ac378db96c78b1ae178abbb07898bb7788513b78850d0783e29a,
  0x7e982f17e922297e5003a7dca0a97d903f97d8b40b7d8b33e7d70bd57d3bc657d3b15f7d2b48d7cd0b147cba3917c7dc927c3fa3e7c3d2537c059007bf82007bc32377bb40847b6bc217b580fc7b501957b5015c,
  0x7ffbaed7ff2ac57fcab897fbaa777fb6a277f9e1747f9e0e47f9685b7f90a087f8cafc7f834277f780777f72a477f57c607f4db677f4dabb7eea40c7eea33d7eea2857eb6c977eb0be1
]

private def fiberData64 : List ℕ := [
  0x27f9710264b3701cbbd701c324501a99f9017098f0170937014b10e012e3b4010036700d0c2000c7c0700c79ae00be8ad0095911008f066008210b00820d60071b840065b30004c487002faed00271d50000ac2,
  0x4b744404ac9e5049c49304921a4047281c046223e04351dc04052ab03f831e03e8ab903e72fb03cd311039ec5b03770a80377087034022e03231d9031b8d302f24a902cb02402b839002a7a4b02a79ea02a79cd,
  0x6c499806adc680689a18066aab0065b9fa064b4a6063623d061e19b061e12b061a10605e881205b3302058804f0588048058331f055e16d055e0cf055482f053944e051a01d04e9a6d04d53d004be23b04ba45d,
  0xa930910a739240a7390509f82b209b8c73099c187099c0f40995a5d0945860093ec48093e48e093c3ae0919816090fa96090b46a088910008804420816205077533807751b607002d206ffc3906dc00f06dc00a,
  0xdac3ce0d941330d563e80d4e1560ce48c50ce02140cd729e0cb7bed0c9d1c90c9d03f0c9ca370c59b6d0c419cb0c3817e0c381440c37ae10c232be0bf331d0bb801f0b59a3a0b3c36f0b33b8a0b1b2e70a930bb,
  0x1087bff107a93e105cabd103a37710222331021bd1100bab30ff81410fd426a0fca4380fb9aec0fb94210f8bc280f3622f0f2ec770f18a8c0ee0ca10ed18560ed18420e882080e19bea0de70a90dcb9950dcb95c,
  0x122ca281229a89121bb4a120a14511f02ad11ef82511d22b411c626e11c61bc11c199c11b30cc11ac8b411ac86111ab39a119ab39119aa8311983c411842c0116d18b116d0f5113e022113a39e10eaadb109a357,
  0x14bb8c8148433c14841b4147427c14702e8146715a14508ff14294a21427940141607413b81fb13993dd139925f138330f13151f1130ca3912d3c7d12d1161129629d129036412889ed1261b97125403b1245381,
  0x1894c0218949b0188c291187e9991874386186dbf51824bb8181d4741816bd617ffa2417a520d178591f1751c99174f0f21730af716ee37316c594c16c5914166335a160403215e0a13156a393151906715009e7,
  0x1bd9aee1bcc8d71bca87b1bc0a5c1b8d1e81b41c051b41b4e1b41a7e1b2d1ce1b1e1fd1a99a521a7ebd51a7d38719f9b8519ccadf19c0aa119b83291981b0c197dbfd1914ca818e5aa718db1c018c597218a1c34,
  0x1de23591dc2c971dab3c11da0b661d982f51d0e88f1d0cbf21cd20501cd204c1ccecbb1cc73eb1cad8361c9b8d81c704331c5590c1c501311c500f61c40a3f1c300961c09b171c00abb1c003b71be594b1be5910,
  0x202316020220d21fe39281fd24aa1f939231f939011f929c71f75cbf1f2843b1ede4a41ed292d1ec63e61e7b8351e753951e54bac1e3bc4d1e2b91a1e2b8dd1e14a351e06c131e06a711e069b91df9b1a1df7a56,
  0x225b90f225b8ed2231c9e2215c0c2215b3d2215a852213aa821ff98521ff8dc21fe0a121fa18d21ed2b521eb80d21eb80b21dd0f92189b352173b7e214f951212a1ca20afc0e2080abf2068cba20488782027170,
  0x240f425240f196240f10223fa25023e82f023ca10923ca0d123b0c2d239aa9923998a22399875235087d235085f23320a32332095232cc12232cb42232ca752314b2322f529b22e4bf322dd93422ae8b1227c212,
  0x26c13a726ad1fe268426b25fb2ba25d136325ca88625ca87925c730e25a098c2578bfc25551f425373692526bc9250095d250092524fa87724dc94724dc92224d240b24d233e24ac37f2437a09242b9ee240f454,
  0x2887a932881a1a287a3ca286d8b8286d8b0286388d286386a285c41e284c84d283aa0f2818a9a280cb5827f482827e348c27d38ae27cdb9d278e0012786180277cb00276ea1b2753b54271fb4b271bacc26fd4b1,
  0x2b8aad82b3f8922aa9b6e2a97be02a7bc232a79b312a631e02a4eb712a4b00e2a371772a371532a0891c2a023d329d7cb029ce3be29c58b329c585d29ac16829ac13029a73622987c7c28f5a4428ee2d528aac1b,
  0x2d012c72cf607c2cd50372cc0bab2cbac6f2caf4952c994082c9927f2c991af2c8288c2c8286e2c542782c541ab2c5042c2c3630d2c32bcb2c0a3e72c07b7a2bdfcc22bdc9592bd3c672b924062b9227d2b921b1,
  0x2f679fc2f5f2642f520132f290bc2f290af2efec942efc1cc2eec2c32ede8c12ea03d42e663b12e6002b2e48c532dfb2a32dec9c52d973432d9726f2d86bc52d7187f2d5fb282d410642d273982d203e52d19ba1,
  0x31bf9e131a316531780883164aa9316028731580b6312bb26311a0de31021e930f1a3230eaa4130bd47930b314f30b30df3091a8f307b963307b8f0306fae23043aa43039a2c30232b63010af4300296b2fd0c31,
  0x33d1c6d33bb3e1339a1df338e83a33808ab338086c3369a07336283e3354bf4332d394331f8153302c5932bf41832bf27932bf1aa329b806328ca0332848fc32821b83271b1032700043244ac5322d44f321d356,
  0x36e018436c33c736c1c4136bd2fe367a829367181836643e23653a9f3652470361f3783612b96360b38b3567355350a45034fb30834f825334d341734d327a34d31a734690103452c5f343147f34128ef33d62e5,
  0x38aa089389e93c38938b2388536c386f915382d8e3382a13b382a0d0381c899381c862381491737fb18837fb16937cc98337a004e37a0044379c45637958f337783da37629d237543fb374f226373b3703714b09,
  0x3baac803b8b16c3b4a9583b4a8fd3b33aae3b1b18a3b1b1673adeb523aa29263aa29033a65af83a5a94d3a2b0733a1d03039e8acd39dd20b39a624239549ec394f8003942a433904b5d38c3cae38acb0338aa0c6,
  0x3eac4813e9ac883e734833e50ab73e2b3bc3dff3223da135b3d7b8073d5c1e63d5aaff3d2dc303d0a4603d0842e3ce89923ce62903ccf4b23cca9503cca8db3c4e02a3bf347b3be728d3be63833bcdb883bb2a19,
  0x408f347408f1a9407c0aa402384540163803fe43493fe41a53fadca73fab0ce3fa31be3f88ae93f7baea3f55acb3f3b37b3f253683f1d1573f1d0fe3f0119a3f0112c3eee8493ee8a673ecb2ef3eb00d93eacace,
  0x42ff86d42fd2a542e20274289b124286cbd42850ba425540d425533a42552844250a5a424108b423c0bf423c09041dd26241bc1b741a8a36418f15f418d1c2412f25840fe10d40cec7a40ca40040bd14a40b2324,
  0x4590ba2458198145819164552c5144d6005447197444718e4446eadc446e89f446e8944456320443cb1b440abaf4407b6143dec3d43a1a17439b46c4377c71435a3a0435922343541d1434eba4431abc342ff8cb,
  0x47ee9f047e684047d8b1347bdbf847b29a247ab2d0479f4894795306476e2884757aeb474542947179e346f032a46c3c15469e01e468d36a465cb7c46208fa4601b1645ffc5e45f437245cb22b45b6aa245a1ac6,
  0x4aab88e4aa844b4aa1a024a8e9434a8e9214a809de4a6fc574a5bbcd4a533cf4a5008a4a1cc7249a205b497340f4971a8e48eeb0748cfa1648cd93948b628a48a0c9148a03d2485c2204832a4c480cb5c4804350,
  0x4d390334d0f01a4d023c24cf01134cf00ec4cde4624cd79c64cbb1bd4c84bb64c66c094c458144c1f2344bf637d4be841a4be79c44bd832b4bd54144b7f8ac4b7f8684b30a9c4b172254b03baa4af03534adc32e,
  0x4f041464f040e84f009384ec01354ea59d64e982c14e951184e5ba484e590514e589a14e57b254e4b9e24e373e94e1e8c44df5ca04de502c4dc63d94dbcbb24db39f74db32f14d7b3514d732f34d57b744d488e7,
  0x510ca0150ddba650d6a4f50d53df50b39915080ae0506324e505fcb3505e3bf504d882504d87a50111f250051d34fc8abc4fbd0584fbd04a4f910654f8c43f4f4b0c74f4b0854f2013f4f1e13d4f1e0d54f1cafd,
  0x53ec4865371c035371b4d530727053071ba52f21da52dd3f952db97952d341152d327252d31bb52b720e52b11f3525c19e520616252060f151f8ad151a24845169a115152464514645c512c093510d0b9510d071,
  0x55c39a655b047e55809bf554c3345533c90552f4325519cbc55142cf54eaa9854e1b9f54d68a554d03ec54c6b1c54be49b54b60b754b411b54ab0da54864615485a40546dba354682f25449a21543f8815410a31,
  0x588d449586cb3258620205824a54581caa657d59d857a24985773426575329556fe83956ad379569332c56543655651458563035e562fa68561fa22561d41c55f228255f214255f20e955e099d55ce21e55c3c16,
  0x5a91c2f5a588575a588465a298215a1e44c5a0b4c15a09a8159f521559d105259d104359babdb59a199359a195e596ab215952cb45946cb65944452593106b591209758f1b0458c2c1f58a719058a713658979cf,
  0x5d86ad95d80bdc5d672605d448235ce2a595cc99525cc39f85c5a38e5c1e1a35bfcc245be618e5be419f5bdfad65b6cc855b671e45b1f8315b1b8e65afec695af7ad75af28bd5af28725adf09e5adf0765ab7caf,
  0x6189b766171bde614da0a6149a1c613dade6137c9c613749a612b44060f73d860d79f6604d24d604927b602e3405fd5c8f5fd0ac45f83a295f6944a5f438e25f3dc435f0b02e5ed39d75e98b605e7ebad5db02fc,
  0x648038f647c2e46432ae363e9c6663cb1db634e811634e80963412da633fb466317929631425e62e0bbd62df39c62be39962a240162a234f624f81b6230bee621b12a62021c861e131461b71d461953416195274,
  0x670421d66d425766c82b166b989a66b6be466a718666a70e066938036682b82667d0806663333664205366420476633a4a65ed37565b2019655196a650e3b364f5be364da96464d19ac64b13fe649f46b649d2ca,
  0x69cd97f699ea0469940386982455696917b6901994690190468f78ea68f512068e431868dcb8c68c135f68a003c6890bb5688dc63688db1568664b76862238683cac8683c97c683814e682e4a36802cab67a7482,
  0x6c5c9896c5c8f76c2a0cd6c08c656bef9086be62106bdd4356bd70086b6ab276b282fa6aff09c6abfaf96aa21d06a9eb9b6a8182d6a63c106a63b446a63a736a5fbb96a4d3c869ee1b369ec8ca69ec86969d63a8,
  0x6f688ee6f679076f5e23c6f280a76f280836f18b896f0e1826f0e1126ed3a496eabc226e9cc8d6e931196e930e16e22cb96e0e16e6db5bef6da880c6d974046d9734c6d972806d5d9ef6d47c8a6d292006d0b93a,
  0x7140a927137a06712417d71241487101aaf70d003d70c001770bb8c070babf770b0bbb709dcac7060b91703ea61703832f702397870238e57021c3670194a56ff3c966fe2ad36fe143e6fd62ac6fab9ad6f90b19,
  0x72f609d72f0a6372ea8c372ea8a072d52c972d2cb572b6870729d21f7289a5572734c3720609b71f6b3671eb95b71eb92771ab3c0718ac19717a3cc7171854717184b71598c271598a4714a30571490417147b92,
  0x75f4c4675c93f075c4bf675ae17a75ae11d757605a75673f17562247755d898755d85e7558add75448be74f5a2d74dab017467bc6743292f74328f873b044773a445a7396475738540a7351b45734f9dd72f985c,
  0x78b01b278a7ba978a38c97886034787328b77eb26c77d123077c696f77c68d477b79c177a5b2d7797a76777f92e775f9ff774d90a77454be770015577000fb76edc3c76c1297767a07e767a063767330a75f7a65,
  0x7b22a0c7b204457b1143a7ac438d7aba1a07aa20267a8aa2a7a7f8847a6d2aa7a61ab87a529eb7a479f57a37c2a7a198027a04ae679ca16679ca13279a4149796d8a6794b49d792bb3b792b9b579084c4790342b,
  0x7e30c9f7e1d06f7de3c927da2c377d65bba7d62a667d5c4b87d58c1d7cfd30b7cd1a947ccf2777ca1ba57c804c07c730557c240597c133487c131a87bec9757bc73fa7bc1c277b92a697b6aa5b7b55bb07b2fa86,
  0x7fefcad7fe3ad47fad2467f8ea517f6cc8b7f570b57f519c37f3e0eb7f2a1977f11b3f7effc6e7eea4767ee31767ee311e7edc2f67ece9737ece9547eb72a07eafb6b7e62c787e59227
]

private def fiberData65 : List ℕ := [
  0x27ea240262886026287902582cd021296202128f10190c3f015204d014741d0136865011f2eb00fa34300fa26f00fa0b400fa06100f6b2900cc25f008c8c6008c8890082b310055c230045c9e003605c002e330,
  0x3f032703e038603d282b03bf316038b0a3038b0950379ad0035f3e40354397033eb3b033e9b503350ff0306b6f02e4bc502e23c102dea0c02da0c702da08502d9b7c02af16f02af0d402ab807028d36e02842d5,
  0x7350a506c7c35069722606591e50637aee062b24205fbbe505e736305d619a05d612c05d3175056fb930559bd80555c76053b89204ccaab04c6acb04af8c204af8a4047e03604794bb043e4880426392041b4b8,
  0x9752f9097288d097286a09519d90938ac608f7c4408d1c6f08994a50868c7a0867c2d085bb210858be00856241083290707d782a07cd0b707a63fa077c4af0774834076b15b076b127076295d0762925074dbc9,
  0xb01b750adcaa30adc2560ad396b0ac4b260ac2b720aaf0810aa0b1e0a940230a7b8060a5513d0a550d50a3f87709f9ad409f84b509ed38809d092609d0903099926e09991bc0992cab098b21209811470981122,
  0xd71c420d6b43b0d663b00d619560d2e8c40cff1c40cd519d0cd2a350cb69b70cb1b520ca28540ca284b0ca0a280c918c00c77af10c32cb40c321930c3215e0bf78e70bbc45f0b4dca10b1f4070b1f1ae0b0390c,
  0xfef3080f96a8f0f510bb0f510910f311200f0ca5a0ee42d20ed78b90ed78710eae9ce0e86ae00e810310e7709a0e5a83f0e3ba400e38c720e320500e3204c0e2f4920e149760e1491e0e051910dcbb220d778fc,
  0x12a123d12768111276809125cc19124da77121d1fd11f938d11ea91f11e53cf11e34aa11d3b7811cb85a11b439c118548f1174b1f11320e610e411b10cb91510b6b28108d3e9105ba5e102d3dc1014041100422e,
  0x14eb04414e694514cc39814afab914aa98f14aa937149815714980fe14913eb148f465147fb5a147cad8144e3ad143a3621437ab5140511c13ed1ad13d421013a69ec136f49c1365b4913659a5132e03212a3a9b,
  0x1786394175f13b175f0d0174881b1735a4b170ab1016caaf416c1ba3165fa1e16539fa164483c16153db15f803315dbc2815d5ade1592025157b960155a152154cb5515059eb14f888a14eb09914eb06214eb04e,
  0x1a5dbb21a493201a2c4111a2c2721a2c1bb1a1032f1991b77197897819788e519611f119274341911a5c18eb0f918d512a18b735b1890bef18593121851ab7183fcbc183e0da180fb24180a4c017cfcae17973b8,
  0x1ce0a8b1cdd9341cd3bfc1cc21b21cb64551c8c9bd1c842931c4d93a1c1bcc41bfa4171bfa27a1bfa1a71be11e31bcf4991bbf96e1b84b0f1b3288e1b132131ac84c21a9b3841a98b711a84bf21a7498a1a74967,
  0x2006ae11ffd4611ffd4361fa2a8a1f411061f382061f24aa61ef8c271ee4cb71edd3f01ed5aa01eccbf81ebd0581ebd04a1eb3a671e663601e31ac71e2fc871e069a01dcead71dafc711d6c1351ce9b1d1ce23ac,
  0x23370ab233706c232b98d22cd85222cd84322a4bed2274c312238bea222a37f220c20b220597a220591d220144321808d8215bb15213314621330e820cfbff20c00ae20a1ac52071ada205d057205d04620532ad,
  0x263891a26388dd26252ce26198d725eca5d25c82a4259a2e725789d5255e088255602124dc12f24dc0f824b519f24a235824a11ee248cbc4241fa6023cbbdf23b837b23a8b1a238496a237c97f2355c4b233d0ad,
  0x291426a28b140328b134d2896a592891288288d33c288d1b4287827b287542f2839ac128149dc281222a27e848627d605327d604727cea6827b42aa27a00a727a0083276811826e183726af20a2698a4c267f839,
  0x2b04a0d2aeab342ae13ee2ada4b32ad2c732abb8aa2aaf35f2aa43762a90c982a8e2be2a7126b2a710602a5ec6c2a4a44c2a460382a4230c2a1b3b52a05c4a29f41c129d2bfb29b8a1929b2b0229a9c382993074,
  0x2d994682d893cb2d7cb2c2d6faf72d51b8a2d4e8222d2837a2d0b40b2d0b33e2ccd3692cbe1172cbd2862c8a9732c8a9542c6b1c82c663c02c479a42c389e12c34bca2c288ac2c288682c151982b3c87f2b192af,
  0x309042230819cb306a9f83063418306327930631aa30561bf3048be230429e830259df2fec2612fa22462f862f22f7549a2f6e0b22efd9c32ee4cba2ed92442ea63a02e7083e2e60c4f2e392522dfdab02dfb366,
  0x3352b993308977330895332f206632d230432c51c5327cc2b325cbb3325c070325b9c7323f3d432333013207bb1320584531ff16631ff13231acbcd3182c46318090e317b3a7314eb8f313a31431313ae3091bec,
  0x369923c368f8cb368f86d3675470366b223363c1e7360a8043605a3f35ef97b35a438235849dd355c01a353fc67353548a350814e34e417234b4b3634ad40f3431b1333f421d33ddaca33dd3d033964263374a17,
  0x3a83c7b3a22a4a3a05a3739ee85539e1c0039d9cc1398c89b396a3613936bb7390f3d138828673875231380232b37f740c37f733d37f728537e7a8c37d202837c813137c80f637c724737be1a236b8a0336aa818,
  0x3c192713c191b93c121b83c09bab3bf3b593bea89d3bd046e3bba0493baa81c3ba93e83b730cc3b3a9513b388ea3b2c21b3af32ae3ae9b463ae92013ae0a003ad24013ad234f3ac42223aacbe63aa8b4a3a92cc3,
  0x3e0bb003df79893df78f73db9b2d3db819e3db4bd63daf94f3daf8df3d88aa93d75c9f3d650003d362293cea3503ce89e23ce29cd3cde10a3cd9c663cb60d93cac2153c98a993c683573c3a8a13c283fe3c19413,
  0x40739b64072a87405c9f43ff8cbe3fccc2c3fa88c33fa88a03fa74a33fa745b3f8a1233f8a1013f7e9cf3f69aea3f519993f332943f3049d3ef4a893ed426d3ec80263eb922b3e7a3fd3e5296c3e2f32a3e0c805,
  0x42cb93642cb8a942ac85642ac8424294255428a835427dc24427ca9c426aa9d424dac3423190942318d1422d44d422b30342050f341edb1941d4250413608f4127a544104a8240f3207409eb6b407b2974073b38,
  0x462f36545e998445c220e45a342145a0b23459f97145789084565afa44f2b0944ec9fb44b7b35447523e447418c441aab6441731143e2bf44398bbb435e13f43429ac4334bc2431723242f0c8d42e7c3d42cb990,
  0x48bf8b548b312848ab38b48aacb048943bd48489ff4831c5d48238c5481f1a3480906b47e001447dca1647d4bc747bd29847b39c94769459474dad9472d2b8471dc5a46ed15a468cb1c46733324669b45463399c,
  0x4ca9cb14c1994d4bf68164ba60644b8cb9b4b8a07b4b761f24b6f40a4b690b34b6905d4b599f34b102dd4af22084aa78514a96c914a2dcb649dfacf49d4af049553f149472f648e4a4f48e101d48dc17e48dc144,
  0x4e8a3404e799be4e799134e798ec4e748e24e649ed4e543254e4a90b4e4a8d64e1e2344ded33f4dcf9d04da942a4da40d24d773c64d61a664d33ad34d1ebf64d034304cec8c94ce80b84ce80b04ce4b394ce4a83,
  0x50d906e50cb23a50b7aff50939e050799fc505ea514fdd1e44fdd0174fa9c144fa39654f6f9d24f4c27c4f4ac854f3eba54f321de4f2b1004f24ae44f1d9e64f17bbe4ef9a1f4ed2b374ecaa764e998964e92b9d,
  0x52ff41652ff1a652fec1052feb4452fea7352bbc4e52a003a529592e5275b05526a39a52609f9524509f524509451febda51f1ba451ef8bc51ef8af51e693851c2abc51bf88451bebf751a3439517581350d908c,
  0x5555875555390d5551463550ba5354fe8f254fca48549e3e15490c5e5468cbd5455ba1544414a5441b85543aa4e541243753e618553e60dc53e53d753ac2c953a11615394a9253648b153452c25323c25531805b,
  0x57d914857c394057b623657ab14257ab0e9574042e5729ab256f72fe56df80d56df80b56d396456d3370569917956501e95649c845646a30563c38955e803b55e206f55b898755b88f455a20de5591ca255558a2,
  0x5adba955ac4c475ac23535a651245a651055a600cd5a53ac85a50b915a2247f5a1bbe35a0514c5a0511459a023b594021459333a658e130758cf9d35878995587895c586c26c584b941583e082583e07a57d917d,
  0x5cf60405ccf0305cc59f05c9f0c15c93c8c5c881d65c52b8e5c319db5c1cc025c1c9b05c1780c5c022fd5be480f5be480a5bc09d75b8624d5b7a1a15b528295b513f55b429885b429695b128a85b128875ae42db,
  0x5eeb1ca5ee7c1f5ed4c965ea89435ea89215ea1a645e7b9fe5e763cc5e59b485e599a85e2e2b35e281f65e102625decae95d8b28d5d89c065d89a7d5d899b15d8987e5d898635d390e35d2c0ca5d2c0695cf6ac0,
  0x6166453614e097614bb41614ba7461261d86125a43611ba1a610c87860ea20f607d133606a22c6056b9e6035a21602e265601611960160e15fc2aa15fae0935f9c1945f9c1045f8c8985f8c85e5f1c2a55f118eb,
  0x63be93063a81f7637d29e637a4786366b4b635d3d9632bc93632530e63083d363081ef62da02f62d72ba62d680862b9a386287820626c306624537d622aa696229483620db5461e9c1561bbc29619da496184474,
  0x65e82cc65e3c6065dda9665dc9c665d130a65cc20465a887365a28806573c7d654b1806535c4965008bd650087264e694964bc22d6493c946468b0d6455b6764171c2640ca78640c9ab640c85963ca43c63be968,
  0x679f0cf677fa81677197c67643a96750bde673793c67300a6672b182672b112671f181671f11667163b467144bf670cbb966d127066d11ba66d081066c7baa6693992669346d667f82d666230b665f3bf6655c3a,
  0x6b258fa6b10c206ac6c906ac24576ab64336a7a4406a0eaf369f3ae669c694b69c691069ad93969a9baf69a800e694a81968eda5868d51cc68d122f687c495685bb9f682235e681617067f6a0567e6b87679f16d,
  0x6d73b6a6d60a1c6d06c1a6cdba456cccc626cc5bd56cc41f56c91c3e6c4a45c6c3f1636c3f0f06c388be6c304826c05b566bce4056bce34e6bce27e6bc73b66bba36d6b6049b6b5b4806b4298b6b428f56b2901e,
  0x6fe33176fcc3ba6fc14776f80bf36f7e4ac6f73adf6f60c566f4ec096f1d3c36efb8276eb3b5c6ead09e6ead0766ea03ce6e55a916e414416e2789c6e2492d6e02c816de1b956de0c7c6daf1d16d914586d83801,
  0x719c8fd7164412716434271643187164275713099b713092b71162bd70dd22570cdc0e70b9ab470a11c07092c327088445703915070390db702418e70134a670134516ffe40d6ffe33a6ffe2846ffe0126fe92d1,
  0x739d2e5738422773754547374b81734ca39733fbdd733202e7322be7730a8ef72efca872ea45272aaabb728500272730247272c79725a41e724381f724048b722b955722b8fb72130ce71f992971c0290719c958,
  0x76334697629afb760732e7605aed75f48d375b3b79754225b752425775152ac74f4b9074f0c1c74e347574dbc0874dba7f74db9af74a829f74550ee7453196745310274362ec74353f9741c37e741ba0273f4983,
  0x782d4a4781136c77fcc8e77b081577abba877a497477a48e4779bb47779b9a977802117767bbc7758997773daf877398037720404772034c7720280771123377010ba76da2a776a508b7655a187651a63764c489,
  0x7a5590f7a558ed7a0c9ea79d998679d98e079b32f5799ca8e798b0b679870bf7987090794f07c793fcb2793e47e791ead678ea3d278d015978b0ae378aeb73789b2a8789613e788bca0786a15f7855abf783a8c8,
  0x7d8dadc7d8b2c47d7287d7d7285f7d709da7d423c87d3c3807d382207d369d47d251117d039b37c534a77c3c3687bb5ca97ba7c487b91c977b82b1b7b76c6b7b74afc7b062ef7aea82c7abd2097aa6cb97a69364,
  0x7fed83d7fcb2e27fa33967f86ae87f49c1b7f42ba27f38b5d7efda9a7efb46a7ef9b517edf3837eb84ad7eb504f7eb50487e7eaa27e152b17e0ab747dfd4647df53337dd138c7dc4c50
]

private def fiberData66 : List ℕ := [
  0x34a908031ebc502b63de02a31c3029c46b027c80e02740b70271277026338302630aa024248201ee49901d48cc01baa670152a2c013fbb9012c4310111b8900f4a3d00969d200568ef003d8ba00361ee00232fa,
  0x5b115d05b112505a63e305a49e10557341055727405303820519a42051015f0500a6604fda6004fc00d04fc00b04f183d04e39a404ca02d047e0fa042b906041c02503dc98503dc8dc03b8a99039c8400365abd,
  0x83106f080646d0801c9107ee89307eb22507c888c07c886e07bd475079628b078b015074e32c0742304073b93d073b8d506e6aca06d01fe06a582a066a35d066717d0667148060724105df14d05c7c8005b2b33,
  0x9dcb2609d6c1609d69a609acafc09ab4680984c0709849ae094bb000948193094815e093205909281c7091587008dd2e908acab408a6a3808990bf08990900895391088442d0876bb008712f00855336083dc00,
  0xc3710f0c370ed0c2e87e0c2e8630c2884e0c288440c103ad0c0eb2d0c052960be18f20bc84280bc02940ba69130ba68ec0b881a00b74a700b749ba0b2b12d0aec4400ab4a310aabac90a971e90a4a4870a39b60,
  0xf149530e824180e822790e821aa0e81c340e7408e0e7186b0df49cf0dde01c0d80be50d780860d780790d60bc00d471510d3738b0d143080d10abf0ce90600cc78170c8a1340c841640c7b0640c448fc0c4135f,
  0x118a03c111c1841114b9910f202b10959e810918d81083a0d1075b53105c147105c1220ffa8ab0ffa86c0ff79330fe73090fb38ac0fb38680f8011b0f721520f63c0e0f521d30f249b20f2083a0f149fc0f14977,
  0x135e29813423c713372cc1315b9712f4a2412e53a312be0c912b412912b220212ada27129b8ca129b869129b48a12791ef126eab81253a40124e343124e26f1212a6311c117811c10e511b211a11b20dd119c867,
  0x151fa90151fa47151f97b14d599714cbbba14c1829145eca3145929714590cd1452a1a1445a8a143d90b143d8d6142848414093c2140715814070fd14009f213da37013d58b6138bb8d1380854138084b136fa57,
  0x1745354173289e1732876170b3f616ea31a16db94616db8e8168d83516753931644b58163baae161abb11613c3c15cbb5615c9b8f159839b1564acb15542d6153c1dc153411c152a9cb151fcbd151fbed151fb1b,
  0x1940aee19332c519210a61920adc18ef9d818ed8e318e696218e68f118c0b1718bf0811888b18187a987187a8f4186f3d218689e0183588418312c81816143181612117f01eb17759c4176d3ac1767303174d209,
  0x1b53a6e1b539bc1b4aa431b172551ae3c041ae3b4c1ae3a801ad40381ac23921aabad21a95c3a1a7b2ea1a7105a1a68cb31a58c941a3026119fc27c19d533219c342a19bfb1319ac43e19a69d1196a40f1963c58,
  0x1d2a1901d2a1361d0f3b61cf23cc1cdb4201cd7c0d1cd7b3a1cd7a841ca64af1c633e41c4f0c71c4f0851c43c881bf02871befaa71be794e1be6ad11bb38131bb11b71b9e2ce1b97b9a1b9249c1b6f2461b53bd1,
  0x1f690d31f12a691efbade1ee64671ee3cc11ec14bb1ebfc351eb9a4e1ea3c591ea00561ea00421e921db1e5e83e1e53a181e422af1e0549e1df58a11dd0cb51dcfb481dcf9a81da7b651d919831d6eab71d4b0ad,
  0x224a35b2242447223fb46223d0c122290c02215cb621e713a21d4a9d218e2b621342c0213399a213392c212340221231b0210d923210d90120fba5b20eec5520d6ae120c7cc31fe9c981fddb751f9d1ed1f85c93,
  0x24e0ac424de11f24dd17024dbb6624abc79249f810249d0bb249d09124829c824813fe246c43f246b8c3246b8a0245c2c22408ba923f4ac623c21d623bb22d239e2f5237e4b722fd45a22e4367228245f225f830,
  0x277fcc027781ff276a2ec270cc7626f345426ef1be26bc12a26773cd266b14126529e22640c2f263614226360e926359982627b6a25e333425b39cc25980eb2584b052560a45255f822253aa82250195525018fb,
  0x29f1b6b29e814929e21ea29d9aac29c82f829a924f297abf0292ea5829171992902417290227a29021a728f032e289691728852d9286220628359072822321280c3c427f543627d59d527cfa5327b49c9279c90c,
  0x2ca73e12c9547f2c623ee2c5e3af2c5d37f2bf62922bb00532bb00472b7c98e2b7404d2b661402b580732b34b022b161502b160db2b03abb2ae14962ab00b92ab00712a822cf2a7b2e62a4c0142a47ba42a132c1,
  0x3066273304599d304012f30400f83034311302f3fa300ac392ffb3852fb61fa2f3d9452f3329c2f201812f201162f0ca932edbbd42e11a262dddadf2dd1b622db3c1a2da72152d6f81a2cf28452ce44bc2cddb0e,
  0x32a61a1329b483329a4263270b3c32709b4324940a324822b322cc7231e318231e311231cc20431a7892316918631690e031443d53110b5731071e730fdb5e30f496130db06530bc93b30bc8d030664103066344,
  0x34ab364349549f347e33f347645034739ce34651bf344ca59344424a34411f0341b37833f597533efc9233ed33133e216c33dbacd33c107833614bf335dc7e335cc8b333200733118ea32c243032af34932af1a5,
  0x36aec8936a8a7b36a699636a690236a40e236a40c636a408936900c5366b2e736560d936403ef3634423362a3e936150cb361506d35e535035d7c9d3584971358003b357fb01351a83734c89cd34bd43d34b7a0a,
  0x397ac42394fc2438fc22e38fbb8e38f831438f1a3338bcc78389d9c138552a53854441384493138448f638429fb3828b5238112b2380c47037882ef3783ab53754c77373ccb23719c973709b9d36f299f36dac62,
  0x3c26be63c1e23c3c1190d3bf2b233be88bd3be88723b768233b668b83b668b03b37a163b2a94a3b2202f3afa44c3acea883acd3a83a9b3b43a6fba53a6c9953a6c95c3a0ba103a019da39d038139b0938399faf6,
  0x3eecab33ed38083ea58013e924b83e859883e859693e81abc3e72b253dfc3f53ddbb6d3dd43593dc64ae3dc2a543dba8313d8e30c3d754c23d524013d5234f3d112293cf8b7e3cba2493c42c4f3c2e3db3c2c1e5,
  0x408daa2402b2ad401d18f401d137400614c40061143feb1dd3fb5a8c3fa5c053fa5b4e3fa5a7e3f99ada3f8b96f3f8b8d43f3a2763f2bb8a3f26c1c3f1a3b23f0f19c3f081093f080d13ef20493ef19243ef1905,
  0x435441f4329c19430a1d042fbc2e42e417242adc66429aaff428605742860464276446421dabe421d0e741f028e41ea1d441dd8b341dd85d41c98f3419b06641659c64152b95411e2ab40f6ab140ce2fe40bfb15,
  0x45c825e459944845871a345554564552b1645500c4454093c45330a5448e9f8448b4ba447d40c447d33d447d28544653ea44559e44404b8843eb81b43e8a6b43ae25243aaad8439687f437cb3b437c9b5437635c,
  0x48968614886c064886a7d48869b148259ad4819ca248148a848148874805bf447baa3247a5ae8474fa6847350214701100470026c46ecb2746c7bbf46a5a34466f3e04647371463ea954626bcb46178c845feb90,
  0x4b1707a4adfb9c4acb25f4abe8b24abba814ab9ca94ab7c514ab0a5d4a888744a1b20f4a0e0e649c4b3849c49b6498e34b495a0c2495a0a4495128d490b157490b0fe48d441248d434248d427548a4a5148968b4,
  0x4e492914e098274df40064df32304de708a4d7aa234d6dc214d3c4ac4cfc89b4cd8c5e4cc83ff4cbe2f34cae87b4c8223b4c76b774c48a4b4c1147c4bd1bbc4baf49a4ba30244b4cb074b2c4714b228b14b17082,
  0x51e3afb51d2bb751ba1d751b34b0518bb3551570da51532a9514cb2451449df50fbafd50cec27504820c504626d50312a14fe541d4fd809d4f8089f4f808944f633944f2faf24eba05c4e9e4324e970514e6dc73,
  0x54bb05854bb04a5493bf15463c0b5463b3e545a3105428b37541bbfc54051f953dc48653d830a53bb812539fbd8539399b539392b535931f534e966534e932530b8be52c7a0b5271a11525c0165240cad5231896,
  0x56e4b1956d446c56bfaa6568781d566c0ff5640a6a564093e5615b0d560f3e755faba155e9a4855c229a55a811955a80e155982aa5588415554dc4b553409955340625531a1354e6a1d54dcbcf54d1bc354bba4c,
  0x59d997359d995459b34aa5997c3b598b13f592d2f15925bb859090a3590909558cd12e58c92ba58b2b30589b9f5589927858991ab589683358822395871b1e583989a57efb7957e2b4a57a1aa3579d485570f45d,
  0x5d701105d618035d2f10a5cdd49b5cc047b5ca49605c8c1b35c8618c5c69bdd5c5da005c2316a5c151ac5be82085bc6b205b929265b929035b5db285b4a2ed5b142a85aef2125ad53865aa8cb95a01a6259ef396,
  0x5f854095f7c23f5f7b01e5f5ca1e5f509745f508e45f3b47a5f2d3aa5efea1c5ee6b7c5ed34385eac2645e9d45c5e7cb0b5e58bdf5e4dc7d5e161f75e128205df598d5dc53f95d9c23e5d87ad55d811c05d7014b,
  0x616e04f616e04861689ca616619e6158120613abb3612d83660f945760c3c3760a6877609d464608f244608d14f608d0df608432f6053221604b3a0601788f60113bb5fe5c5b5fdd1f35fc180c5f90bd35f8b9e3,
  0x646b928646b83f645cbb564502506438bd0642da28642b368640b0ae638d474636e0d2634483962fe2f46289b4762899a9626cb7d623629e61e63d961d288861cb39e61c913961b325661ad28661922db617cbbd,
  0x67931676780408678027f67801af676123a674246067279ec66ad0de667c3846648398661e098661e05e65dd08d65dd06a65af16d65af0cf655c97f6546a22653788b651f95a64d948d64c91a264b841e6473ad3,
  0x69b92d769b899269a621b6969c2b68f383468e9b6c68dec6368bea0768b1b1268a3b6e68a3032689e8a2689e875689e0556892a1468741de685d3da685caeb684f469680d04167f285267f28436796a4d679318a,
  0x6b853c66b57bc16b4ba2f6b460506b4604c6b449fd6b354be6b2501f6b2082e6adb2c36ad53f86ab34ab6ab13636a8207c6a77b556a709596a514296a44b2a6a420806a1b3226a1102c6a03b1c6a002f969d13eb,
  0x6f3f3296f2eb736f11b8c6f04ca86ec932b6e76ae56e57ae46e423d76e2c0186e05b456dcb9d96dbf00f6dbf00a6d7d29f6d5897e6d589446d581f16d3a9156cf8b7a6c912a06c753fb6bde2c76bcd31d6bc990e,
  0x71541567152a1f70ee45270e220570cc49070b195b70b1927708b191706db39706da8370262d07023819701e4b170174336fe1bdc6fe11946fe11046fd93876fbc4116fbc2726fbc1bb6f86c616f7828f6f708ce,
  0x73e60f573c729b73bc02873954a0736b22a7356481734b26573329f47330179731716572d2c8c72c3a0e72a3000729b3ce725e237725da017257ae3721cb7b71ecae271df8bc71df8af71ba217719f4a47155372,
  0x76e517c76b93ca7693c1b762f3c8761b897760923675c4bf775c0ca7757848f752f46a74e716874e713074e441474d893574c9b9f74bd802747eb0f74639b8744d82674398117439809742d3e2742cca573e618b,
  0x78d0c9578cc3ae78c6c4d78b9c2c786d2b0786409c78471187831361782dbe8780a963780a8f077d128977cdb6977cd3fd77b044e77800a97777ad4776e96e77680b5775fab9771e9c2771bb5a770a8ee77043a2,
  0x7b2c4437af3c4a7aeaba67abd25c7ab83f27aab9f67a79c457a793ec7a5b4497a19af779f717679f711e79f546579d841379d827179d81b979c9bab79aa3c9799500579584c478fa3a778f32e078f244478ed9e6,
  0x7db91bd7d76b407d4925a7d3a9117d3048e7d224a67d1e05b7d1646f7cf5bf37cee9c57ce487d7ce485f7cd69807cc7b807c653be7c4a9897c4a8f77c3dc037c3db4d7b760047b6b2197b608d77b453517b31c22,
  0x7fcf2207fc7cb47f86c6e7f858a77f858837f7d8f97f50a037f353d67ef73067ecf2dd7eadc257e98b747e73c537e46b767e4496b7e4417a7e4411d7e12b6f7df3a357deb4a17ddeaa4
]

private def fiberData67 : List ℕ := [
  0x38488e0382309034bc3f03332bb02db0cb02db06d02a1b4302a1a6f026680502542e8022542201fa41901c3a5901989770198953016e1df01581900158136011115701110fe00a9ba400a52190091a57004c396,
  0x63122d062b47d061781e0598bdc05624aa054340f0505bfd050580e04f7bb304b228604988b5048813b04880d00478be5046a98f046a937045f384043eaea03ca48603adb0f03a84ae03a29eb039831c038536e,
  0x8c587f08bc01908ba1e508b8bd008b4a89089e96b086e804085caca08450250838859082f10007e89d507cdca6078fc5d074b9f10711c6706fd24d06e948506b283106a5c31065c8b3065c85d064539d06431de,
  0xac12ee0a963140a8a9ec0a812940a6bb750a5f8fc0a4925c0a1a24b0a130ef0a0430209fdad509fa19a09fa12c09da9e409c42aa09a9be109a43790987b36097f2440955918093820c091a199091018e08cea16,
  0xcd8bc60cc82a90cc52ab0cc2bb40cbe8220cb70580cb704a0cae45a0c4e8e30c4d30b0c29c840c0913d0c090d50c07b010bc3bb10ba32630b702f90b54cbe0b533dd0b4f2370b4d4590b0633b0b061b50afdc45,
  0x10150e00ffc1e20fabcbf0fa3a360f7caa30f51b100f4701d0f46ac00f3b9720f041700ee93ba0ed9b120ecba070e88a0d0e8516a0e4f0c50e391910dd00c70dd00850d87c5e0d8035e0d79c910d693cf0cfa25d,
  0x11acb211194c3311919e1117aabc11443181111b7b11113b8110faff10e2b9a10dfa7010df9ba10de93110de8f610dabfb1084c7f107f0ca107f069105919d10329b21028b721020c0c1020b3d1020a851015186,
  0x142b0601423a4f13558b11354b671338478133626113081db12f30ac12f306812c2b9f12bb0f912a737e12a346c1292c771277bac1254c81125397e1253944124b83d1230295121a496120ebf611f9a1411e019c,
  0x180115c17bcbea17a43a11782b2017473d517294b7171595916e8c7116e88a316e889516d90ce16c436b1682176168211e164f23b163bbe615bda8b151647514c702a14af11f14ab9c51471b371439179143743d,
  0x1a444ac1a3a00c1a1125119fb83319f7bd119f23ca19c4a7719bf02019af94d19ac2c519862a0197f469195a981195a916193baba191e2b4190d14b190d110190a94e18df1411890a11187bb7318713b71801195,
  0x1f088aa1e7b07c1e798e21e674761e202ed1dd22be1dafc871d652ef1d5b0cc1d572821d4b3391d4b2831d0ccb81cc2b5f1ca2a2a1c90c201c7688c1c7686e1c423591bac0a91ad8caf1ad549d1ab2a241a8946b,
  0x211e150211e0db20d0b5a20bf22720bf1ca20ab87e20ab86320a70e6209dafb209685c2092ab7206b44f206810b20680d620632af2055c1c204b0412043a211fcab0e1fb01c11f81c011f81b4f1f793811f1eae9,
  0x237d8b0237b366237985323798472374c472347849233ab002336933232f95f2303bc923033cc229d115229cad722764a9223846e2224b76221ea6c21ebc8921c093f21682b9214d47e213bab521391b72123460,
  0x2570ad2254f308253cb06251723c25122b3250821e24de81324d599f24a3b2a247e250246e17524592df2456c3e243dbb9242b91c23e8c8f23e802623e603823ddb8823db00823ba21723988da2390356237d8b8,
  0x280400a27bf1d627938bb2793891278e070278b926278b903276d38e273b0ab273b06c271631a26ebacf26c4c4d26b905126981f2267d39b2673be9265a12a2651c9e2638003261faeb25d0494257fa0f25769f0,
  0x2aaab2c2aa82fa2a8bb5b2a86bb22a6f4212a67c2c2a3fc292a2dc8829fbb8029f8b40298ca64296532f2942017291e3a228c2b1d288ac0e28832562878965284db53283cb83283397a283391d283110e280400f,
  0x2d5f9aa2d29a782d299ab2d0ebf02c8b8342c7698d2c768062c5fc352c0a2202bec09e2bec0762bdba322bbb28a2bb9cba2b86c562b65bab2b438bd2b438722b343c32b261382b0e1802af8baf2acf2412ac5229,
  0x2fc14642f9a2302f8d02b2f6c2c82f572b12f15bae2f0181c2effbd92efc8012ee8bc72edc8182ec82232e2f3992e1ac302dfda982de9c442dbc1b82da99fa2da32002d9f03b2d840022d7d10c2d5fc182d5fa79,
  0x32fa33c32fa1b432852f13249a02323402f31e288131c61f3319e45f319304f3193048318dc0031451be30fbabf30f8a4530f334b30d235d30a537d309fb61308d8c83014b94301189a2ff32282fd7a2b2fd6ca5,
  0x3530ad0352c2ec351ab0534f6b1e34db46d34d1b7734c814734c812234c396234c38f134beba934ae09934ae0623405c7233e791733d829933c3266339fac933958f3331c29a331284d3311442330c187330c0f4,
  0x37a24b637918a73791883377e171375b81f371d2a5370a48a3700cc336d8ae036c12ac36b3b9c36ac4903677c613649c463629a5a361bb19360baad3600bdb35f64b435dcb9235c283c35b931f35529e3353c48c,
  0x3a7a1c63a622c13a4589f3a458943a41b1b3a3726839fc3ff39eb45239ba0c139b124e39999cf3995ae53965c803956499393408b3933a6038b6c2638b53c438ae29c385f239382da9d3808a1b380730437b5adb,
  0x3da24703d9fa433d790403d610933d50a973d28b2b3cf933f3cd8ae73c5342e3c0a2223bfaaf23bd816c3bc89493b99a013b8f4ad3b74a693b350c33b350a03b2c1c23b0021f3abb07d3abb05f3aafa623a8a4a8,
  0x3fb490d3fafb9e3f6d9ef3f633483f631a83f579133f578ec3f541a43f2d8923f204b23f171a03ec449a3ebb9823ebb9123eabaf03e99b293e912963e8d8553e820e73e6a37c3e50b853e0db863dd08543dd084b,
  0x429636d428d1c74246a2c423644c42111a141f7134418a246416b8de41622dc415d1dd411e450411123a410a119410a0e140fcadd40ee14540c41e640a39f640881c04010c3c400e2e43fedcbb3fe18c23fe18a4,
  0x452e43b44f51fd44d52f444b32f544aab2e44902b0447ec16447e9a644762c6446588644658794432064441a073440da1c43cd09d43c5b22437d42843212124308252430783542f7b5142f440642f427d42f41b1,
  0x485bad1485286648312c4482e3da480db6447f78c447f6a4847cfb5747b79ac479e36a4793a13475f1d04721a58471eb3046ebb6846e53d84693c2d4657bbf4651c2a4634a38461596045be1d1459194a458f1e9,
  0x4a0c8d44a0146f4a0110649ebba349bbb7a49a640849a627f49a61af4982281497a2f64964c9c494fbf1493bc02493b9b04907a2548edb5548ceb8b48a12d34894993489495e48893f548799c4487516e4860af8,
  0x4c538c94c13c144bf3a474ba6acb4b9b28e4b750bc4b750af4b509ea4b4d1464b4d0e84b450104b148504b1484c4af1afd4ad83a74aa606b4a6dcb54a408b44a408614a3a1dc4a2812d4a182054a100774a0c96f,
  0x4df8c8e4debc7c4dc3c654dc32de4daa3e24d9d26e4d9d1bc4d8e18b4d8e0f54d8e0124d7b3074d651e84d599834d2542b4d2513a4d0a9ff4cf0b334ce18844cd50ad4cd49e04c773a84c6c1234c6c1014c5a3e0,
  0x5053956504c4365047b905025935501d36050119c34ff82e24fc99664fc99324f560804f3802e4f134174f1327a4f131a74ee29c94ed28974eccbec4ec10214ea9c794e9ea424e72a3e4e593fc4e1a3a04df982c,
  0x519631551680d35156ae65155c495151a7b5150a085144c8d51308a55120c0751209ae511c2da511318951130f750e90a150d914250d90e950d4a8d50cea9250cbbbc50c7a3350bfa8850a895b50a8927505846a,
  0x53fd17453fd0e453fb83e53c317f53869cc5329b2352f1cc452db3fa52d99ce52d00b652aa22652940be5278a0b5255c4a524a20a523aa35522fc7b5227aa8521121a51e0b3151cda8c51bd35251a6b6351a0865,
  0x55f528055e6b9155bfc5b55991245599105559723f5575b0a556bb47556b9a95569c415560037555a814551cb0c550f25f550612e5505a4954a02a4548047a5450a40544f30d544313e542dab6541e1f45402c2f,
  0x56f917d56f914856f3c0b56f3b3e56f0a1056d318856d316956b03c056ae41056ae34456ae27356981ee56973d356823cd561f412561f342561f2755613bf8560a098560a05e560931155fcc7355f540455f534c,
  0x59e036c59ca3d759bb9ed59a885259a8843598f2065945940590ecb9590437058dea9058d2bdf58be11b58aac38587b2cd5819325580410f58040ed57fd21857f783957f6b8757cec3757cd8b25734b715733bbd,
  0x5c46a715c469b95c32bb05c2fbce5c2e0eb5c291d75c143135c01b625bcc9295bbb4665bb4af35bb2be35b8c96d5b8c8cf5b5f8115b5f8095b48ba55b3e8885b2c9da5b2535c5b08c245ad51c85a97a535a7ec5c,
  0x5e2dc635e251e75e0dca25e0d9d25e0d8285df93f35dd624a5da8a035da7ca75d952e15d8e48b5d414a35d148d25cf0ca45ce9bd45cd80b75cd5c925cbec155c794a05c70ad95c709d35c4e1635c4e0f05c46c13,
  0x6173029616529f6144a3d6112bf2611123460e738d60d815260bfb3460aaae3605927c600ccb05fdea6b5fb38785fb108f5f8daf75f7ab275f791cb5f28c985f079555f078fb5ee1b6f5e914345e7bc1f5e54455,
  0x644e951643b0246429c826414a87640c46863f6ba6638297c6382030637341e636016863601306359a7663363b662f983f62b7816629acc1628118c627799b627792b6271cbd62142c261ae93961870a26187075,
  0x66a1b656688b3566773416677274663896166278a665ec20e65e135465b39d86594c3a656ab786531c53652c1bf651ab5864f7cb364f700d64f700b64c72fc649c0ae64983e7648e95d648e925648985a645f440,
  0x6908a2e68b64326896c54689649768873f46871209684b83668109a3680e027680215868020fd67f2b8967e632467e218567e20dc67d8ad867b73f7678106f677c2d46732a676728c116728a7267289bb671e38c,
  0x6b64a8f6b16ac76afb9096afb8d16ae9bc86ab3ac36aaf2936aaca6d6a911fc6a7881b6a76a1d6a680236a52cbc6a1e1f569ff3c569e902d69e4b8269ca42569c0c0969bac4e69b597869b58e5697f41b6924192,
  0x6dd43326dae0f26d884236d880006d729736d729546d4ebed6d3babd6d244586d209116d093c16c6a2a16c579fb6c4e8b96c4e8716c27bd66bda3e86bd93f96bc70676b968826b9687a6b879206b862656b8237f,
  0x709ebbe6fdb8c06fb91d96f7cab86f7ac396f7649f6f542a76f4b1f76f4a8d86f20c746f0d1b36f0b83a6ec74836eb8ad66ea029b6e7126a6e693976e5f0ee6e42c1d6e2c4a16e2332d6e1ebad6e1c2546e0e107,
  0x72d6b3a72d6a8472d301572cd807729a3507295cb17269405726934e726927e723108d723106a722eb987218c95720a8d971a3c4b711142771068a8710688770f81cd70f739370e1c0370e1b4d70de3c270b2345,
  0x75f896475edb3875ed9b675bebbb758fa1575531a274ff07474d42a274722fe7453231744cc9b743e2ce73c109c7363b4673518567351842733314373331217318b4a72fc9ad72f810a72f38c672f388972d6c0d,
  0x791822f7905443788620478449f9783194f78318df782c4c077fb0d777a090877918ff777b95a776412f77640f87748c1a7725b167719c9376d692876972ae7692baa768d8ba76829967682902763ca5b763299e,
  0x7b561977b4fa4c7b4508a7b020bf7b020907af0b287ad83e47ab54ab7aa64577a8938a7a61c487a1746279f23d279d01f879bc98a79bc96779a72a6799a326797f349797f1a5794813c794714c7947114792a07b,
  0x7d4b91a7d4b8dd7d4240a7d32beb7d12a9e7ccb9fe7cc884e7cc88447cb9bb57cad38f7caa0327c9a3037c8c8577c8c8467c591987c468cd7c02bde7be40967bd59d47bd18ea7bb12917b874517b6f9847b692cc,
  0x7fb0b957fa181a7f6a25e7f5f4c27f43bee7f1805b7f10ab27e9fbcb7e8cb697e8a8fa7e47b177e41bfe7e3a8457e109947e109047e0c1bd7dca2557dc23ef7d9297b7d60b747d5389b
]

private def fiberData68 : List ℕ := [
  0x28d9c40276b890247c1602479a60240411024027202401bb0225472021510f02150ed020dae6017b15f016e25801603d901221c1011d334011b8b100d4ba200d2c5900633b8004cb6c0044acc0040b970027c3a,
  0x46c1a30442b5a043f178043f0e50419ca004051e303f101103f100903d795d03d792503c7bb503862e8034523703380ac03380680333139032c246032baec030bb5f030931202fb43602e120202d90d7029b219,
  0x7f39c307d99f2075e25a075a1b807530240741a21072818707280f406f799d06d844c06ae86f068b8f3062c2db05e09c90592ba90572acd055d0c00539c67051eca9050645a04c0c1f04909cd047694f04768df,
  0xa1b9350a17a1e0a0c4a30a05b6d09dc3eb09b39d2099c920097b1520962c39094b1ce09391d9091a1e80910c9308f9c7508f521f08ec85b08c8c9008c54c208a58190860812083334808331a8081d3d4081d2a4,
  0xd4fb040ceb4520ce607e0ce60630cd7b3b0cd79b50cca8b70cb42d50c472e20c332d30c309f60c24c7a0bc69e20bb5aa20b66b010b5b9cc0b1a1fc0b0a0600aef8140aa617b0aa5c1c0a6a22e0a39ad70a2fa09,
  0xf35bfe0f2abdb0efdb670ec94c30ec30520ec30430ebe8e60e9f9ac0e90b950e559700e4ea350e3c96b0e2eb740e0239b0e0230a0df62a00df39cf0df044f0dca9fe0dba0980dba05e0dafc7b0dae9910da0bf0,
  0x11543581131c7f111d28210dec6c10b629810852b81073210103fbce102bc7310212cb0fd5c960fce0c20fce0a40faab1d0fa498b0fa48f50fa31ff0f8da870f5cb210f56b4a0f4bc050f4bb4e0f4ba7e0f3d984,
  0x13b8ab513ac2fd13a1c46137e8e3136c959134240b134233e133dc2812df42412db98112db91612bfcbf129b0c3129b0a0128d038128a1801207b0e120616011fa82f11ef08811a729611964b0118caea117eadf,
  0x16694ab1665201165e17f16453e51633c3415fb215156796c155227b1521423152008c152006e150ca9214dca9914c02b714a99c5149a9081470482144baf8144542d142b38a1422b72140a97513d3ba813bc9d7,
  0x18ab27918ab1aa1877bbd18683bf1823b711815c8f17cf46917ccb4717cc9a917c51fd17b9c99178d3dc177ac07177a9ae17783a117724a417543a31716a6a16f9224169542b168d801168c8b4168c861166c233,
  0x1ac2c431aaf2061aa6ada1a9bc411a69afe1a608991a608621a101ca1a04bcd19f328819e419c19a6a6b19898b819898b019892f01983081191592319159011910a2518fa39c18dabe018d3c1a18ba86618ab418,
  0x1ce51101cce08b1cbca8e1c911db1c7eac61c7b9741c7b8e41c532231c4646e1c38a671c1903e1c148001b9d9611b8b0bf1b8b0901b594251b2f38f1b2b2471b209181b200301af92e31aefbba1acb1551acb0fb,
  0x1ec8ca61ec63ae1e758151e598101e54ba41dfb2a31dc091a1dc08dd1d9d98f1d9d9371d8a9ee1d77a3d1d5333c1d531b41d4ebb91d403ff1d3e2661d3a32c1d244221d0b1d11d004301cf62a11ce80921ce514b,
  0x217daae2151bf2210ba6820ee19820d6c9520cab9320bc9402099ac72084c1e207ba48205f162205f0f120481b320083261fff2ac1fd64741fb11131fb10ec1fac8a31fac8951f5cb981f4b1a21f3ecb41f19a5c,
  0x244717923e241323e227123e21b92388330236a0da235e4bb234a325234985523371fa231b3612317b69230e25e23062ed22f4c0022f12b222e338322b51bf22b280222900c12289177228915322761ec21a2c81,
  0x279444b276f87727619dd26d088426c223c26c03f426b1c0f268e96d268e8cf267e897266c204260049f25f3a59258ea4e258a45e25843222582a2925790c625790892570bc6251881e24fdb08248614d245bab4,
  0x2a6c45829f711729ee3ab29e537829d096329d08f029c093a29b2a512945973294595428fca4b28df09b28dbb5d28d618228d6112288d49b2859021283b168283b13027fda4d27eaaa627e799327e795e27c403d,
  0x2ce82362ce79c82c9fc212c968c52c938d22c81bb12c6a3162c32c5c2c1418c2c0801c2bf81922bf290e2bcf0ce2bcd23e2bbd3d22bb1c872b464092b17a652aebc3b2ad3a952ad19452ac78b62ac44b72a863dd,
  0x2f479412f330512f261d42f1d9e62f0dc292ece9d02ec19d82e9ec782e982222e16b8e2e1389c2e063792e0213b2e020d02df64612da99f82d9c4532d7d3f72d738b22d654762d5bc882d18a0d2cf7bb62cf3b1b,
  0x31aa82831a18963192197315092e314eb66312fc49312e8b9312e87130c432b30bc31f30b2c4830a8906308289f3082894307e4b8305f29e304928c300c83a3002c502f754972f700ff2f5e3c42f593492f591a5,
  0x34ed27f34ed1af34e4bc134cc8c4348aace34500c7345008533cab2a3394ca233549e5333bac03334854333484b332944e32ec35732c919632c91023294309328900c326fbc7320446831e480731bb0a731bb083,
  0x3786b0537544ba372dba6372782a370b82036b449e3694a41368e156366ba27366133536561c23625a7036259ba35f180535d703335d1a4035cc4a8354aa0c3530bc0351880d351880b350a38634fd4af34ed408,
  0x39bf0af39bac32399fc84399cbc23989a32395c143395c121395725b3915afa390d9f738fa29a38c62d138c410d38c299538c295c38aab8138a5022386349a3834845382d87837ea19937d001337c93d6378c84d,
  0x3bcc0063bbe89a3bbb8a13b9203b3b68a0b3b6791b3b5d1a03b4743d3afa36e3af92303aaba5d3a9d2e03a9ca1a3a8c1463a8c0e83a874853a753643a6a1333a100253a0612a39df2b939d0b0239c60e239bf0bc,
  0x3e2b07a3de0b943dcdab63dac0363da7b593da04513d533ea3d329003d2c15a3d1d1de3d143873cf935c3cdfae13cc8c193c899153c8346b3c4fb883c462dd3c33c023c339b03c1a1e43bfbc7e3bf9a7c3bef2f5,
  0x4018b444018a733ff83ca3ff2c603fe017d3fe01483fcf2f23fc91513fa806b3fa34333f502b33f2e1da3f2d1c63f234c13effca13ef5ca73edd1e13ec53633eb9a393ea982d3e879643e85b0f3e8093e3e2b082,
  0x42c402e42c19c042b386442b247042374804220c554206be741f1cb641ce40141ce34f41bda1841632cf415a41d41372f1413613141360f6412d3e64119c9d40e63c340b90aa40af82b405a3ef402d3144018c10,
  0x44b80de44894314482023447981744662d64454858445484a44398b5443687c44201fb4415c0e4415b6043eb03943e4b2443bc39d43aab5e439e8cd433c392431c327431199e431144a42f112d42e001842d39f4,
  0x46e922c46ce19f46ad93f46a0b13467e158467e0fd467689d46422f4463e8f94631b0b46293524628486458fbfb4564c0d4564b3a4564a84456324f45492ff453a32045332ee452b829450294245028e944d5a50,
  0x496bc624959b68494117a494111d4937ac948f636548f3b9948f1bc548e60e748b7129486fb41486fa74484e49c47f74bc47e93d347ae8ea478d147478d12247581bd47543af474ebfc472610b47260d64721ac2,
  0x4abe12c4a874914a8731a4a8403c4a81bd84a63be84a572204a432d94a40b384a409b64a331094a330d149f00fa49de22849d916a49d4c0349d4b4d49d117649d111e49c129f49b9213498112849773b3497381f,
  0x4db082c4daca164d902e54d7e2fc4d782e44d462624cfc8ab4cfc86c4ce78be4ce64354ccda2d4cb98034ca22ab4c420a24c420754c351114c22aad4c1eb824be420f4bb1caa4b7723f4b293544b1ea564abe19a,
  0x4fc6c0a4fa337d4f4435b4f28c1b4f079b24ef2a9b4ee301d4edb8ad4eb22494eb1a1c4ead81b4e8997e4e899444e282084e0da4a4e074ac4df83624dee1d64debb284deaa424dda0b34dda05d4dd79d54dce350,
  0x52014b351ef80e51a9bcf514e03451469be513f986513f8e05116124511610551141f350e503150dfa6c50d231150bf46d50bb1a450a830650a10cc508c319506c28a50682bc50482dc501eb844fe58eb4fd937c,
  0x54e18d554d6bf654c54265495172543722a540a10753faa9153f998e53f7b7b53ef8c953d8bcc53a714953a0a775389294537bb7653388f252f311f52d9375525d926525d90352598ca5259869522da11520d8ba,
  0x572618a572616756f513c56d0b8c56cbae756b31df56b316e569acb956913335683a54567e48c565fc3856121ea5607aef55d039655ab245559dbd5559a2c15591a4c555ab6f554b2f95522c5f550a1d354e193d,
  0x5a46b9e5a2f1905a2f1365a1b08f59f43de59bc0a55998bdf59920375952cae591cb43591ca6f5907cb158d318858d316958b105c58a037f588d8bd588d872580cc4257e546457b28bb57b28915796323572d8fc,
  0x5cbebf85cbccc05c833905c668495c4508a5c062535c011945c011045be816f5be80d45b9642a5b8e3d05b848595b793325b722c55b5b8865b5b8795b4e8cb5b4e86d5b0aa615ae30d85acd8675aa4b105a7aa26,
  0x5fb70045f712525f5cb395f5ca835f4b95b5f4b9275f1da385f098405ed48745e8c2a75e7ac475e4d42e5e4b8ef5e2b1cb5df80085dba4bd5d9c2aa5d58bed5d4944d5cefc175cefa7a5cef9a75cdc20e5cd0489,
  0x61fea8161e2c1261e2b4261e2a756194a14619194a61831e761762bb6166b0d616648e615c28b613d29360fec5b60dc4b260a3317606f14e6022bb45ff98275ff31895ff30f75fd5ba55fd147d5fcb4455fbb3f1,
  0x65a12bd657c8166561aa96547cc46511bd164ecbda64ba08e64a83296484290646007b643c46a640835563efbf963e03e263a4b566399be1634e166634e132634cbaa6296ae96249b70623f38b6232c8b6227bd7,
  0x689e05f68703e9680cc04680cb4c680ca80680a04f680a0486806a3a67c404e67c404467ac3bc6760b4067330706723b456722a8f670532f66dd0a966d91a166b1297666da6066600806658b8d65cf80f65cf80a,
  0x6b2d12b6b2c48d6b212b06ab83516aa1c446a613fa6a2b2346a27c796a100936a0524369feabf69e03be69d949869c01f069a03ee699336b695e30768e205768e204668df15768df0fe68cd3b268b6492689e07d,
  0x6e071386dec0d36ddda056da8a896da3abe6d9bc666d8d92f6d8d8f86d382126d231ad6d169ed6cf69506cf68db6ce636a6cdd4406ccdc3e6c968d96c5d3ac6bec8c86bd937a6b8f2636b8b1eb6b53b376b2d19b,
  0x7118c2f70919347030a8d700c25570078416fc8a176f9442c6f8d30c6f52b186f363006f31af36f012f76efd8536efd8476eb22446e9120a6e8aad46e823fd6e69a2b6e65bf56e3ebc96e3e9e96e2f21d6e1bc5d,
  0x736eba77367385734f3367339b2d732326e73231bc731e81a7301b4b72b79ef72ab18d72a74277280c8a7256ad272499f1722f46f7219465720717171f90ee71d837e71a139171a12af7198c3c7160ac3711c231,
  0x764d03576480a876480877604bbb75e8a8675e32a875df82675c02de7545bc8750b865750483f74cfbf374c1b1c74b09b7749a1f974703a0741bc14741b965740fab173f1ad073c0c1573be05673be0427399a6d,
  0x788197c787b94c787b9147868c7c785f1f57853b46784b269782c11c78213ad780903277ef22f77ddbe377a4be477a4a9c779b37377813b07759c56775439f770337776fc2ca76ed0a676c4b3f7689494764f85a,
  0x7b6825f7b6789e7b678767af42787af41ab7aee4207ae84717ad6bcb7ab9a9d7a74a767a372eb7a082077a031857a030dc79e010c798fc0c798fb3d798fa85797c2ba796daf6793688d793686a78cbb1578b1983,
  0x7e0c27d7e0c1b17dd1a007db60ae7db5afb7d922a57d703ec7d4db317d2dc547cc507f7cb132e7c641dc7c54b9a7c4a1197c4a0e17c3fa577c2c4637be8c3f7bb53807bb50507bb504c7ba0bb77b9f10a7b9c457,
  0x7ff74ad7fe8cb57fce3537f962c47f60c837f5f0737f4e2c87f474a57f3ead87f36a1b7f2531e7f021e07ef7a647ef0b037ee1c777eaacbe7e999c77e512037e0fa3b7e0e4377e0c406
]

private def fiberData69 : List ℕ := [
  0x2ab96902750da027422c022796e021c0d9020620101f49c601ebbbd01eaa0a01d11ee01c788a019a07e019a063015d93f0147a77012400c00caba200a337a00960cd006f3db00653a4005ac23005715700570fe,
  0x4f7b3404d01d004b493904b0bd804b001304ae8e3049e00204762420475b88046444e041a82603ed05503e5bd903b539003a099303a095e038c3a903862bd035c2bc02c342e02b13d202ac92602ac90302ab988,
  0x761476075b9c00745b2d07369a0073692d06e0a4606ba0ef0657ba8064b08b0634a6e06349bc0627c9406141f5060eb2a0605856060584205f84bc05bc0f905684990553219054b3a0052f03605089fe05002da,
  0xa770cf0a5a9680a5a9300a544780a353170a2830909e182d09d40a909b0c4009ae2cc0974000095ac71095a381092ab1108e626b08bdba708a7af30833c32081dc36081ac9d07b02380766404076634c0766280,
  0xca41850ca40dc0ca09e80c7c29b0c571490c33a5c0c1ca8e0c1718a0c171670c06afe0bddc410bc5c470b91caf0b6f9720b374b60b3693c0b23a0d0b1d8e70af78a50ae64250ab43f20ab02af0aa14480a7716d,
  0xedb2b80ec2be90eab8bb0eab8910e6681a0e45a990e3a2760e143750e0cb680de43990dd131f0dcc0c20dcc0a40db627c0d83c1f0d6b14b0d6b1100d3fa320d2a1380d12b0a0cdc4210cd11a10cbd25d0cbcaba,
  0x111fbec111d3e7111218010ad8a810ad8871089a0f104790910478d110254be102322010214b80fba44c0faab240f8721e0f52ae30f4dc180f4da790f4d9aa0f3502a0f0c9c40f0a40f0eff9900eff9360ef9c7b,
  0x131fc45131c33b131c1b5130f14a12fdc8912d718612d70e012a440912a089f12a0894128f9f7121eab211fe46611fa3fb11df25e11c79b811b846511b1345119c1a21198287116c3f01169462115a1f81136140,
  0x15460ea153022914e645714d097d14d094814bfc2414bb95514bb8fb14a8433149c9ea1460ae7145d2151440051141f3ae13fe31413e0cb313da05413da04b13d5a90137b958137b8fd1364a281347be51332202,
  0x17d38c917ba26d17789ef175fc0e172935c16f88b316f885d16f30aa16eec0316eeb4d16ec44f16e33ad16d034316d026f169948d1681067161916216190f11604b3715e99f215beade15af00815a4a1c158bbf7,
  0x1a6d24a1a3b3281a2f9c11a1c32f1a120ee19fbc7f19ed19e19ed15f19a527019a51ba1963acd190a30718ecbe218cd2dd18ca42d1884b36187c4bb18699e1185daf8185cbd41851af1184d0031844a16182f198,
  0x1ccd38e1cc8c001c918d31c8f81b1c519081c4ba7b1c1da921bd8b801bcf1891bcf0f71bbcca41bb0a971b8f08f1b858181b7aa181b53aa21b448e61b1c4131b1c2711b1c1b91af2b7f1ab238a1a953b61a7b10c,
  0x1efeb9a1efdc951ec6a001ea50ff1e9a2101e6fc9e1e5d3941e430111e430091e3e38d1e143401e139421e138e91dfaa8c1df129c1dd0c4d1db4ad21d7abb81d6c32b1d4e2061d34c981d2d1111d1aab71d0fa05,
  0x21ae05f2170c79216b0802145bc0212b81e211b045210b4a320f538920f48cb20f486d20dc3ce2039c46201a4521fe8a6c1fa9bfd1fa990b1fa98d61fa1c811f892301f752fc1f460371f06adb1f00af91eff8a6,
  0x245211324520ec244ba0724349e42424bee24222552415ace23b6b6a23b498e237520b2327849230bb57229ec6c228c03a224cb522246864220c9f4220c46d21f538c21edb5921d2ac821c714121c621121ae07d,
  0x26444802640c2a260cbed25cf44425ccc4225bb36d25b141b2579b932570c062570a7d25709b125682f725602e9255008e252fb5b25254822512acf2511c0a24efb0524e22f424d93c224a9c77249ea03246d835,
  0x27d11d127b8224279bb96278ca4c278503827694392760b412760a74272c89d271da44270bb6b26f940226f91b026f723a26f1b6c26d0cad26ceafa26b0ad826afcb926958bc26958af26881292668c49266117b,
  0x2a7ea892a7291829f6c5c29c1bc129b5c7e29a605829a604a29649dd294e419293a351291533329151922909b6528fd0b128e9bcc28974b4287c05c28744a2283b45528361e627fc1b327e5c8f27d919927d7917,
  0x2cf210f2cf20ed2ce64842c8ebcb2c412272c33c382c2fb1a2c07c3a2bdeb3c2bde9b42bb195a2b9cbf12b7211b2b6e0fc2b671c82b5aca72b4222a2afdc882adf87c2ad918d2aa91792aa599b2aa592b2a83bb7,
  0x2f614b52f273b42f1438f2f0b9782f0b8e52e99c102e99b442e99a732e994902e5b8932e414292e2996c2e1d8292e12b5a2df635d2dde1f12dd1b552dc2a942dc28302d7c8732d7a28b2d20cac2d13b772cff8be,
  0x32291d93221ac4320195d320192531fe1ce31d2c9131bcbb9318441231843423184275316daaa3162329314930431304643080a8830740d23070384303ba53302d02b2ff4c1a2fb2c432f7900d2f7900b2f76b7c,
  0x34c59d834803323458c5b3448c34340f2a033ea09933ea06233beb6633a6881339b21f3398b4a3388ca93334c1532fbbde32ee37b32d932132ab12432ab1053266320326212a3254195325415c3248882324887a,
  0x36a629f369f39136790863679079367119f366497e36649443617c5035ecb7635d529835c618b35c60f535bb82c357c832357621d35618c635618893559b61350c1b2350ba4034f72d534f130e34ec43534e4266,
  0x3a120763a1029339fb35639d9a1739d93a6393fb9538e8be038c738338c59ca3871459385b1f3381e8a2381e87537fea0c37fb16f37fb0d437e61cb37aaa2e3796cae37869ad37488053703b7d36df3c836d42dc,
  0x3c6d1163c553533c33c933c290ca3c290693c1a2c03c022313bff1ac3beaa3f3bd98593bc8ad43b91b1d3b78cb13b66bdd3b0e2123ad6c7c3ac23aa3aa820e3a85a8a3a7f3e43a764203a41bd73a1428f3a1209e,
  0x3ddcaa83dd1aad3d9e2bb3d761f03d41b153d408843d3419c3cff26a3cff07b3cf421b3ced88c3ced86e3cc639d3cbec5e3cb00413c8ec283c8e0203c861473c861223c7e3df3c790c13c7735f3c6d48c3c6d181,
  0x404b39b403ab234029aee401798f4017937400c819400901d3fac93b3fac8d03f9c1fd3f913c33f622573f232223efe1963efe1023edb3693eb73123ea71453ea71193ea70e13e95ab93e7f46e3e1bc863e16135,
  0x43099b642c2c8742bc06b42998b7424f237424e3af42254c4421bad9420d194420d10442011b741d60f241c5b4941c59a541b4b0f41a6bef41910b5417489c41119664111932407a48e405fbbc405a04e405a044,
  0x44c3bc9449cbc6449b83e4496bb04494bf5444097f440732243f60ba43eb84d43e103c43dcc9b43d748343d000643c5463439aac3439524f43849e9437fc2c43522e14351cb04351160432ec22431faab4309b38,
  0x4919a3b48c28bf48c289048c1c0c48c1b3d48c1a85489a16a4864468483597548052f54794a2b4767c6f46eb81746e0a5446a730c46380604611aed45d3ca0451b1914515866451540745151ae44d7ba344d703d,
  0x4b53bfc4b52c8a4b502d14b502674b388c84b2531b4b1dc114b1da724b1d9bb4b182454b12a3e4b129764b1291e4a6e91c4a6cbc44a0c35049ed8ac49ed86849c1aec49ba0f3497abf94977878494d492493e370,
  0x4e938434e820984e8205e4e7c3274e38ae24db32a14d9815b4d981274d92bbb4d5403b4ca18924c3a1344c1340b4c1333e4c0a2414c03c7a4bfcc274bddb984bc81234bc81014bbe2a94b8e80f4b8e80a4b87aea,
  0x50c4c31508d07f508b3c5506e269506aba1503f4c35021453500e9f64f9311a4f930dd4f7abea4f440164f4199a4f4192c4f2c2a64f1eb674f090574f090464efb46a4eccc974ecb4ba4eb14854eab9c74e93852,
  0x53ca38553b193d53b18d553aac8b539b28653613ff533d43753323f45317ac9530dc58529da615281b355263c4b5256834523daf0522217152213e851d40d851a138b5189ad3515d9e25148ca6514190a5121c75,
  0x5588cc055853395585283556fad0554d821552c06f54f69d454ec36354df2f654c1acb54c10b954c107154b4877549907454978b25481c015481b4f545a9dc543c2085416c515414a6853f4c5653e210d53dd1be,
  0x5829b87580994c580991457f3bbf57d425f57cc85b57a884057733e1575ba825753065574800e56f381456cdc9f56bdb72567bc67567b45d565eb6f5645c1456340d7562001055b1964559693155968f65591326,
  0x5a5624e5a4d0395a073ac59e494659e48e859d3bba59cabcf59c347359b38b459b3861599912e59893a55959106594a39759468ae590e2fd58eb02758b89bd58afb64586318758630f4585e2b15846ac75832474,
  0x5d3f1595d11ca55d059e55cfa1005cc782e5c9704f5c970485c7439f5c639da5c444705bfeb085bf60de5bb20eb5baba2f5ba49ff5b989435b989215b932475b6dc165b6d9a65b240975ad818c5ac89eb5a9ac3f,
  0x5f4c2815f4381c5f03aac5eda8885eb42395eac0155e8fc1c5e583005e459505e458db5e2bcbd5e280a75e280835d9f9ed5d9f41e5d974085d9727f5d971af5d848125d7e1775d7e1535d7a9d75d6a2135d430cc,
  0x623e91f622f3f66223c6b621025661f30c561dc17a61dc11d61642c26162822611f34b61144c160fd47d60cc2c160288a16022965600f0bd600f0726009b1c60022ff5fed3da5fe2a9d5fe19e05f7d9635f7d8f0,
  0x63cf92863c634663971df63869e7638049c635496b634d9fc633eb7e6316870630e98462fc12f62fc0f862ee97362ee95462e83d162da26262c4a7862c49ab62c1ab6629000762798c7627988562470c362470a0,
  0x65ffbb565e730365d71cd65cebe365ad82865a025b657d4546567bb3650a90764c39fb64a9a6364822c5647749a646caf2646bbd66450236644293a642f460640f02563faca163f00ce63e82b463d5a3363d3aa7,
  0x68631c5685db6e6842b106822c2668202bf68129d367e715267cb25a67b4496677c40d677c33a677c2846775ad76771951673dbd06731b7166f699d66db23466d01cf66c5a1a662731e662597c66222356609c5f,
  0x6b49a966b3609b6b0123c6ad93166ac8b606ac5c176ac5a7a6ac59a76a51bab6a1394f6a138df6a0c93e69fd3cd69d625869d522d69bbb4869bb9a8697b2e8696998368c829a68aec3e688e330688b3fe687fb3f,
  0x6f430506f4304c6f0b1d26ef5ac66ed28ad6ea23256e569d56e3c1bf6e2abfa6e272916da42216d904aa6d87b826d661156d442eb6d39a656cc432e6caeafb6c9c3d36c713546c4a9566c090c46bf43586b7c4b7,
  0x71779cc71774bf716ca2571611c37158053715804770e8a2670db30b70cd9a370c217470c20e470af02f7094a8d707535e706d30170388b66fe59d66fe38246fe0b786faac5a6f9b0ab6f9b06c6f7743c6f54bbe,
  0x74a3abe749742b746cbca7448bf3743e2e57434961742083373c9cab732ec3d732b9db72e405a72e246172c110e7280a3d7275ae4723541d720e2647206bb171c44a871bf02371ae42f71ac3c77195a5171882b5,
  0x777f20477513f876f69de76e739e76e13b276522a47640b9c760da5075f9c0575f9b4e75f9a7e75d700475bf20975b01c2756e2e6755c2b0754b32c75048fa750480174f5b8674d437474d189a74b4bdc74afb0d,
  0x79ed14d79a6259799da4b798c313798a03f7971430794bbd5792c0317927c3b790fb0678ca2ef78c6c4a78c324978b126078401a4782a94e7827ab3781f214781cb1977fc93377e701f77e09e377dda5277a01c9,
  0x7ddf2ca7dd52487dc3b187da80b87da80b07d4ea9e7cff2df7ce41827ce41127ccc8e27c2f3027bd8c727b622a57b402237b3a88d7b3a86a7b2e8c07a964c27a534697a2b8967a269fa79f32e079f10a379f1095,
  0x7feb1f97fa03797f953927f903317f5a3e67f5a3627f4d2a37f1ccb27f1a9707ee32957edc9ec7ed93737ed3a437ebc1977ea324d7e7b1207e6ab477e6a9a97e21ad67dfd2ae7dec3eb
]

private def fiberData70 : List ℕ := [
  0x2da02002be0a702be08302b993c029db560246c6f01b9c6a01aea0d018eb6d015abf4013f90e010fba5010911301090ec00c4b8000a908200a907a009b196009b102008e203008da600076357005b39c003c9c5,
  0x70f448070e177070e15306cc897064d83006331fd061acbd05e419905dca4705a098f05a0937058d4620560a6a04b591b049c316046f2590447a6604240250421bdb03f0a6803d24b50397b9f036901a03602a9,
  0x93cab80911001090636908f940908f6c0d08f6b3a08f6a8408d882d08b2ac308ac333088e178088e0e5082340708231ae082014e080ca160807c2a08041b807fa3de07d730007be9be07b30d2079a4b1072037b,
  0xb804420b75b110b71ac80b654600b34ac10b2fa530b2c90d0b0f47f0af93840a60a0c0a3aacd0a2ebdd0a083900a03c7009e696609e693209adad709a4315096d2ce0961a76095919109571a3094bc45093e237,
  0xcffb510cd0a930ccd3340ccb0260cc316c0cbb1b70ca8b4b0c919810c919160c4a1c80c1ab490c1a9a50c034120c033420c032750bf448d0bd6aed0bacc160bac9a60ba514f0ba50df0ba11620ba10f10b9aa2d,
  0xe8a9f30e843f80e65c890e0da460e008c30e008a00de49dd0ddac9f0dbca920db319c0da03e10d6c4950d6310b0d630d60d5a9950d5a95c0d569b20d55b5e0d3e97a0d3e91d0d2e0960d1cbe20d0d26e0d0d1bc,
  0x11e588a11b5b8f119b229119722a112bad91108a8f10833cc10762bc1075ac710692d51049c8a102dbf50ffc1ad0fcac460fb1c900f9ebb60f871cb0f43b6a0f201a00f020640ee510f0ee50ed0ed88f20ea9439,
  0x149a869146688e144609a143ccc21404858140484a13b937513adb8213a3b5d13a1bbe12fcb7412e0b9a12deb7612d52f212d286512d1a8d12c1c7c128a87812828d3126fa9f126a80f126a80a124a47511f1a51,
  0x168598916858f7168303116734a8161c3fd15fd21115f145e15bc368158941b158011a15800dd157f067157e4a2157595515758fb1568396152a28e14fa9fa14e742014e714114e0ab614b4afc14ad2aa149a8ca,
  0x192c920190507e190506318fdab318f40a518e386b18d732318c087c18a84a118a0282189e8b4189e8611861b461822a9e17dbb0817c513317bf03717880c91777c28177047e16f2b93169ab3b169a9b5169a800,
  0x1b793041b2a18d1b208321b0713f1aaca551a703a31a6231f1a564a01a374ac1a308331a268cb1a2686d1a171831a0415119da25819a13b2199c9eb199bc5d199581f198f817196b391196b1dc19624b41958a50,
  0x1e99c4c1e5a8bc1e5a8af1e441ef1e3b4991e1fbbc1e1e3bd1db7c021db79b01db69d71d8a17d1d8a1481d70c811d5b4361d23ab71ce79081cd01e41ccbca31c7d3551c573641bc1b921ba99861ba98e01ba1c65,
  0x20eab2f20d901420a4c29209cc7d208db6320889d32070a9b203ba4420214221fe08841fd92901fcf2491fce8ff1f501d41f4f9611f48b271f23a3f1ed516d1ed50cf1ece1571ece0fe1eb6be71eb29f91ea1c83,
  0x22d02fd22a696322a68f0227cb542272805225197c220898522088dc21e3a0a21caabe21c8ade21ac18721ac0f4219846e2194221218e1df2168b8e2142c7b21398bd213987221233c120f4bb120f214720f2122,
  0x2493bd6248e3c4247bc2d245f488245927824591ab2441838243a13b243a0d023fb2e623f998c23bf85723bf84623ab14a236e168236e130236d06623661c023572e1234da3b23409882340969232731223073a0,
  0x266a0de2651841263c49426228732615404261534c261528025ee81325ebb9925ae83b25619f625603ee25520b6251b01d24f719324f715e24f61b324f330c24e53af24dea4224c8ac924c4b6124c484f24c4848,
  0x28293a72825107282135028093ac27eb25a27d04be27cfacc27c509227c295627b507b27a343027820522782043276633f2747964271f9e1271248726f09cd26e0b7826cb1c426c832d26b9b26269f04d268bb62,
  0x29f998a29f996729f085929d943329b7478296b1ed29600c229600a4295192d2941c52292601b292494b292491029201a22917434291702b28f786028b1822289b12a289939728510fc283ab872838c50282fa99,
  0x2ca2a222c9b2e32c5aaba2c5109d2c4f2d32c1ec5c2c1cb8a2bff13a2b9f1a42b8f9da2b860f92b833d72b764bc2b4fa3c2b422e42b174402ae00a62a7f0b32a7f05d2a5c81c2a579352a3c4862a3234a2a08815,
  0x2fa7a962f544372f520022f4d2942f3fc662f37c192f1a0b22f0b03f2eccad82eca8102eb0a632e768292e483ab2e3ab982dec1d52ddd36e2dbf9522db702a2d6180e2d5090c2d358d92d1eb402cc41822cc4112,
  0x31a91de3190a45314817e31481443141337313b012311a83c31062a130f6ae530f345730dda5b30d99c930d42b030a41653091b07309187f30848393083310302a2f630163b93010c8c300e0772fac1312fac0f6,
  0x344185a343b2d6343319a343312c3414a4c340cc9233fd49e33f911833f501133f500933f0a2e33ee3d833cd2b233af1ee33812e8336b8213369c5933481f732e78bf32e7890328533131f0aa631c4c7931b049a,
  0x375f3c237403173731b77371037a37071ff366e1ea365caa2364d2c53631be8361340e360d2e936062ef35fdb0e35f64b33572a0b354d194354d10435408ae353b3fb35241fe348f1cc34888a9347fb35345e1fc,
  0x399a447397fc963940b1e393a1ce390faa038f101638efaae38b494338b492138b228c38a51ac3895a9d3861a4b3860c00385aa0637ce47637c04a737b128737ac92437ac90537a830d379e1293796b95378cb60,
  0x3c6dbc53c3aa1b3c27c2b3c268563c268423c160ba3bde24a3baa8243b5bb223af815b3af81273ac109f3ac10943a8b2153a760503a7604c3a692a53a584213a0e24f3a018e339f843e39eab6b39d905b39b7928,
  0x3fd037f3fb50343f5349d3f0ea083f09afa3ee9caa3edc17b3eb94233e1ec353e173c03def0703ddf1093ddf0d13dcf0ac3dcf0683d642283cfd2393cf28743cdeb673ccb35a3cca29c3cc5c0b3cc5b3e3c98bec,
  0x429fb30427bab9427095f426ab5b423309e423307642213a241fc4a541d4bb341d425d41cab94418a3ae4181cc14152938414c134411f07d411f05f40da48e40c8b0540a51cf405708f403aadd3ff6b813fe80b1,
  0x451e1d6450dc18450da79450d9aa44f0c6344e5ba944a791f4496415445aa13443ba5643fd1e743efa1c43c40c043b5a0243a90cd439a27b438728b434aa20432bac643261f0430c45f42e7b2042ccc3842b839d,
  0x487e2c2482ebbb48183c3480098b48008f547c083647a091c4767bb54761474470242446ebb0a46d4c5546c6414468db2c466e8b5465b3b8461dc1f461d20746064a945db23145d9bdf45d6a2745669e54527888,
  0x4b2134f4b0c89c4b04b704af031b4a97b034a4d0c54a279ca4a1644a4a0bbef4a0615a49f317549eb48049d62cb4992c264980160497337d4961a6b4938c49490bb43490ba6f48f281948ed37248e0bc648ba184,
  0x4dd8aa44dd08b84dd08b04d72b454d60c274d544544d3020e4cdaad14cc18284c8503e4c7a3da4c4faaf4c4d4914c478be4c24bd94c18bcb4bd18b74bcb1f14ba514d4b8ac0f4b810e24b251234b251014b21401,
  0x50f532150f242e506eaf3500a8eb50030c650030894fcb9fb4fae3244f543ca4f3b17f4f204984f1a9904f1a9364ef824d4ee43664ee1c4f4ec30ce4ebe4254e84b324e60a434e40c314e0982e4df39744df38e4,
  0x539dbe653532a753520e7533c1f4532b3aa532a9e353230a3532309552ff9f552f3bad52ddc6b529196a5289bed5231c2f51e889851e885e51d984551d908051c5c6451bab1a519814051780f3517043d50f6ae2,
  0x55a1bfe55952ff557eb5355643d1555f1a15547af95546432553c2545537b295529493550fb41550fa7454a921954a39d8548fcba5472352545c4a6545821a545190a543f0c154124c353f7ab553f0be053ab3c8,
  0x58b243f588e35f58819d058711c2586412f58640f8580b14c580b11457fe00d57fe00b57eac7a577f204577339b5732a3556ff99d5699ab1567eb1856362955630485560e27c55d182755b1a4855aba8a55a58ee,
  0x5cc23a85cb182c5cad1e25c9b3ea5c921265c921035c623065bfe25e5be532b5bd98d75bbb0a25bbb0755bb3bcd5b942a35b922f15b50adb5b2fbfa5b1e38b5adc2cf5ab32815a2880859ef3d359269e058dcbf1,
  0x5ed0b715eb84725ea59715e983895e963f65e8fa405e7a4415e424435e11af85e023ce5deeb255d7a2365d7846c5d768035d6b08c5d6b06e5d312f45cf61bf5cee4715cd635c5cd3c085cd3a7f5cd39af5cc9386,
  0x620c9d961f041161f027261f01bb61e42ca61b3a88618e13e611423d611202f60fb48b60a589b6075a976031cb960119f260101495feab735fe22f75fdf22f5fb0c695f86a325f673c75f361e95f272265f20af0,
  0x64a83286477a00646637c645f338645f1b66459b366427c5b6411a4e63a4a3063949396350b8563323b762caad062a3c0c62a3b3d62a3a8562701c66250319622943a6228417622827a62281a7621bb886212bf7,
  0x672a2da670ac9c66ed21266d3af566d300766c11e666b7ba46668a9166663146632a6c6613adf66112bd660bbd565bcabb65b821065b30da65a129a6576224655636f654aa69650402364cfb0164c225f64b92ec,
  0x6a37bcf6a1f9f86a1d25269ef40a69e02fb69da9c1697b444692a298691fc8f691f8816919a1e691128668d914668d90e868ca4c468a4a4168a1a3a689f19e6894c676867a776865b0b67da42c6762ba667362d2,
  0x6d04b8c6cfbca46cd8a1d6cc99706caf44e6ca5b486ca59a86c4ec1c6c04a146bf7a2c6bad3b46b6f22b6b0caeb6afb8a86afb8876af0ae06ace3c96aca1196aca0e16ab0a336aa208d6aa206a6a814826a6d3dc,
  0x6f4a8516f0405c6efab836ef53d46edf8fa6edec4b6ed21976ebebf36e952fe6e779d16e6ba896e3f43b6e28aad6e23a346e211d26e1d3fc6df70c86db5cb06da1c5a6d3db8d6d193ff6d179c76d0eb1d6d08477,
  0x7126261710b32e710abf970e4adc70db99b70db92b70dac5170a690670959e87088413708827170881b9707fa01702fbeb70173136ff71796fedb2a6fd04106fd03446fd02736fc1b596f9a4686f8f8a16f80b02,
  0x7354c56734c972730c41e7308be972dba5772d62a872bdcbb72b446172b2c5872974ad7284006727e06f726d8ea72498357229b79722203a7204b6c71ea35871cc1bd71b18b971b187171520ab715206c713d8e6,
  0x756cbf2753084e753084475128c7751288574f13e474c9a1f74924b7741fa387415ba1741216f74120d4740bc05740bb4e740ba7e73df47373deac073bb3d073a39ec73a089973a086273a080c73859157366bba,
  0x774811e772c0c4772191177024bf76f6caf76deb3c76de9b476be26276b0a09768f218768daab76881007683403768334d7674ae77662484765a16b762516e75e688675e687975d601e75a6aac756d453756cc9b,
  0x78f1c4d78d605378d604778d017378d015478bb81878ad0cc78a3c1a788d339788d283786da0f7850c6d77e195d77e192577c5cab778a942778a8e97763145775ea057752267774bab4774a054774a04b7748176,
  0x7b299597b199587b198fd7afda6d7ad91c37aad1987a9a0ef7a970557a8dbe37a7237e7a5383d7a4d0047a454b87a379807a14a2379dfcb279b68d879b43b07990b657978aea7976aee792f2657900bd278ff31c,
  0x7dc018e7da73477da71a97d873e57d8725c7d4239e7d3a8aa7d2c4c07d2513d7d250d57cd98937cbd2d47cb3c067cb3a7d7cb39b17c889507c888db7c5ea3e7c141db7be2a647bb34b67b8e2707b8e1ba7b85992,
  0x7ff72257ff64ae7f6f88b7f55b097f44b0f7f1b1177f132c47efebf07ec3abf7e9b99f7e808bb7e808917e72c1d7e660407e5ea177e5e0497e39bbf7e1d0ad7e0f43c7e00c977df292e
]

private def fiberData71 : List ℕ := [
  0x1e4a8001d83f701c911301c90ec019b47c018dc89016e83e014e83c014482801432540137b06013487d013485f0128c500126c5d00ab9800099c560085c0c0085b3d0085a85005b46e00510a900140530014047,
  0x4001f403d33aa03b1a5f03a445703620c503593a8033d2ae031bca702cdb2c02be2ee028bb510288be70286b1a0269c670255a1f02554910248a0a0238cb2020f972020f21101eea6c01e8b5401e4c0401e4b4c,
  0x6993c006582880642b6b0629b620616420060198706018f405e144f05d63c305cb96005aab85058dcb6057242905701fb050f82d050e25a04c7b9004ac1ef04799cc046fbee041cb6304109cf04108570410846,
  0x98f482096bb92095e12a093dc21090d01308c287f08a698408963da089595008958db087ca440876b7808463b208408e60833b2e08052e807a482e073a80e071c1c0071b10607114750703bce06f521306b52e3,
  0xc9e31b0c5125d0c4b3650c20adb0bb90230b701c10b601420b600e90b5529e0b488a80b488870b398b10adf3d10ac8a3e0ab31940ab31040a9abb00a85a580a7b1de0a3f11c09f1c6609de97109c2ba4099944b,
  0xea51f80e9e8d20e878550e839490e79ace0e6dc630e69cbe0e5c93c0e0e9da0e0d82a0dad0bd0dad0720d700da0d6f2e90d6217d0d621480d4d15f0d314800d0a8580d0a84a0d012b80cf0bf60cc8b760cb3b53,
  0x11f347211cf10b11cf0d61182221117b33510d804f10d804810c584510a93ad10a81b7109ba9a1031aa010038a210038750fe5be60fdd9390fca82f0fc7ac40f683d90f3bb6d0f2a8f20f299070f068240eb0220,
  0x15139611510c2a150daf514f8a9c14d92461476ae6144238c140b3f3140241e13e932713e542e13a996c138ead71335cc0132f309130199f12cdb5a12be31d12a2216129c22a128aaaf12122d512114191201a51,
  0x17b512117913b5173d9f61713b3416f5b5216df033169f359169bc8e1692217167a054167a04b1643305163e3fa163b8a61618c8b161693d16168d515ef05615ef04215e72d815c711715a02911544c1b151b878,
  0x19e832919cc82c1974308197287319573161946a8c192bad019260031910c9518fd2a518f99d418e7a4c18df3c718c1037189da01189d35c188293e186eb14182887e18288631827c1c18224a11809bc417b5143,
  0x1c7b2da1c768201c56b121c3f0b71bac9f91ba545a1b4935e1b4520b1b3e37c1b1a2471afe8c01af82301ad5a061a762191a6b9a41a6b8cc1a508661a4f4771a3d93a1a2e2d41a0c3e81a0382619f1c2219ee2bd,
  0x1f2dad61f2cb711eca1891eca0f71ebe8c11e939411e86b601e7e05a1e4e3331e2ac5e1e1eb2f1e1b9571e1b8fe1de43a11dcf0171dc385c1db949b1d499511d34bb61d2d8271cea19e1cda8a51cd723d1ccfabb,
  0x216f14421440072137a5521133ff20e542720bfb7320aa1922080b3f2046ad9203885b200fc401fe89ee1fc84021fc81b01fa98ac1fa98681f8c00d1f8c00b1f7f0b51f7d2b01f50aad1f4d8101f46a861f3bbd8,
  0x23f1a6f23ef49823eb9a223d422423b5c2623a1af92372bdc2355084235198623518e022f71fd22ecc74227222322582a92251952223201f2213478220f2f2220599821eabed21e408d21e406a21a6b8d216f17e,
  0x25b4311259c300258d2562585b25258346a256a4ab255e26d25224362521b392521a8325144682512a82250636824aaba924a9a2c24839be247929d2474265247007424553fc243f2c5243aae7241b9e123f1b43,
  0x278f8222786029276e319275b0e327483562738a9827103c827100fc26f8b2d26bdbab26a0cbf2696a3926839e926770d8266f01b2654a3c264d95a2608a9225fb2ab25f3c0925dc94625dc8e825cdc8125c71d8,
  0x2b548902b4a3172aeb9c42ac8ad32ac23822abd10d2aad1992a7a4522a58a4229d928f299cc922967c4529463ba292aa0228fb40728fb1ae283d1eb2816036280b418280b279280b1aa27fd20827cf4352796bbf,
  0x2e48b0f2e014062e0127d2e011b12ded1f52ddb0f92dd20162dcaa532d8db912d5b0ca2d5b0692d310972d090492cf4a372c603dd2c12af62bd84382b884732b69aac2b5e3c52b5a28e2b5992d2b5806f2b548bf,
  0x311d14030f8380306009e306007630513e1301c04e301c044301844830112992fe08302fdc90c2fdc8602fa92eb2f708052f609d62f4b31e2f370aa2f18a382ef819c2ed7bd02ed6c932ebea1e2eaebaf2eaa080,
  0x3401a3533ff33833ff1b633ef214339312f33930f833903d43386be4337ab50333714e32ef88832d60ee329eb133287be232652b93257050325704c324e1f731fac4a31f324831d8c6f31a01353161ca231311ac,
  0x37033d2368f310368b1f3365b2ed362432236040bb360409135f84c335ec31f35b4499359ec37356e9c8354f947354f92235482a435199f134ecb8134e5cb534d49ca344b95d344b92534482b534312c0340c2ea,
  0x39d120739862bf39600393951c9e392b3b13910aa2390619738fb44238f916838f913038ed01d38c8c4138ae1ff385298d384703f3828caf382615b382612737ebc2837c7ca437c50c637c508937ac1ec3740034,
  0x3bd24173bd227a3bd21a73bb60323bacc143b9e8123b82b463b412b73b3c18a3b3c1673b34b0d3adaadc3abc8b93abc8713aa14bc3a702953a6ac9d3a6a4ae3a68a643a4d18e3a2eb703a1a1383a0f39439e0cac,
  0x3f2524a3efdc6d3ea2c9f3e6b1d03e5206b3e5027c3e4d8b83e4d8b03dfb3e03d66b0b3d3b0923d0e2603d0597f3cf14a93ceec233cd89553cd88fb3cb4ca03ca3a043c7f2333c51a0c3c1d9d13c122b43c0f064,
  0x401ca77400fa1d3ff99933ff995e3ff241a3fec9ed3fd82313fb7bf83fb23b43f9f0513f8e0a33f8e0953f890993f890623f772c73f748c43f548d73f548ce3f548523f548433f5447d3f4e2493f459633f458f0,
  0x426527242651bb4261019425f2ec4256a5942521a3424ec4641ad1d2418aa2f4171c54416300f416300a40f2245407c182407c112406dac1406a40d406a33a406a284405793140578f640492dd4045a2d402021a,
  0x43f909443e93cd43e390e43e32fc43db8ef43d5aef43d33204393ab24376bd543543154354173435415442fc3eb42faa1042ee49442e446442cd1e642c4a3b429aa094293990429393642843304283b4a4265411,
  0x45e60af45d5bcc45cdbbc45a545f459d25b459bba0457ba6b454a30c45471dc452d2ff4528b2844f3c3c44efc1644ef9a6449a16444958ff4493abc448708e446aa284468b83446029444279e8440029f43f909f,
  0x47f3ae247d31bf47cf956479f263478847b477b24d476bac84758011475800947502f3472481846f6c8d46b641346b627146b61b946ac40846ac27f46ac1af46568ba462e9c246132cf460698f460693745e60bc,
  0x4acb2704acb1ba4aac0014a472c64a3e91f4a321df49cbb9349c6a8149b193f49a8b3649a8aba4981acc493928a492242d491b911491322948f943148b397a48b391d488c4b048631d5483d985483d8dc482e205,
  0x4db8b074d9983a4d613844d542f04d233fd4d132524cd2b6f4c7e2404c7a3a64c1ba964c0b0c84bf7a2b4bd6b374bd4b184ba31c64b844254b839e24b732904b6a2fe4b61c904b619284b38b9e4af79764af791e,
  0x4f631754f239744f238e44f212934f19a874f13cc44f083954ee93414ee92744ee58eb4ee54054ee534e4ee527e4ee01c74ecc88b4eb983b4e7aad14e4cc844e473ac4de514c4de51144dd843a4dd737a4dc217b,
  0x51fcb7f51f83f951ed87051acc585189bc95157a3a515626250e1a7850e19ab50d689650be93b50be8d05090b0a50752e5506bc55502fc304ff4a034fdf4aa4fceadf4fcda224f8510f4f850ed4f643884f642e0,
  0x54eca6154bd34b54b497054b001e54a2b9b54619815461916541cca553fd94b53fd91053c740053b6bf153b6aa6538620d535f1cb534c098534c05e53361b252d62de52c0c3252a316d52a30cf526a9d35269443,
  0x57991015747b2a57323de5715acd570b3f457071c356dfc3b568ca345677c875674af85674a575672008566e4495660134563781a561ba1855f12fd55d3bb955b31c5557591b552f3ea5529b6e552690a5518c69,
  0x5a6e38f5a662e45a5e1f05a4bb2b59f63cf59ca3e559c595859c58fd59b4b03590015958c4433589b46258953df587d22758683bb5853358582b268582acb458192fa57f2b7257d0c4457a9a12579db555799123,
  0x5d30b3e5cbc40a5c6bc2f5c3d9e35c19a5c5c080c75c080855bfa12e5bd408a5bc88e75bc4ab15bbb39d5b8d8c35b8d8a05b613a75b5583d5b2442c5b15aaa5b0ab5b5b00c0f5abe9fc5a9f2665a9cbbd5a6f3fb,
  0x5f6d20f5f511f25f473b35eeb94a5eb68065e8509c5e7e1cd5e7ac975e5b0155de59db5dddc965ddb2be5dce1625dce0f15dbb81c5d8f0a75d8f0835d734125d733425d732755d4d3d75d45b235d3c43d5d30c0b,
  0x618896a615d403615d34d61562366153331613382b611518c6111241610eb26610713360fc91860f714d60f43fe60d4afb60aec8a608b995608b95c605e37b601b08c601b06e60184835fa31fa5f75cb15f72b96,
  0x6473a89644134964411a56422b5763ebb6163e212063cf16e637fab6636b47a633b21b632bb8e62edb8762e348c62b008262b007a62ab3db628c1e562790d3621628b61d71e461d1c6161b14c1619f9a1619487c,
  0x670717966f63e366c6a6e66c69bc66af12466af105667c988667c969667034766701a9666a8be6652865664426965b092665b090365aa00c65998d965792f76561ac2655a3f0653139f64fd9d964ec38a647b09b,
  0x68f7aca68c807b68c1ae168c1a4f68c1a2568bc43e687c9fe68638de683892968344a3682f377680c9bd68073e967f1bca67e33ae67cc32167b646b6782bf2675b89a675a1dd67423a5673d3ef67320b2672349a,
  0x6b659b86b2d44c6b040ad6afc27b6a8d96f6a8d8d46a49a1c6a4333b6a431b56a261096a260d169f405969f137d69934866992374698b802697ac1f6971b9c696d9086929488690d086690d0796907af46902424,
  0x6e0ca3f6dadc4d6da52cb6d9dbc26d963986d7f35f6d7abc66d25b016cec31c6cc11156cae25e6c869a06c6936c6c5b9e06c468a16c3a0f36c192a76c17b676c079916c029776c029536bc326a6b95a156b93c34,
  0x70ae20e70643d6705544e703bbb7702f8ae702a4b370163696fea8b46fea8616fd02006f899c96f6c3d36f68c016f68b4f6f288316f14a266ec899d6eb2b866e91b666e8c8416e54b456e3e8936e2b2b36e273a2,
  0x72de85d726c91a726c8dd7226840722511972250e1721da977214835720a9d771f00cb71f006d71efc5171e30b671d917c71ce2c371c282171c114571aaa67713fc7671274b7710c18b710c0f570ce25070bb47e,
  0x75b88ab75b886c7582165755802575200c9751cc5b750a3b8748abbe746e465745f49c745ccbd7437b40743636a741d9b373f718373e814f73e80df73a4c59736480073634a67341bc17339cb873324c272de8b3,
  0x78ab86778679ad786516b781e838781e196781e10277d84bb77d7cb977ae100775d39977450ea772e966772e9327710c5c770c29b76eea4376c6aa176c2b4876c29a876c1c7976b84537660b247626cad75b9b0e,
  0x7a4e28d7a2d0817a2922e79f637e79ef24b79e619b79e612b79cf8e279c100479a348f799da3279924a8798f99a798f92c796fc39796b9e77953c85794f302794c38b7944c2b7935a76791cba37911ac978c4471,
  0x7db68777d2008f7d09c107d09b447d09a737cbdc7f7c853047c7ccba7c4f1ea7bfb0147bf34477b9e3757b55b797b529787b528e57b36b327aee2f17aec09d7ae333c7ae31b47adb2a37a77c707a7204d7a64415,
  0x7fc30fa7fa7b9a7f99b897f942d27f8841d7f76bcb7f32aa87f29bf57efa1ce7edba4e7e914607e8c3ec7e81c6c7e81c3f7e81c0e7e348c27e348a47e110cd7dfd3977dfc35d7dd8b64
]

private def fiberData : Array (List ℕ) := #[
  fiberData0, fiberData1, fiberData2, fiberData3, fiberData4, fiberData5, fiberData6, fiberData7, fiberData8, fiberData9, fiberData10, fiberData11, fiberData12, fiberData13, fiberData14, fiberData15, fiberData16, fiberData17, fiberData18, fiberData19, fiberData20, fiberData21, fiberData22, fiberData23, fiberData24, fiberData25, fiberData26, fiberData27, fiberData28, fiberData29, fiberData30, fiberData31, fiberData32, fiberData33, fiberData34, fiberData35, fiberData36, fiberData37, fiberData38, fiberData39, fiberData40, fiberData41, fiberData42, fiberData43, fiberData44, fiberData45, fiberData46, fiberData47, fiberData48, fiberData49, fiberData50, fiberData51, fiberData52, fiberData53, fiberData54, fiberData55, fiberData56, fiberData57, fiberData58, fiberData59, fiberData60, fiberData61, fiberData62, fiberData63, fiberData64, fiberData65, fiberData66, fiberData67, fiberData68, fiberData69, fiberData70, fiberData71
]
-- END GENERATED fibers

private def checkChartRow (row : Chart_B6) : Bool :=
  let n := 4 ^ row.dim
  row.checkCoordinates && (if row.dim = 4 then
    (List.range 32).all fun block => row.checkRange (8 * block) 8
  else
    row.checkRange 0 n)

private theorem checkChartRow_sound {row : Chart_B6} {l c : ℕ} (hl : l < 4 ^ row.dim)
    (hc : c < crossCount row.dim) (h : checkChartRow row = true) :
    row.checkCoordinates = true ∧ row.checkAt l c = true := by
  obtain ⟨hcoords, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨hcoords, ?_⟩
  by_cases hd : row.dim = 4
  · have hs : l / 8 < 32 := by rw [hd] at hl; omega
    have hh : (List.range 32).all (fun block => row.checkRange (8 * block) 8) = true := by
      simpa [hd] using h
    have hb := List.all_eq_true.mp hh _ (List.mem_range.mpr hs)
    exact List.all_eq_true.mp (List.all_eq_true.mp hb l (List.mem_range'_1.mpr (by omega)))
      c (List.mem_range.mpr hc)
  · have hb : row.checkRange 0 (4 ^ row.dim) = true := by
      simpa [hd] using h
    exact List.all_eq_true.mp (List.all_eq_true.mp hb l (List.mem_range'_1.mpr (by omega)))
      c (List.mem_range.mpr hc)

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

private theorem matchEntry_sound (m : Measurement_B6) (row : Row)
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
      (∀ w ∈ codes3, (direction (measurementArray[i]!.proj (ray w)), w) ∈ entries) ∧
      fiberCheck entries = true := by
  let rows := unpackRows fiberData[i]!
  let entries := entriesOf rows
  dsimp only [checkMeasurementIndex] at h
  obtain ⟨hh, hf⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp hh
  have hm : indexMask rows = 2 ^ 1221 - 1 := beq_iff_eq.mp hc
  refine ⟨entries, ?_, hf⟩
  intro w hw
  obtain ⟨hj, hjw⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp codeAtlas_complete _ hw)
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

-- BEGIN GENERATED fiber checks
private theorem verifiedFiber0 : checkMeasurementIndex 0 = true := by decide +kernel
private theorem verifiedFiber1 : checkMeasurementIndex 1 = true := by decide +kernel
private theorem verifiedFiber2 : checkMeasurementIndex 2 = true := by decide +kernel
private theorem verifiedFiber3 : checkMeasurementIndex 3 = true := by decide +kernel
private theorem verifiedFiber4 : checkMeasurementIndex 4 = true := by decide +kernel
private theorem verifiedFiber5 : checkMeasurementIndex 5 = true := by decide +kernel
private theorem verifiedFiber6 : checkMeasurementIndex 6 = true := by decide +kernel
private theorem verifiedFiber7 : checkMeasurementIndex 7 = true := by decide +kernel
private theorem verifiedFiber8 : checkMeasurementIndex 8 = true := by decide +kernel
private theorem verifiedFiber9 : checkMeasurementIndex 9 = true := by decide +kernel
private theorem verifiedFiber10 : checkMeasurementIndex 10 = true := by decide +kernel
private theorem verifiedFiber11 : checkMeasurementIndex 11 = true := by decide +kernel
private theorem verifiedFiber12 : checkMeasurementIndex 12 = true := by decide +kernel
private theorem verifiedFiber13 : checkMeasurementIndex 13 = true := by decide +kernel
private theorem verifiedFiber14 : checkMeasurementIndex 14 = true := by decide +kernel
private theorem verifiedFiber15 : checkMeasurementIndex 15 = true := by decide +kernel
private theorem verifiedFiber16 : checkMeasurementIndex 16 = true := by decide +kernel
private theorem verifiedFiber17 : checkMeasurementIndex 17 = true := by decide +kernel
private theorem verifiedFiber18 : checkMeasurementIndex 18 = true := by decide +kernel
private theorem verifiedFiber19 : checkMeasurementIndex 19 = true := by decide +kernel
private theorem verifiedFiber20 : checkMeasurementIndex 20 = true := by decide +kernel
private theorem verifiedFiber21 : checkMeasurementIndex 21 = true := by decide +kernel
private theorem verifiedFiber22 : checkMeasurementIndex 22 = true := by decide +kernel
private theorem verifiedFiber23 : checkMeasurementIndex 23 = true := by decide +kernel
private theorem verifiedFiber24 : checkMeasurementIndex 24 = true := by decide +kernel
private theorem verifiedFiber25 : checkMeasurementIndex 25 = true := by decide +kernel
private theorem verifiedFiber26 : checkMeasurementIndex 26 = true := by decide +kernel
private theorem verifiedFiber27 : checkMeasurementIndex 27 = true := by decide +kernel
private theorem verifiedFiber28 : checkMeasurementIndex 28 = true := by decide +kernel
private theorem verifiedFiber29 : checkMeasurementIndex 29 = true := by decide +kernel
private theorem verifiedFiber30 : checkMeasurementIndex 30 = true := by decide +kernel
private theorem verifiedFiber31 : checkMeasurementIndex 31 = true := by decide +kernel
private theorem verifiedFiber32 : checkMeasurementIndex 32 = true := by decide +kernel
private theorem verifiedFiber33 : checkMeasurementIndex 33 = true := by decide +kernel
private theorem verifiedFiber34 : checkMeasurementIndex 34 = true := by decide +kernel
private theorem verifiedFiber35 : checkMeasurementIndex 35 = true := by decide +kernel
private theorem verifiedFiber36 : checkMeasurementIndex 36 = true := by decide +kernel
private theorem verifiedFiber37 : checkMeasurementIndex 37 = true := by decide +kernel
private theorem verifiedFiber38 : checkMeasurementIndex 38 = true := by decide +kernel
private theorem verifiedFiber39 : checkMeasurementIndex 39 = true := by decide +kernel
private theorem verifiedFiber40 : checkMeasurementIndex 40 = true := by decide +kernel
private theorem verifiedFiber41 : checkMeasurementIndex 41 = true := by decide +kernel
private theorem verifiedFiber42 : checkMeasurementIndex 42 = true := by decide +kernel
private theorem verifiedFiber43 : checkMeasurementIndex 43 = true := by decide +kernel
private theorem verifiedFiber44 : checkMeasurementIndex 44 = true := by decide +kernel
private theorem verifiedFiber45 : checkMeasurementIndex 45 = true := by decide +kernel
private theorem verifiedFiber46 : checkMeasurementIndex 46 = true := by decide +kernel
private theorem verifiedFiber47 : checkMeasurementIndex 47 = true := by decide +kernel
private theorem verifiedFiber48 : checkMeasurementIndex 48 = true := by decide +kernel
private theorem verifiedFiber49 : checkMeasurementIndex 49 = true := by decide +kernel
private theorem verifiedFiber50 : checkMeasurementIndex 50 = true := by decide +kernel
private theorem verifiedFiber51 : checkMeasurementIndex 51 = true := by decide +kernel
private theorem verifiedFiber52 : checkMeasurementIndex 52 = true := by decide +kernel
private theorem verifiedFiber53 : checkMeasurementIndex 53 = true := by decide +kernel
private theorem verifiedFiber54 : checkMeasurementIndex 54 = true := by decide +kernel
private theorem verifiedFiber55 : checkMeasurementIndex 55 = true := by decide +kernel
private theorem verifiedFiber56 : checkMeasurementIndex 56 = true := by decide +kernel
private theorem verifiedFiber57 : checkMeasurementIndex 57 = true := by decide +kernel
private theorem verifiedFiber58 : checkMeasurementIndex 58 = true := by decide +kernel
private theorem verifiedFiber59 : checkMeasurementIndex 59 = true := by decide +kernel
private theorem verifiedFiber60 : checkMeasurementIndex 60 = true := by decide +kernel
private theorem verifiedFiber61 : checkMeasurementIndex 61 = true := by decide +kernel
private theorem verifiedFiber62 : checkMeasurementIndex 62 = true := by decide +kernel
private theorem verifiedFiber63 : checkMeasurementIndex 63 = true := by decide +kernel
private theorem verifiedFiber64 : checkMeasurementIndex 64 = true := by decide +kernel
private theorem verifiedFiber65 : checkMeasurementIndex 65 = true := by decide +kernel
private theorem verifiedFiber66 : checkMeasurementIndex 66 = true := by decide +kernel
private theorem verifiedFiber67 : checkMeasurementIndex 67 = true := by decide +kernel
private theorem verifiedFiber68 : checkMeasurementIndex 68 = true := by decide +kernel
private theorem verifiedFiber69 : checkMeasurementIndex 69 = true := by decide +kernel
private theorem verifiedFiber70 : checkMeasurementIndex 70 = true := by decide +kernel
private theorem verifiedFiber71 : checkMeasurementIndex 71 = true := by decide +kernel

private theorem fiberChecked (i : ℕ) (hi : i < measurements.length) :
    checkMeasurementIndex i = true := by
  change i < 72 at hi
  interval_cases i
  · exact verifiedFiber0
  · exact verifiedFiber1
  · exact verifiedFiber2
  · exact verifiedFiber3
  · exact verifiedFiber4
  · exact verifiedFiber5
  · exact verifiedFiber6
  · exact verifiedFiber7
  · exact verifiedFiber8
  · exact verifiedFiber9
  · exact verifiedFiber10
  · exact verifiedFiber11
  · exact verifiedFiber12
  · exact verifiedFiber13
  · exact verifiedFiber14
  · exact verifiedFiber15
  · exact verifiedFiber16
  · exact verifiedFiber17
  · exact verifiedFiber18
  · exact verifiedFiber19
  · exact verifiedFiber20
  · exact verifiedFiber21
  · exact verifiedFiber22
  · exact verifiedFiber23
  · exact verifiedFiber24
  · exact verifiedFiber25
  · exact verifiedFiber26
  · exact verifiedFiber27
  · exact verifiedFiber28
  · exact verifiedFiber29
  · exact verifiedFiber30
  · exact verifiedFiber31
  · exact verifiedFiber32
  · exact verifiedFiber33
  · exact verifiedFiber34
  · exact verifiedFiber35
  · exact verifiedFiber36
  · exact verifiedFiber37
  · exact verifiedFiber38
  · exact verifiedFiber39
  · exact verifiedFiber40
  · exact verifiedFiber41
  · exact verifiedFiber42
  · exact verifiedFiber43
  · exact verifiedFiber44
  · exact verifiedFiber45
  · exact verifiedFiber46
  · exact verifiedFiber47
  · exact verifiedFiber48
  · exact verifiedFiber49
  · exact verifiedFiber50
  · exact verifiedFiber51
  · exact verifiedFiber52
  · exact verifiedFiber53
  · exact verifiedFiber54
  · exact verifiedFiber55
  · exact verifiedFiber56
  · exact verifiedFiber57
  · exact verifiedFiber58
  · exact verifiedFiber59
  · exact verifiedFiber60
  · exact verifiedFiber61
  · exact verifiedFiber62
  · exact verifiedFiber63
  · exact verifiedFiber64
  · exact verifiedFiber65
  · exact verifiedFiber66
  · exact verifiedFiber67
  · exact verifiedFiber68
  · exact verifiedFiber69
  · exact verifiedFiber70
  · exact verifiedFiber71
-- END GENERATED fiber checks

-- BEGIN GENERATED chart checks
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
private theorem verifiedCharts12 : chartsPart12.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts13 : chartsPart13.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts14 : chartsPart14.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts15 : chartsPart15.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts16 : chartsPart16.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts17 : chartsPart17.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts18 : chartsPart18.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts19 : chartsPart19.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts20 : chartsPart20.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts21 : chartsPart21.all checkChartRow = true := by decide +kernel
private theorem verifiedCharts22 : chartsPart22.all checkChartRow = true := by decide +kernel

private theorem fullBlock0 : fullChart.checkRange 0 8 = true := by decide +kernel
private theorem fullBlock1 : fullChart.checkRange 8 8 = true := by decide +kernel
private theorem fullBlock2 : fullChart.checkRange 16 8 = true := by decide +kernel
private theorem fullBlock3 : fullChart.checkRange 24 8 = true := by decide +kernel
private theorem fullBlock4 : fullChart.checkRange 32 8 = true := by decide +kernel
private theorem fullBlock5 : fullChart.checkRange 40 8 = true := by decide +kernel
private theorem fullBlock6 : fullChart.checkRange 48 8 = true := by decide +kernel
private theorem fullBlock7 : fullChart.checkRange 56 8 = true := by decide +kernel
private theorem fullBlock8 : fullChart.checkRange 64 8 = true := by decide +kernel
private theorem fullBlock9 : fullChart.checkRange 72 8 = true := by decide +kernel
private theorem fullBlock10 : fullChart.checkRange 80 8 = true := by decide +kernel
private theorem fullBlock11 : fullChart.checkRange 88 8 = true := by decide +kernel
private theorem fullBlock12 : fullChart.checkRange 96 8 = true := by decide +kernel
private theorem fullBlock13 : fullChart.checkRange 104 8 = true := by decide +kernel
private theorem fullBlock14 : fullChart.checkRange 112 8 = true := by decide +kernel
private theorem fullBlock15 : fullChart.checkRange 120 8 = true := by decide +kernel
private theorem fullBlock16 : fullChart.checkRange 128 8 = true := by decide +kernel
private theorem fullBlock17 : fullChart.checkRange 136 8 = true := by decide +kernel
private theorem fullBlock18 : fullChart.checkRange 144 8 = true := by decide +kernel
private theorem fullBlock19 : fullChart.checkRange 152 8 = true := by decide +kernel
private theorem fullBlock20 : fullChart.checkRange 160 8 = true := by decide +kernel
private theorem fullBlock21 : fullChart.checkRange 168 8 = true := by decide +kernel
private theorem fullBlock22 : fullChart.checkRange 176 8 = true := by decide +kernel
private theorem fullBlock23 : fullChart.checkRange 184 8 = true := by decide +kernel
private theorem fullBlock24 : fullChart.checkRange 192 8 = true := by decide +kernel
private theorem fullBlock25 : fullChart.checkRange 200 8 = true := by decide +kernel
private theorem fullBlock26 : fullChart.checkRange 208 8 = true := by decide +kernel
private theorem fullBlock27 : fullChart.checkRange 216 8 = true := by decide +kernel
private theorem fullBlock28 : fullChart.checkRange 224 8 = true := by decide +kernel
private theorem fullBlock29 : fullChart.checkRange 232 8 = true := by decide +kernel
private theorem fullBlock30 : fullChart.checkRange 240 8 = true := by decide +kernel
private theorem fullBlock31 : fullChart.checkRange 248 8 = true := by decide +kernel

private theorem fullBlock (i : ℕ) (hi : i < 32) :
    fullChart.checkRange (8 * i) 8 = true := by
  interval_cases i
  · exact fullBlock0
  · exact fullBlock1
  · exact fullBlock2
  · exact fullBlock3
  · exact fullBlock4
  · exact fullBlock5
  · exact fullBlock6
  · exact fullBlock7
  · exact fullBlock8
  · exact fullBlock9
  · exact fullBlock10
  · exact fullBlock11
  · exact fullBlock12
  · exact fullBlock13
  · exact fullBlock14
  · exact fullBlock15
  · exact fullBlock16
  · exact fullBlock17
  · exact fullBlock18
  · exact fullBlock19
  · exact fullBlock20
  · exact fullBlock21
  · exact fullBlock22
  · exact fullBlock23
  · exact fullBlock24
  · exact fullBlock25
  · exact fullBlock26
  · exact fullBlock27
  · exact fullBlock28
  · exact fullBlock29
  · exact fullBlock30
  · exact fullBlock31

private theorem fullChartChecked : fullChartList.all checkChartRow = true := by
  have hc : fullChart.checkCoordinates = true := by decide +kernel
  have hd : fullChart.dim = 4 := rfl
  have hrange : ((List.range 32).all fun i => fullChart.checkRange (8 * i) 8) = true :=
    List.all_eq_true.mpr fun i hi => fullBlock i (List.mem_range.mp hi)
  have hrow : checkChartRow fullChart = true := by
    simpa only [checkChartRow, hc, ite_eq_left hd, Bool.true_and] using hrange
  simpa only [fullChartList, List.all_cons, List.all_nil, Bool.and_true] using hrow

private theorem chartPartsChecked : charts.all checkChartRow = true := by
  simp only [charts, List.all_append, fullChartChecked,
    verifiedCharts0, verifiedCharts1, verifiedCharts2, verifiedCharts3, verifiedCharts4, verifiedCharts5, verifiedCharts6, verifiedCharts7, verifiedCharts8, verifiedCharts9, verifiedCharts10, verifiedCharts11, verifiedCharts12, verifiedCharts13, verifiedCharts14, verifiedCharts15, verifiedCharts16, verifiedCharts17, verifiedCharts18, verifiedCharts19, verifiedCharts20, verifiedCharts21, verifiedCharts22, Bool.and_self]
-- END GENERATED chart checks

private def admittedCuts : Finset (Cut 3) :=
  (measurements.map Measurement_B6.cut).toFinset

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
    have chk := checkChartRow_sound (row := row) (l := l) (c := c)
      (hd.symm ▸ List.mem_range.mp hl) (hd.symm ▸ List.mem_range.mp hc)
      (List.all_eq_true.mp chartPartsChecked _ hr)
    have hpbound : p.length < 5 := by
      have hb := (List.mem_sublists.mp hp).length_le
      rw [List.length_finRange] at hb
      omega
    obtain ⟨m, hm, hfix⟩ := checkAt_sound (hd.symm ▸ hpbound)
      (hd.symm ▸ List.mem_range.mp hl) (hd.symm ▸ List.mem_range.mp hc)
      chk.1 chk.2 (by rw [hd, hco']; exact he)
    exact (hu.2 m.cut (List.mem_toFinset.mpr (List.mem_map_of_mem hm)) hfix).elim

private def columnSupport : Finset (Fin 16) := support4 (cols4 0) ∪ support4 (cols4 1)

private theorem columnSupport_card : columnSupport.card = 16 := by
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

theorem O2M3.branch_6_certificate  :
    let cols := branchColumns (256 : F) (6 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4 := by
  refine ⟨admittedCuts, ?_, noCoverRemaining⟩
  intro cut hcut
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcut)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  obtain ⟨entries, he, hf⟩ := checkedEntries i (fiberChecked i hi)
  rw [getElem!_pos measurementArray i hi] at he
  exact goodMeasurement_sound (List.all_eq_true.mp allMeasurementsGood _ (List.getElem_mem hi))
    entries he hf
