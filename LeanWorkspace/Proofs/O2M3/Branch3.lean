import LeanWorkspace.Proofs.O2M3.Defs
import LeanWorkspace.Proofs.O2M3.AnchorSpan

open O2 Matrix
open scoped BigOperators

namespace O2M3

open O2M2 (point quotientPair)

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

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

private def restore (s : List F) : Ket F 3 := fun x => s[bitIndex x]!

private theorem restore_sample (u : Ket F 3) : restore (sample u) = u := by
  funext x
  obtain ⟨i, rfl⟩ := points3 x
  have hi : ∀ i : Fin 8, bitIndex (point (n := 3) i.val) = i.val := by decide +kernel
  exact (congrArg (fun j => (sample u)[j]!) (hi i)).trans (read_sample u i)

private def lead (s : List F) : F := (s.find? (· != 0)).getD 0

private def normalize (s : List F) : List F := s.map ((lead s)⁻¹ * ·)

private theorem nonzero_lead {u : Ket F 3} (hu : u ≠ 0) : lead (sample u) ≠ 0 := by
  unfold lead
  cases h : (sample u).find? (· != 0) with
  | none =>
    have hzero : u = 0 := by
      funext x
      obtain ⟨i, rfl⟩ := points3 x
      rw [← read_sample u i]
      have hm : (sample u)[i.val]! ∈ sample u := by
        rw [read_sample]
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      simpa using List.find?_eq_none.mp h _ hm
    exact (hu hzero).elim
  | some a =>
    change a ≠ 0
    have ha : (a != 0) = true := List.find?_some (p := fun z : F => z != 0) h
    exact bne_iff_ne.mp ha

private theorem sample_smul (c : F) (u : Ket F 3) :
    sample (c • u) = (sample u).map (c * ·) := by
  simp [sample, Pi.smul_apply, smul_eq_mul]

private theorem normalize_sample_smul (c : F) (hc : c ≠ 0) (u : Ket F 3) :
    normalize (sample (c • u)) = normalize (sample u) := by
  have hlead : lead (sample (c • u)) = c * lead (sample u) := by
    unfold lead
    rw [sample_smul, List.find?_map]
    have hpred : ((· != 0) ∘ (c * ·) : F → Bool) = (· != 0) := by
      funext z
      apply Bool.eq_iff_iff.mpr
      simp [hc]
    rw [hpred]
    cases (sample u).find? (· != 0) <;> simp
  rw [normalize, normalize, hlead, sample_smul, List.map_map]
  congr 1
  funext z
  simp only [Function.comp_apply, _root_.mul_inv_rev]
  calc
    (lead (sample u))⁻¹ * c⁻¹ * (c * z) =
        (lead (sample u))⁻¹ * (c⁻¹ * c) * z := by ring
    _ = _ := by simp [hc]

private def sampleKey (s : List F) : ℕ :=
  s.foldr (fun a k => a.val + 65537 * k) 0

private theorem normalized_key_nonzero (u : Ket F 3)
    (h : sampleKey (normalize (sample u)) ≠ 0) : u ≠ 0 := by
  rintro rfl
  apply h
  decide +kernel

private def cols4 : Fin 2 → Ket F 4 := branchColumns 256 (3 : Fin 9)

private structure Measurement_B3 where
  shift : ℕ
  mask : ℕ
  phase : ℕ
  pivot : Fin 4
  tail : ℕ
  offset : ZMod 2
  row₀ : Fin 8
  row₁ : Fin 8
  deriving Inhabited

private def Measurement_B3.cut (m : Measurement_B3) : Cut 3 :=
  ⟨((point m.shift, point m.mask), m.phase), m.pivot, point m.tail, m.offset⟩

private def secondary (m : Measurement_B3) : Fin 2 → Ket F 3 :=
  negativeBranch 256 m.cut ∘ cols4

private def rows (m : Measurement_B3) : Fin 2 → Bits 3 :=
  ![point m.row₀.val, point m.row₁.val]

private def quotientSamples (a b : List F) (i j : Fin 8) (v : List F) : List F :=
  let det := a[i.val]! * b[j.val]! - a[j.val]! * b[i.val]!
  List.ofFn fun x : Fin 8 => det * v[x.val]! -
    v[i.val]! * (b[j.val]! * a[x.val]! - a[j.val]! * b[x.val]!) -
    v[j.val]! * (a[i.val]! * b[x.val]! - b[i.val]! * a[x.val]!)

private theorem quotientSamples_eq (m : Measurement_B3) (u : Ket F 3) :
    quotientSamples (sample (secondary m 0)) (sample (secondary m 1))
      m.row₀ m.row₁ (sample u) = sample (quotientPair (secondary m) (rows m) u) := by
  unfold quotientSamples
  apply congrArg (List.ofFn (n := 8))
  funext x
  simp only [read_sample]
  simp only [quotientPair, rows, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

private def detRows (a b : List F) (i j : Fin 8) : F :=
  a[i.val]! * b[j.val]! - a[j.val]! * b[i.val]!

private def pairRows : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun i => ((List.finRange 8).filter (i < ·)).map (i, ·)

private def inPlane (a b v : List F) : Bool :=
  match pairRows.find? (fun (i, j) => detRows a b i j != 0) with
  | none => false
  | some (i, j) =>
    let d := detRows a b i j
    let c₀ := detRows v b i j
    let c₁ := detRows a v i j
    (List.finRange 8).all fun x =>
      d * v[x.val]! == c₀ * a[x.val]! + c₁ * b[x.val]!

private theorem inPlane_span {a b v : List F} (h : inPlane a b v = true) :
    restore v ∈ Submodule.span F ({restore a, restore b} : Set (Ket F 3)) := by
  unfold inPlane at h
  split at h
  · simp at h
  next i j hij =>
    have hd' := List.find?_some (p := fun (i, j) => detRows a b i j != 0) hij
    have hd : detRows a b i j ≠ 0 := bne_iff_ne.mp hd' 
    have heq : detRows a b i j • restore v =
        detRows v b i j • restore a + detRows a v i j • restore b := by
      funext x
      obtain ⟨k, rfl⟩ := points3 x
      have hk : ∀ k : Fin 8, bitIndex (point (n := 3) k.val) = k.val := by decide +kernel
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, restore, hk] using
        beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_finRange _))
    have hm : detRows a b i j • restore v ∈
        Submodule.span F ({restore a, restore b} : Set (Ket F 3)) := by
      rw [heq]
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    simpa [smul_inv_smul₀, inv_smul_smul₀ hd] using
      Submodule.smul_mem _ (detRows a b i j)⁻¹ hm

private abbrev Entry := ℕ × List F

private def sameKey (a b : Entry) : Bool := a.1 == b.1

private def runCheck (run : List Entry) : Bool :=
  match run with
  | [] => false
  | a :: rest =>
    a.1 != 0 &&
      match rest.find? (fun b => b.2 != a.2) with
      | none => true
      | some b => rest.all fun v =>
        v.2 == a.2 || v.2 == b.2 || inPlane a.2 b.2 v.2

private theorem runCheck_span (run : List Entry) (h : runCheck run = true) :
    ∃ a b : Ket F 3, ∀ v ∈ run, restore v.2 ∈
      Submodule.span F ({a, b} : Set (Ket F 3)) := by
  cases run with
  | nil => simp [runCheck] at h
  | cons a rest =>
    simp only [runCheck, Bool.and_eq_true] at h
    have check := h.2
    split at check
    next he =>
      refine ⟨restore a.2, restore a.2, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Submodule.subset_span (by simp)
      · have eq : v.2 = a.2 := by simpa using List.find?_eq_none.mp he v hv
        exact Submodule.subset_span (by simp [eq])
    next b he =>
      refine ⟨restore a.2, restore b.2, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Submodule.subset_span (by simp)
      · rcases (by simpa only [Bool.or_eq_true, beq_iff_eq] using
            List.all_eq_true.mp check v hv : (v.2 = a.2 ∨ v.2 = b.2) ∨ _) with
          (ha | hb) | hp
        · exact Submodule.subset_span (by simp [ha])
        · exact Submodule.subset_span (by simp [hb])
        · exact inPlane_span hp

private def mergeEntries : ℕ → List Entry → List Entry → List Entry
  | 0, l, r => l ++ r
  | _ + 1, [], r => r
  | _ + 1, l, [] => l
  | fuel + 1, a :: l, b :: r =>
    if a.1 ≤ b.1 then a :: mergeEntries fuel l (b :: r)
    else b :: mergeEntries fuel (a :: l) r

private theorem mergeEntries_perm (fuel : ℕ) (l r : List Entry) :
    (mergeEntries fuel l r).Perm (l ++ r) := by
  induction fuel generalizing l r with
  | zero => exact .refl _
  | succ fuel ih =>
    cases l with
    | nil => simp [mergeEntries]
    | cons a l =>
      cases r with
      | nil => simp [mergeEntries]
      | cons b r =>
        simp only [mergeEntries]
        split
        · exact (ih l (b :: r)).cons a
        · exact ((ih (a :: l) r).cons b).trans
            (List.perm_middle.symm : (b :: (a :: l) ++ r).Perm ((a :: l) ++ b :: r))

private def sortEntries : ℕ → List Entry → List Entry
  | 0, l => l
  | depth + 1, l =>
    match l with
    | [] => []
    | [a] => [a]
    | _ :: _ :: _ =>
      let mid := l.length / 2
      mergeEntries l.length (sortEntries depth (l.take mid)) (sortEntries depth (l.drop mid))

private theorem sortEntries_perm (depth : ℕ) (l : List Entry) :
    (sortEntries depth l).Perm l := by
  induction depth generalizing l with
  | zero => exact .refl _
  | succ depth ih =>
    cases l with
    | nil => exact .refl _
    | cons a l =>
      cases l with
      | nil => exact .refl _
      | cons b rest =>
        let l := a :: b :: rest
        change (mergeEntries l.length (sortEntries depth (l.take (l.length / 2)))
          (sortEntries depth (l.drop (l.length / 2)))).Perm l
        exact (mergeEntries_perm _ _ _).trans
          (((ih _).append (ih _)).trans (List.take_append_drop _ _ ▸ List.Perm.refl _))

private def orderedEntries (entries : List Entry) : Bool :=
  (List.zipWith (fun (a b : Entry) => decide (a.1 ≤ b.1)) entries entries.tail).all id

private theorem orderedEntries_sorted (entries : List Entry)
    (h : orderedEntries entries = true) : entries.Pairwise (fun a b => a.1 ≤ b.1) := by
  have chain (l : List Entry) (h : orderedEntries l = true) :
      l.IsChain (fun a b => a.1 ≤ b.1) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b t =>
        simp only [orderedEntries, List.tail_cons, List.zipWith_cons_cons, List.all_cons,
          Bool.and_eq_true, id_eq, decide_eq_true_eq] at h
        exact List.isChain_cons_cons.mpr ⟨h.1, ih h.2⟩
  let : Trans (fun a b : Entry => a.1 ≤ b.1) (fun a b : Entry => a.1 ≤ b.1)
      (fun a b : Entry => a.1 ≤ b.1) := ⟨fun h₁ h₂ => le_trans h₁ h₂⟩
  exact (chain entries h).pairwise

private def groupEntries (entries : List Entry) : List (List Entry) :=
  entries.splitBy sameKey

private theorem group_mem (entries : List Entry) {v : Entry} (hv : v ∈ entries) :
    ∃ run ∈ groupEntries entries, v ∈ run := by
  apply List.mem_flatten.mp
  simpa only [groupEntries, List.flatten_splitBy] using hv

private theorem chain_keys (run : List Entry)
    (ch : run.IsChain (fun x y => sameKey x y = true)) :
    ∀ a ∈ run, ∀ b ∈ run, a.1 = b.1 := by
  induction run with
  | nil => simp
  | cons c rest ih =>
    have head_eq (v : Entry) (hv : v ∈ c :: rest) : c.1 = v.1 := by
      rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hv)
      obtain ⟨hcd, hrest⟩ := List.isChain_cons_cons.mp ch
      exact (beq_iff_eq.mp hcd).trans (ih hrest d (by simp) v hv)
    exact fun a ha b hb => (head_eq a ha).symm.trans (head_eq b hb)

private theorem group_key {entries : List Entry} {run : List Entry}
    (hr : run ∈ groupEntries entries) {a b : Entry} (ha : a ∈ run) (hb : b ∈ run) :
    a.1 = b.1 :=
  chain_keys run (List.isChain_of_mem_splitBy hr) a ha b hb

private theorem groups_strict (groups : List (List Entry))
    (hne : [] ∉ groups)
    (hk : ∀ g ∈ groups, ∀ a ∈ g, ∀ b ∈ g, a.1 = b.1)
    (hflat : groups.flatten.Pairwise (fun a b : Entry => a.1 ≤ b.1))
    (hchain : groups.IsChain (fun g h => ∃ hg hh, sameKey (g.getLast hg) (h.head hh) = false)) :
    groups.Pairwise (fun l r => ∀ a ∈ l, ∀ b ∈ r, a.1 < b.1) := by
  induction groups with
  | nil => simp
  | cons l groups ih =>
    cases groups with
    | nil => simp
    | cons r rest =>
      have ht := ih (by simp_all) (fun g hg => hk g (List.mem_cons_of_mem _ hg))
        (List.pairwise_flatten.mpr ⟨fun g hg =>
          (List.pairwise_flatten.mp hflat).1 g (List.mem_cons_of_mem _ hg),
          (List.pairwise_flatten.mp hflat).2.tail⟩)
        hchain.tail
      obtain ⟨hl, hr, hneKey⟩ := (List.isChain_cons_cons.mp hchain).1
      have hlr a (ha : a ∈ l) b (hb : b ∈ r) : a.1 < b.1 := by
        have hle := (List.pairwise_cons.mp (List.pairwise_flatten.mp hflat).2).1
          r (by simp) a ha b hb
        have e₁ := hk l (by simp) a ha _ (List.getLast_mem hl)
        have e₂ := hk r (by simp) b hb _ (List.head_mem hr)
        apply lt_of_le_of_ne hle
        rw [e₁, e₂]
        simpa [sameKey] using hneKey
      refine List.pairwise_cons.mpr ⟨?_, ht⟩
      intro g hg a ha b hb
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hlr a ha b hb
      · exact (hlr a ha _ (List.head_mem hr)).trans
          ((List.pairwise_cons.mp ht).1 g hg _ (List.head_mem hr) b hb)

private theorem groups_distinct (entries : List Entry)
    (hs : entries.Pairwise (fun a b => a.1 ≤ b.1)) :
    (groupEntries entries).Pairwise (fun l r => ∀ a ∈ l, ∀ b ∈ r, a.1 < b.1) := by
  apply groups_strict
  · exact List.nil_notMem_splitBy _ _
  · exact fun _ hg _ ha _ hb => group_key hg ha hb
  · rw [groupEntries, List.flatten_splitBy]
    exact hs
  · exact List.isChain_getLast_head_splitBy sameKey entries

private theorem group_unique_of_strict (groups : List (List Entry))
    (pw : groups.Pairwise (fun l r => ∀ a ∈ l, ∀ b ∈ r, a.1 < b.1))
    {g h : List Entry} (hg : g ∈ groups) (hh : h ∈ groups)
    {a b : Entry} (ha : a ∈ g) (hb : b ∈ h) (hk : a.1 = b.1) : g = h := by
  induction groups with
  | nil => simp at hg
  | cons c rest ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp hg with he | hg
    · rcases List.mem_cons.mp hh with he' | hh
      · exact he.trans he'.symm
      · subst g
        exact (ne_of_lt (before h hh a ha b hb) hk).elim
    · rcases List.mem_cons.mp hh with he | hh
      · subst h
        exact (ne_of_lt (before g hg b hb a ha) hk.symm).elim
      · exact ih tail hg hh

private theorem group_unique {entries : List Entry} {g h : List Entry}
    (hs : entries.Pairwise (fun a b => a.1 ≤ b.1))
    (hg : g ∈ groupEntries entries) (hh : h ∈ groupEntries entries)
    {a b : Entry} (ha : a ∈ g) (hb : b ∈ h) (hk : a.1 = b.1) : g = h :=
  group_unique_of_strict _ (groups_distinct entries hs) hg hh ha hb hk

private theorem runCheck_nonzero {entries : List Entry} {run : List Entry}
    (hr : run ∈ groupEntries entries) (hpass : runCheck run = true)
    {v : Entry} (hv : v ∈ run) : v.1 ≠ 0 := by
  cases run with
  | nil => simp at hv
  | cons a rest =>
    have he := group_key hr hv (List.mem_cons_self)
    rw [he]
    exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp hpass).1

private def chartSamples (dim : ℕ) (coords : List ℕ) : List (List F) :=
  (List.range (4 ^ dim)).flatMap fun linear =>
    (List.range (2 ^ (dim * (dim - 1) / 2))).map fun cross =>
      (coords.map (amplitude dim linear cross)).map decode

private def rays3 : List (List F) :=
  (List.finRange 3).sublists.flatMap fun pivots =>
    (shapes pivots).flatMap (chartSamples pivots.length)

private theorem sample_mem_rays3 (u : Ket F 3) (hu : u ∈ quadraticRays 3) :
    sample u ∈ rays3 := by
  obtain ⟨p, hp, s, hs, l, hl, c, hc, e⟩ :=
    atlas_sample (by decide) u (atlas_complete (by decide) (by decide) u hu)
  exact List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨s, hs,
    List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨c, hc, e.symm⟩⟩⟩⟩

private def raySamples3 : List (List F) := [
  [1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1],
  [1, 1, 0, 0, 0, 0, 0, 0],
  [1, 256, 0, 0, 0, 0, 0, 0],
  [1, 65536, 0, 0, 0, 0, 0, 0],
  [1, 65281, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0],
  [1, 0, 0, 256, 0, 0, 0, 0],
  [1, 0, 0, 65536, 0, 0, 0, 0],
  [1, 0, 0, 65281, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 1, 0, 0],
  [1, 0, 0, 0, 0, 256, 0, 0],
  [1, 0, 0, 0, 0, 65536, 0, 0],
  [1, 0, 0, 0, 0, 65281, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 256],
  [1, 0, 0, 0, 0, 0, 0, 65536],
  [1, 0, 0, 0, 0, 0, 0, 65281],
  [0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 1, 256, 0, 0, 0, 0],
  [0, 0, 1, 65536, 0, 0, 0, 0],
  [0, 0, 1, 65281, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 0],
  [0, 256, 1, 0, 0, 0, 0, 0],
  [0, 65536, 1, 0, 0, 0, 0, 0],
  [0, 65281, 1, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 0, 256],
  [0, 0, 1, 0, 0, 0, 0, 65536],
  [0, 0, 1, 0, 0, 0, 0, 65281],
  [0, 0, 1, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 256, 0, 0],
  [0, 0, 1, 0, 0, 65536, 0, 0],
  [0, 0, 1, 0, 0, 65281, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 1, 256, 0, 0],
  [0, 0, 0, 0, 1, 65536, 0, 0],
  [0, 0, 0, 0, 1, 65281, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1],
  [0, 0, 0, 0, 1, 0, 0, 256],
  [0, 0, 0, 0, 1, 0, 0, 65536],
  [0, 0, 0, 0, 1, 0, 0, 65281],
  [0, 1, 0, 0, 1, 0, 0, 0],
  [0, 256, 0, 0, 1, 0, 0, 0],
  [0, 65536, 0, 0, 1, 0, 0, 0],
  [0, 65281, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 256, 1, 0, 0, 0],
  [0, 0, 0, 65536, 1, 0, 0, 0],
  [0, 0, 0, 65281, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 1, 256],
  [0, 0, 0, 0, 0, 0, 1, 65536],
  [0, 0, 0, 0, 0, 0, 1, 65281],
  [0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 256, 1, 0],
  [0, 0, 0, 0, 0, 65536, 1, 0],
  [0, 0, 0, 0, 0, 65281, 1, 0],
  [0, 0, 0, 1, 0, 0, 1, 0],
  [0, 0, 0, 256, 0, 0, 1, 0],
  [0, 0, 0, 65536, 0, 0, 1, 0],
  [0, 0, 0, 65281, 0, 0, 1, 0],
  [0, 1, 0, 0, 0, 0, 1, 0],
  [0, 256, 0, 0, 0, 0, 1, 0],
  [0, 65536, 0, 0, 0, 0, 1, 0],
  [0, 65281, 0, 0, 0, 0, 1, 0],
  [1, 0, 1, 0, 0, 0, 0, 0],
  [1, 0, 256, 0, 0, 0, 0, 0],
  [1, 0, 65536, 0, 0, 0, 0, 0],
  [1, 0, 65281, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0],
  [1, 0, 0, 256, 0, 0, 0, 0],
  [1, 0, 0, 65536, 0, 0, 0, 0],
  [1, 0, 0, 65281, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 256, 0],
  [1, 0, 0, 0, 0, 0, 65536, 0],
  [1, 0, 0, 0, 0, 0, 65281, 0],
  [1, 0, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 256],
  [1, 0, 0, 0, 0, 0, 0, 65536],
  [1, 0, 0, 0, 0, 0, 0, 65281],
  [0, 1, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 256, 0, 0, 0, 0],
  [0, 1, 0, 65536, 0, 0, 0, 0],
  [0, 1, 0, 65281, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 0],
  [0, 1, 256, 0, 0, 0, 0, 0],
  [0, 1, 65536, 0, 0, 0, 0, 0],
  [0, 1, 65281, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 1],
  [0, 1, 0, 0, 0, 0, 0, 256],
  [0, 1, 0, 0, 0, 0, 0, 65536],
  [0, 1, 0, 0, 0, 0, 0, 65281],
  [0, 1, 0, 0, 0, 0, 1, 0],
  [0, 1, 0, 0, 0, 0, 256, 0],
  [0, 1, 0, 0, 0, 0, 65536, 0],
  [0, 1, 0, 0, 0, 0, 65281, 0],
  [0, 0, 0, 0, 1, 0, 1, 0],
  [0, 0, 0, 0, 1, 0, 256, 0],
  [0, 0, 0, 0, 1, 0, 65536, 0],
  [0, 0, 0, 0, 1, 0, 65281, 0],
  [0, 0, 0, 0, 1, 0, 0, 1],
  [0, 0, 0, 0, 1, 0, 0, 256],
  [0, 0, 0, 0, 1, 0, 0, 65536],
  [0, 0, 0, 0, 1, 0, 0, 65281],
  [0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 256, 0, 1, 0, 0, 0],
  [0, 0, 65536, 0, 1, 0, 0, 0],
  [0, 0, 65281, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 256, 1, 0, 0, 0],
  [0, 0, 0, 65536, 1, 0, 0, 0],
  [0, 0, 0, 65281, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 0, 1, 0, 256],
  [0, 0, 0, 0, 0, 1, 0, 65536],
  [0, 0, 0, 0, 0, 1, 0, 65281],
  [0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 1, 256, 0],
  [0, 0, 0, 0, 0, 1, 65536, 0],
  [0, 0, 0, 0, 0, 1, 65281, 0],
  [0, 0, 0, 1, 0, 1, 0, 0],
  [0, 0, 0, 256, 0, 1, 0, 0],
  [0, 0, 0, 65536, 0, 1, 0, 0],
  [0, 0, 0, 65281, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 1, 0, 0],
  [0, 0, 256, 0, 0, 1, 0, 0],
  [0, 0, 65536, 0, 0, 1, 0, 0],
  [0, 0, 65281, 0, 0, 1, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 0],
  [1, 1, 1, 65536, 0, 0, 0, 0],
  [1, 256, 1, 256, 0, 0, 0, 0],
  [1, 256, 1, 65281, 0, 0, 0, 0],
  [1, 65536, 1, 65536, 0, 0, 0, 0],
  [1, 65536, 1, 1, 0, 0, 0, 0],
  [1, 65281, 1, 65281, 0, 0, 0, 0],
  [1, 65281, 1, 256, 0, 0, 0, 0],
  [1, 1, 256, 256, 0, 0, 0, 0],
  [1, 1, 256, 65281, 0, 0, 0, 0],
  [1, 256, 256, 65536, 0, 0, 0, 0],
  [1, 256, 256, 1, 0, 0, 0, 0],
  [1, 65536, 256, 65281, 0, 0, 0, 0],
  [1, 65536, 256, 256, 0, 0, 0, 0],
  [1, 65281, 256, 1, 0, 0, 0, 0],
  [1, 65281, 256, 65536, 0, 0, 0, 0],
  [1, 1, 65536, 65536, 0, 0, 0, 0],
  [1, 1, 65536, 1, 0, 0, 0, 0],
  [1, 256, 65536, 65281, 0, 0, 0, 0],
  [1, 256, 65536, 256, 0, 0, 0, 0],
  [1, 65536, 65536, 1, 0, 0, 0, 0],
  [1, 65536, 65536, 65536, 0, 0, 0, 0],
  [1, 65281, 65536, 256, 0, 0, 0, 0],
  [1, 65281, 65536, 65281, 0, 0, 0, 0],
  [1, 1, 65281, 65281, 0, 0, 0, 0],
  [1, 1, 65281, 256, 0, 0, 0, 0],
  [1, 256, 65281, 1, 0, 0, 0, 0],
  [1, 256, 65281, 65536, 0, 0, 0, 0],
  [1, 65536, 65281, 256, 0, 0, 0, 0],
  [1, 65536, 65281, 65281, 0, 0, 0, 0],
  [1, 65281, 65281, 65536, 0, 0, 0, 0],
  [1, 65281, 65281, 1, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 1, 1],
  [1, 1, 0, 0, 0, 0, 1, 65536],
  [1, 256, 0, 0, 0, 0, 1, 256],
  [1, 256, 0, 0, 0, 0, 1, 65281],
  [1, 65536, 0, 0, 0, 0, 1, 65536],
  [1, 65536, 0, 0, 0, 0, 1, 1],
  [1, 65281, 0, 0, 0, 0, 1, 65281],
  [1, 65281, 0, 0, 0, 0, 1, 256],
  [1, 1, 0, 0, 0, 0, 256, 256],
  [1, 1, 0, 0, 0, 0, 256, 65281],
  [1, 256, 0, 0, 0, 0, 256, 65536],
  [1, 256, 0, 0, 0, 0, 256, 1],
  [1, 65536, 0, 0, 0, 0, 256, 65281],
  [1, 65536, 0, 0, 0, 0, 256, 256],
  [1, 65281, 0, 0, 0, 0, 256, 1],
  [1, 65281, 0, 0, 0, 0, 256, 65536],
  [1, 1, 0, 0, 0, 0, 65536, 65536],
  [1, 1, 0, 0, 0, 0, 65536, 1],
  [1, 256, 0, 0, 0, 0, 65536, 65281],
  [1, 256, 0, 0, 0, 0, 65536, 256],
  [1, 65536, 0, 0, 0, 0, 65536, 1],
  [1, 65536, 0, 0, 0, 0, 65536, 65536],
  [1, 65281, 0, 0, 0, 0, 65536, 256],
  [1, 65281, 0, 0, 0, 0, 65536, 65281],
  [1, 1, 0, 0, 0, 0, 65281, 65281],
  [1, 1, 0, 0, 0, 0, 65281, 256],
  [1, 256, 0, 0, 0, 0, 65281, 1],
  [1, 256, 0, 0, 0, 0, 65281, 65536],
  [1, 65536, 0, 0, 0, 0, 65281, 256],
  [1, 65536, 0, 0, 0, 0, 65281, 65281],
  [1, 65281, 0, 0, 0, 0, 65281, 65536],
  [1, 65281, 0, 0, 0, 0, 65281, 1],
  [1, 0, 1, 0, 0, 1, 0, 1],
  [1, 0, 1, 0, 0, 1, 0, 65536],
  [1, 0, 1, 0, 0, 256, 0, 256],
  [1, 0, 1, 0, 0, 256, 0, 65281],
  [1, 0, 1, 0, 0, 65536, 0, 65536],
  [1, 0, 1, 0, 0, 65536, 0, 1],
  [1, 0, 1, 0, 0, 65281, 0, 65281],
  [1, 0, 1, 0, 0, 65281, 0, 256],
  [1, 0, 256, 0, 0, 1, 0, 256],
  [1, 0, 256, 0, 0, 1, 0, 65281],
  [1, 0, 256, 0, 0, 256, 0, 65536],
  [1, 0, 256, 0, 0, 256, 0, 1],
  [1, 0, 256, 0, 0, 65536, 0, 65281],
  [1, 0, 256, 0, 0, 65536, 0, 256],
  [1, 0, 256, 0, 0, 65281, 0, 1],
  [1, 0, 256, 0, 0, 65281, 0, 65536],
  [1, 0, 65536, 0, 0, 1, 0, 65536],
  [1, 0, 65536, 0, 0, 1, 0, 1],
  [1, 0, 65536, 0, 0, 256, 0, 65281],
  [1, 0, 65536, 0, 0, 256, 0, 256],
  [1, 0, 65536, 0, 0, 65536, 0, 1],
  [1, 0, 65536, 0, 0, 65536, 0, 65536],
  [1, 0, 65536, 0, 0, 65281, 0, 256],
  [1, 0, 65536, 0, 0, 65281, 0, 65281],
  [1, 0, 65281, 0, 0, 1, 0, 65281],
  [1, 0, 65281, 0, 0, 1, 0, 256],
  [1, 0, 65281, 0, 0, 256, 0, 1],
  [1, 0, 65281, 0, 0, 256, 0, 65536],
  [1, 0, 65281, 0, 0, 65536, 0, 256],
  [1, 0, 65281, 0, 0, 65536, 0, 65281],
  [1, 0, 65281, 0, 0, 65281, 0, 65536],
  [1, 0, 65281, 0, 0, 65281, 0, 1],
  [1, 0, 0, 1, 0, 1, 1, 0],
  [1, 0, 0, 65536, 0, 1, 1, 0],
  [1, 0, 0, 256, 0, 256, 1, 0],
  [1, 0, 0, 65281, 0, 256, 1, 0],
  [1, 0, 0, 65536, 0, 65536, 1, 0],
  [1, 0, 0, 1, 0, 65536, 1, 0],
  [1, 0, 0, 65281, 0, 65281, 1, 0],
  [1, 0, 0, 256, 0, 65281, 1, 0],
  [1, 0, 0, 256, 0, 1, 256, 0],
  [1, 0, 0, 65281, 0, 1, 256, 0],
  [1, 0, 0, 65536, 0, 256, 256, 0],
  [1, 0, 0, 1, 0, 256, 256, 0],
  [1, 0, 0, 65281, 0, 65536, 256, 0],
  [1, 0, 0, 256, 0, 65536, 256, 0],
  [1, 0, 0, 1, 0, 65281, 256, 0],
  [1, 0, 0, 65536, 0, 65281, 256, 0],
  [1, 0, 0, 65536, 0, 1, 65536, 0],
  [1, 0, 0, 1, 0, 1, 65536, 0],
  [1, 0, 0, 65281, 0, 256, 65536, 0],
  [1, 0, 0, 256, 0, 256, 65536, 0],
  [1, 0, 0, 1, 0, 65536, 65536, 0],
  [1, 0, 0, 65536, 0, 65536, 65536, 0],
  [1, 0, 0, 256, 0, 65281, 65536, 0],
  [1, 0, 0, 65281, 0, 65281, 65536, 0],
  [1, 0, 0, 65281, 0, 1, 65281, 0],
  [1, 0, 0, 256, 0, 1, 65281, 0],
  [1, 0, 0, 1, 0, 256, 65281, 0],
  [1, 0, 0, 65536, 0, 256, 65281, 0],
  [1, 0, 0, 256, 0, 65536, 65281, 0],
  [1, 0, 0, 65281, 0, 65536, 65281, 0],
  [1, 0, 0, 65536, 0, 65281, 65281, 0],
  [1, 0, 0, 1, 0, 65281, 65281, 0],
  [0, 0, 0, 0, 1, 1, 1, 1],
  [0, 0, 0, 0, 1, 1, 1, 65536],
  [0, 0, 0, 0, 1, 256, 1, 256],
  [0, 0, 0, 0, 1, 256, 1, 65281],
  [0, 0, 0, 0, 1, 65536, 1, 65536],
  [0, 0, 0, 0, 1, 65536, 1, 1],
  [0, 0, 0, 0, 1, 65281, 1, 65281],
  [0, 0, 0, 0, 1, 65281, 1, 256],
  [0, 0, 0, 0, 1, 1, 256, 256],
  [0, 0, 0, 0, 1, 1, 256, 65281],
  [0, 0, 0, 0, 1, 256, 256, 65536],
  [0, 0, 0, 0, 1, 256, 256, 1],
  [0, 0, 0, 0, 1, 65536, 256, 65281],
  [0, 0, 0, 0, 1, 65536, 256, 256],
  [0, 0, 0, 0, 1, 65281, 256, 1],
  [0, 0, 0, 0, 1, 65281, 256, 65536],
  [0, 0, 0, 0, 1, 1, 65536, 65536],
  [0, 0, 0, 0, 1, 1, 65536, 1],
  [0, 0, 0, 0, 1, 256, 65536, 65281],
  [0, 0, 0, 0, 1, 256, 65536, 256],
  [0, 0, 0, 0, 1, 65536, 65536, 1],
  [0, 0, 0, 0, 1, 65536, 65536, 65536],
  [0, 0, 0, 0, 1, 65281, 65536, 256],
  [0, 0, 0, 0, 1, 65281, 65536, 65281],
  [0, 0, 0, 0, 1, 1, 65281, 65281],
  [0, 0, 0, 0, 1, 1, 65281, 256],
  [0, 0, 0, 0, 1, 256, 65281, 1],
  [0, 0, 0, 0, 1, 256, 65281, 65536],
  [0, 0, 0, 0, 1, 65536, 65281, 256],
  [0, 0, 0, 0, 1, 65536, 65281, 65281],
  [0, 0, 0, 0, 1, 65281, 65281, 65536],
  [0, 0, 0, 0, 1, 65281, 65281, 1],
  [0, 0, 1, 1, 1, 1, 0, 0],
  [0, 0, 1, 65536, 1, 1, 0, 0],
  [0, 0, 1, 256, 1, 256, 0, 0],
  [0, 0, 1, 65281, 1, 256, 0, 0],
  [0, 0, 1, 65536, 1, 65536, 0, 0],
  [0, 0, 1, 1, 1, 65536, 0, 0],
  [0, 0, 1, 65281, 1, 65281, 0, 0],
  [0, 0, 1, 256, 1, 65281, 0, 0],
  [0, 0, 256, 256, 1, 1, 0, 0],
  [0, 0, 256, 65281, 1, 1, 0, 0],
  [0, 0, 256, 65536, 1, 256, 0, 0],
  [0, 0, 256, 1, 1, 256, 0, 0],
  [0, 0, 256, 65281, 1, 65536, 0, 0],
  [0, 0, 256, 256, 1, 65536, 0, 0],
  [0, 0, 256, 1, 1, 65281, 0, 0],
  [0, 0, 256, 65536, 1, 65281, 0, 0],
  [0, 0, 65536, 65536, 1, 1, 0, 0],
  [0, 0, 65536, 1, 1, 1, 0, 0],
  [0, 0, 65536, 65281, 1, 256, 0, 0],
  [0, 0, 65536, 256, 1, 256, 0, 0],
  [0, 0, 65536, 1, 1, 65536, 0, 0],
  [0, 0, 65536, 65536, 1, 65536, 0, 0],
  [0, 0, 65536, 256, 1, 65281, 0, 0],
  [0, 0, 65536, 65281, 1, 65281, 0, 0],
  [0, 0, 65281, 65281, 1, 1, 0, 0],
  [0, 0, 65281, 256, 1, 1, 0, 0],
  [0, 0, 65281, 1, 1, 256, 0, 0],
  [0, 0, 65281, 65536, 1, 256, 0, 0],
  [0, 0, 65281, 256, 1, 65536, 0, 0],
  [0, 0, 65281, 65281, 1, 65536, 0, 0],
  [0, 0, 65281, 65536, 1, 65281, 0, 0],
  [0, 0, 65281, 1, 1, 65281, 0, 0],
  [0, 1, 0, 1, 1, 0, 1, 0],
  [0, 1, 0, 65536, 1, 0, 1, 0],
  [0, 256, 0, 256, 1, 0, 1, 0],
  [0, 256, 0, 65281, 1, 0, 1, 0],
  [0, 65536, 0, 65536, 1, 0, 1, 0],
  [0, 65536, 0, 1, 1, 0, 1, 0],
  [0, 65281, 0, 65281, 1, 0, 1, 0],
  [0, 65281, 0, 256, 1, 0, 1, 0],
  [0, 1, 0, 256, 1, 0, 256, 0],
  [0, 1, 0, 65281, 1, 0, 256, 0],
  [0, 256, 0, 65536, 1, 0, 256, 0],
  [0, 256, 0, 1, 1, 0, 256, 0],
  [0, 65536, 0, 65281, 1, 0, 256, 0],
  [0, 65536, 0, 256, 1, 0, 256, 0],
  [0, 65281, 0, 1, 1, 0, 256, 0],
  [0, 65281, 0, 65536, 1, 0, 256, 0],
  [0, 1, 0, 65536, 1, 0, 65536, 0],
  [0, 1, 0, 1, 1, 0, 65536, 0],
  [0, 256, 0, 65281, 1, 0, 65536, 0],
  [0, 256, 0, 256, 1, 0, 65536, 0],
  [0, 65536, 0, 1, 1, 0, 65536, 0],
  [0, 65536, 0, 65536, 1, 0, 65536, 0],
  [0, 65281, 0, 256, 1, 0, 65536, 0],
  [0, 65281, 0, 65281, 1, 0, 65536, 0],
  [0, 1, 0, 65281, 1, 0, 65281, 0],
  [0, 1, 0, 256, 1, 0, 65281, 0],
  [0, 256, 0, 1, 1, 0, 65281, 0],
  [0, 256, 0, 65536, 1, 0, 65281, 0],
  [0, 65536, 0, 256, 1, 0, 65281, 0],
  [0, 65536, 0, 65281, 1, 0, 65281, 0],
  [0, 65281, 0, 65536, 1, 0, 65281, 0],
  [0, 65281, 0, 1, 1, 0, 65281, 0],
  [0, 1, 1, 0, 1, 0, 0, 1],
  [0, 1, 1, 0, 1, 0, 0, 65536],
  [0, 256, 1, 0, 1, 0, 0, 256],
  [0, 256, 1, 0, 1, 0, 0, 65281],
  [0, 65536, 1, 0, 1, 0, 0, 65536],
  [0, 65536, 1, 0, 1, 0, 0, 1],
  [0, 65281, 1, 0, 1, 0, 0, 65281],
  [0, 65281, 1, 0, 1, 0, 0, 256],
  [0, 1, 256, 0, 1, 0, 0, 256],
  [0, 1, 256, 0, 1, 0, 0, 65281],
  [0, 256, 256, 0, 1, 0, 0, 65536],
  [0, 256, 256, 0, 1, 0, 0, 1],
  [0, 65536, 256, 0, 1, 0, 0, 65281],
  [0, 65536, 256, 0, 1, 0, 0, 256],
  [0, 65281, 256, 0, 1, 0, 0, 1],
  [0, 65281, 256, 0, 1, 0, 0, 65536],
  [0, 1, 65536, 0, 1, 0, 0, 65536],
  [0, 1, 65536, 0, 1, 0, 0, 1],
  [0, 256, 65536, 0, 1, 0, 0, 65281],
  [0, 256, 65536, 0, 1, 0, 0, 256],
  [0, 65536, 65536, 0, 1, 0, 0, 1],
  [0, 65536, 65536, 0, 1, 0, 0, 65536],
  [0, 65281, 65536, 0, 1, 0, 0, 256],
  [0, 65281, 65536, 0, 1, 0, 0, 65281],
  [0, 1, 65281, 0, 1, 0, 0, 65281],
  [0, 1, 65281, 0, 1, 0, 0, 256],
  [0, 256, 65281, 0, 1, 0, 0, 1],
  [0, 256, 65281, 0, 1, 0, 0, 65536],
  [0, 65536, 65281, 0, 1, 0, 0, 256],
  [0, 65536, 65281, 0, 1, 0, 0, 65281],
  [0, 65281, 65281, 0, 1, 0, 0, 65536],
  [0, 65281, 65281, 0, 1, 0, 0, 1],
  [1, 0, 0, 0, 1, 0, 0, 0],
  [1, 0, 0, 0, 256, 0, 0, 0],
  [1, 0, 0, 0, 65536, 0, 0, 0],
  [1, 0, 0, 0, 65281, 0, 0, 0],
  [1, 0, 0, 0, 0, 1, 0, 0],
  [1, 0, 0, 0, 0, 256, 0, 0],
  [1, 0, 0, 0, 0, 65536, 0, 0],
  [1, 0, 0, 0, 0, 65281, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 256, 0],
  [1, 0, 0, 0, 0, 0, 65536, 0],
  [1, 0, 0, 0, 0, 0, 65281, 0],
  [1, 0, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 256],
  [1, 0, 0, 0, 0, 0, 0, 65536],
  [1, 0, 0, 0, 0, 0, 0, 65281],
  [0, 1, 0, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, 0, 256, 0, 0],
  [0, 1, 0, 0, 0, 65536, 0, 0],
  [0, 1, 0, 0, 0, 65281, 0, 0],
  [0, 1, 0, 0, 1, 0, 0, 0],
  [0, 1, 0, 0, 256, 0, 0, 0],
  [0, 1, 0, 0, 65536, 0, 0, 0],
  [0, 1, 0, 0, 65281, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 1],
  [0, 1, 0, 0, 0, 0, 0, 256],
  [0, 1, 0, 0, 0, 0, 0, 65536],
  [0, 1, 0, 0, 0, 0, 0, 65281],
  [0, 1, 0, 0, 0, 0, 1, 0],
  [0, 1, 0, 0, 0, 0, 256, 0],
  [0, 1, 0, 0, 0, 0, 65536, 0],
  [0, 1, 0, 0, 0, 0, 65281, 0],
  [0, 0, 1, 0, 0, 0, 1, 0],
  [0, 0, 1, 0, 0, 0, 256, 0],
  [0, 0, 1, 0, 0, 0, 65536, 0],
  [0, 0, 1, 0, 0, 0, 65281, 0],
  [0, 0, 1, 0, 0, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 0, 256],
  [0, 0, 1, 0, 0, 0, 0, 65536],
  [0, 0, 1, 0, 0, 0, 0, 65281],
  [0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 256, 0, 0, 0],
  [0, 0, 1, 0, 65536, 0, 0, 0],
  [0, 0, 1, 0, 65281, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 256, 0, 0],
  [0, 0, 1, 0, 0, 65536, 0, 0],
  [0, 0, 1, 0, 0, 65281, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 256],
  [0, 0, 0, 1, 0, 0, 0, 65536],
  [0, 0, 0, 1, 0, 0, 0, 65281],
  [0, 0, 0, 1, 0, 0, 1, 0],
  [0, 0, 0, 1, 0, 0, 256, 0],
  [0, 0, 0, 1, 0, 0, 65536, 0],
  [0, 0, 0, 1, 0, 0, 65281, 0],
  [0, 0, 0, 1, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 256, 0, 0],
  [0, 0, 0, 1, 0, 65536, 0, 0],
  [0, 0, 0, 1, 0, 65281, 0, 0],
  [0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 1, 256, 0, 0, 0],
  [0, 0, 0, 1, 65536, 0, 0, 0],
  [0, 0, 0, 1, 65281, 0, 0, 0],
  [1, 1, 0, 0, 1, 1, 0, 0],
  [1, 1, 0, 0, 1, 65536, 0, 0],
  [1, 256, 0, 0, 1, 256, 0, 0],
  [1, 256, 0, 0, 1, 65281, 0, 0],
  [1, 65536, 0, 0, 1, 65536, 0, 0],
  [1, 65536, 0, 0, 1, 1, 0, 0],
  [1, 65281, 0, 0, 1, 65281, 0, 0],
  [1, 65281, 0, 0, 1, 256, 0, 0],
  [1, 1, 0, 0, 256, 256, 0, 0],
  [1, 1, 0, 0, 256, 65281, 0, 0],
  [1, 256, 0, 0, 256, 65536, 0, 0],
  [1, 256, 0, 0, 256, 1, 0, 0],
  [1, 65536, 0, 0, 256, 65281, 0, 0],
  [1, 65536, 0, 0, 256, 256, 0, 0],
  [1, 65281, 0, 0, 256, 1, 0, 0],
  [1, 65281, 0, 0, 256, 65536, 0, 0],
  [1, 1, 0, 0, 65536, 65536, 0, 0],
  [1, 1, 0, 0, 65536, 1, 0, 0],
  [1, 256, 0, 0, 65536, 65281, 0, 0],
  [1, 256, 0, 0, 65536, 256, 0, 0],
  [1, 65536, 0, 0, 65536, 1, 0, 0],
  [1, 65536, 0, 0, 65536, 65536, 0, 0],
  [1, 65281, 0, 0, 65536, 256, 0, 0],
  [1, 65281, 0, 0, 65536, 65281, 0, 0],
  [1, 1, 0, 0, 65281, 65281, 0, 0],
  [1, 1, 0, 0, 65281, 256, 0, 0],
  [1, 256, 0, 0, 65281, 1, 0, 0],
  [1, 256, 0, 0, 65281, 65536, 0, 0],
  [1, 65536, 0, 0, 65281, 256, 0, 0],
  [1, 65536, 0, 0, 65281, 65281, 0, 0],
  [1, 65281, 0, 0, 65281, 65536, 0, 0],
  [1, 65281, 0, 0, 65281, 1, 0, 0],
  [1, 1, 0, 0, 0, 0, 1, 1],
  [1, 1, 0, 0, 0, 0, 1, 65536],
  [1, 256, 0, 0, 0, 0, 1, 256],
  [1, 256, 0, 0, 0, 0, 1, 65281],
  [1, 65536, 0, 0, 0, 0, 1, 65536],
  [1, 65536, 0, 0, 0, 0, 1, 1],
  [1, 65281, 0, 0, 0, 0, 1, 65281],
  [1, 65281, 0, 0, 0, 0, 1, 256],
  [1, 1, 0, 0, 0, 0, 256, 256],
  [1, 1, 0, 0, 0, 0, 256, 65281],
  [1, 256, 0, 0, 0, 0, 256, 65536],
  [1, 256, 0, 0, 0, 0, 256, 1],
  [1, 65536, 0, 0, 0, 0, 256, 65281],
  [1, 65536, 0, 0, 0, 0, 256, 256],
  [1, 65281, 0, 0, 0, 0, 256, 1],
  [1, 65281, 0, 0, 0, 0, 256, 65536],
  [1, 1, 0, 0, 0, 0, 65536, 65536],
  [1, 1, 0, 0, 0, 0, 65536, 1],
  [1, 256, 0, 0, 0, 0, 65536, 65281],
  [1, 256, 0, 0, 0, 0, 65536, 256],
  [1, 65536, 0, 0, 0, 0, 65536, 1],
  [1, 65536, 0, 0, 0, 0, 65536, 65536],
  [1, 65281, 0, 0, 0, 0, 65536, 256],
  [1, 65281, 0, 0, 0, 0, 65536, 65281],
  [1, 1, 0, 0, 0, 0, 65281, 65281],
  [1, 1, 0, 0, 0, 0, 65281, 256],
  [1, 256, 0, 0, 0, 0, 65281, 1],
  [1, 256, 0, 0, 0, 0, 65281, 65536],
  [1, 65536, 0, 0, 0, 0, 65281, 256],
  [1, 65536, 0, 0, 0, 0, 65281, 65281],
  [1, 65281, 0, 0, 0, 0, 65281, 65536],
  [1, 65281, 0, 0, 0, 0, 65281, 1],
  [1, 0, 0, 1, 1, 0, 0, 1],
  [1, 0, 0, 1, 1, 0, 0, 65536],
  [1, 0, 0, 256, 1, 0, 0, 256],
  [1, 0, 0, 256, 1, 0, 0, 65281],
  [1, 0, 0, 65536, 1, 0, 0, 65536],
  [1, 0, 0, 65536, 1, 0, 0, 1],
  [1, 0, 0, 65281, 1, 0, 0, 65281],
  [1, 0, 0, 65281, 1, 0, 0, 256],
  [1, 0, 0, 1, 256, 0, 0, 256],
  [1, 0, 0, 1, 256, 0, 0, 65281],
  [1, 0, 0, 256, 256, 0, 0, 65536],
  [1, 0, 0, 256, 256, 0, 0, 1],
  [1, 0, 0, 65536, 256, 0, 0, 65281],
  [1, 0, 0, 65536, 256, 0, 0, 256],
  [1, 0, 0, 65281, 256, 0, 0, 1],
  [1, 0, 0, 65281, 256, 0, 0, 65536],
  [1, 0, 0, 1, 65536, 0, 0, 65536],
  [1, 0, 0, 1, 65536, 0, 0, 1],
  [1, 0, 0, 256, 65536, 0, 0, 65281],
  [1, 0, 0, 256, 65536, 0, 0, 256],
  [1, 0, 0, 65536, 65536, 0, 0, 1],
  [1, 0, 0, 65536, 65536, 0, 0, 65536],
  [1, 0, 0, 65281, 65536, 0, 0, 256],
  [1, 0, 0, 65281, 65536, 0, 0, 65281],
  [1, 0, 0, 1, 65281, 0, 0, 65281],
  [1, 0, 0, 1, 65281, 0, 0, 256],
  [1, 0, 0, 256, 65281, 0, 0, 1],
  [1, 0, 0, 256, 65281, 0, 0, 65536],
  [1, 0, 0, 65536, 65281, 0, 0, 256],
  [1, 0, 0, 65536, 65281, 0, 0, 65281],
  [1, 0, 0, 65281, 65281, 0, 0, 65536],
  [1, 0, 0, 65281, 65281, 0, 0, 1],
  [1, 0, 0, 1, 0, 1, 1, 0],
  [1, 0, 0, 1, 0, 65536, 1, 0],
  [1, 0, 0, 256, 0, 256, 1, 0],
  [1, 0, 0, 256, 0, 65281, 1, 0],
  [1, 0, 0, 65536, 0, 65536, 1, 0],
  [1, 0, 0, 65536, 0, 1, 1, 0],
  [1, 0, 0, 65281, 0, 65281, 1, 0],
  [1, 0, 0, 65281, 0, 256, 1, 0],
  [1, 0, 0, 1, 0, 256, 256, 0],
  [1, 0, 0, 1, 0, 65281, 256, 0],
  [1, 0, 0, 256, 0, 65536, 256, 0],
  [1, 0, 0, 256, 0, 1, 256, 0],
  [1, 0, 0, 65536, 0, 65281, 256, 0],
  [1, 0, 0, 65536, 0, 256, 256, 0],
  [1, 0, 0, 65281, 0, 1, 256, 0],
  [1, 0, 0, 65281, 0, 65536, 256, 0],
  [1, 0, 0, 1, 0, 65536, 65536, 0],
  [1, 0, 0, 1, 0, 1, 65536, 0],
  [1, 0, 0, 256, 0, 65281, 65536, 0],
  [1, 0, 0, 256, 0, 256, 65536, 0],
  [1, 0, 0, 65536, 0, 1, 65536, 0],
  [1, 0, 0, 65536, 0, 65536, 65536, 0],
  [1, 0, 0, 65281, 0, 256, 65536, 0],
  [1, 0, 0, 65281, 0, 65281, 65536, 0],
  [1, 0, 0, 1, 0, 65281, 65281, 0],
  [1, 0, 0, 1, 0, 256, 65281, 0],
  [1, 0, 0, 256, 0, 1, 65281, 0],
  [1, 0, 0, 256, 0, 65536, 65281, 0],
  [1, 0, 0, 65536, 0, 256, 65281, 0],
  [1, 0, 0, 65536, 0, 65281, 65281, 0],
  [1, 0, 0, 65281, 0, 65536, 65281, 0],
  [1, 0, 0, 65281, 0, 1, 65281, 0],
  [0, 0, 1, 1, 0, 0, 1, 1],
  [0, 0, 1, 1, 0, 0, 1, 65536],
  [0, 0, 1, 256, 0, 0, 1, 256],
  [0, 0, 1, 256, 0, 0, 1, 65281],
  [0, 0, 1, 65536, 0, 0, 1, 65536],
  [0, 0, 1, 65536, 0, 0, 1, 1],
  [0, 0, 1, 65281, 0, 0, 1, 65281],
  [0, 0, 1, 65281, 0, 0, 1, 256],
  [0, 0, 1, 1, 0, 0, 256, 256],
  [0, 0, 1, 1, 0, 0, 256, 65281],
  [0, 0, 1, 256, 0, 0, 256, 65536],
  [0, 0, 1, 256, 0, 0, 256, 1],
  [0, 0, 1, 65536, 0, 0, 256, 65281],
  [0, 0, 1, 65536, 0, 0, 256, 256],
  [0, 0, 1, 65281, 0, 0, 256, 1],
  [0, 0, 1, 65281, 0, 0, 256, 65536],
  [0, 0, 1, 1, 0, 0, 65536, 65536],
  [0, 0, 1, 1, 0, 0, 65536, 1],
  [0, 0, 1, 256, 0, 0, 65536, 65281],
  [0, 0, 1, 256, 0, 0, 65536, 256],
  [0, 0, 1, 65536, 0, 0, 65536, 1],
  [0, 0, 1, 65536, 0, 0, 65536, 65536],
  [0, 0, 1, 65281, 0, 0, 65536, 256],
  [0, 0, 1, 65281, 0, 0, 65536, 65281],
  [0, 0, 1, 1, 0, 0, 65281, 65281],
  [0, 0, 1, 1, 0, 0, 65281, 256],
  [0, 0, 1, 256, 0, 0, 65281, 1],
  [0, 0, 1, 256, 0, 0, 65281, 65536],
  [0, 0, 1, 65536, 0, 0, 65281, 256],
  [0, 0, 1, 65536, 0, 0, 65281, 65281],
  [0, 0, 1, 65281, 0, 0, 65281, 65536],
  [0, 0, 1, 65281, 0, 0, 65281, 1],
  [0, 0, 1, 1, 1, 1, 0, 0],
  [0, 0, 1, 1, 1, 65536, 0, 0],
  [0, 0, 1, 256, 1, 256, 0, 0],
  [0, 0, 1, 256, 1, 65281, 0, 0],
  [0, 0, 1, 65536, 1, 65536, 0, 0],
  [0, 0, 1, 65536, 1, 1, 0, 0],
  [0, 0, 1, 65281, 1, 65281, 0, 0],
  [0, 0, 1, 65281, 1, 256, 0, 0],
  [0, 0, 1, 1, 256, 256, 0, 0],
  [0, 0, 1, 1, 256, 65281, 0, 0],
  [0, 0, 1, 256, 256, 65536, 0, 0],
  [0, 0, 1, 256, 256, 1, 0, 0],
  [0, 0, 1, 65536, 256, 65281, 0, 0],
  [0, 0, 1, 65536, 256, 256, 0, 0],
  [0, 0, 1, 65281, 256, 1, 0, 0],
  [0, 0, 1, 65281, 256, 65536, 0, 0],
  [0, 0, 1, 1, 65536, 65536, 0, 0],
  [0, 0, 1, 1, 65536, 1, 0, 0],
  [0, 0, 1, 256, 65536, 65281, 0, 0],
  [0, 0, 1, 256, 65536, 256, 0, 0],
  [0, 0, 1, 65536, 65536, 1, 0, 0],
  [0, 0, 1, 65536, 65536, 65536, 0, 0],
  [0, 0, 1, 65281, 65536, 256, 0, 0],
  [0, 0, 1, 65281, 65536, 65281, 0, 0],
  [0, 0, 1, 1, 65281, 65281, 0, 0],
  [0, 0, 1, 1, 65281, 256, 0, 0],
  [0, 0, 1, 256, 65281, 1, 0, 0],
  [0, 0, 1, 256, 65281, 65536, 0, 0],
  [0, 0, 1, 65536, 65281, 256, 0, 0],
  [0, 0, 1, 65536, 65281, 65281, 0, 0],
  [0, 0, 1, 65281, 65281, 65536, 0, 0],
  [0, 0, 1, 65281, 65281, 1, 0, 0],
  [0, 1, 1, 0, 0, 1, 1, 0],
  [0, 1, 1, 0, 0, 65536, 1, 0],
  [0, 256, 1, 0, 0, 256, 1, 0],
  [0, 256, 1, 0, 0, 65281, 1, 0],
  [0, 65536, 1, 0, 0, 65536, 1, 0],
  [0, 65536, 1, 0, 0, 1, 1, 0],
  [0, 65281, 1, 0, 0, 65281, 1, 0],
  [0, 65281, 1, 0, 0, 256, 1, 0],
  [0, 1, 1, 0, 0, 256, 256, 0],
  [0, 1, 1, 0, 0, 65281, 256, 0],
  [0, 256, 1, 0, 0, 65536, 256, 0],
  [0, 256, 1, 0, 0, 1, 256, 0],
  [0, 65536, 1, 0, 0, 65281, 256, 0],
  [0, 65536, 1, 0, 0, 256, 256, 0],
  [0, 65281, 1, 0, 0, 1, 256, 0],
  [0, 65281, 1, 0, 0, 65536, 256, 0],
  [0, 1, 1, 0, 0, 65536, 65536, 0],
  [0, 1, 1, 0, 0, 1, 65536, 0],
  [0, 256, 1, 0, 0, 65281, 65536, 0],
  [0, 256, 1, 0, 0, 256, 65536, 0],
  [0, 65536, 1, 0, 0, 1, 65536, 0],
  [0, 65536, 1, 0, 0, 65536, 65536, 0],
  [0, 65281, 1, 0, 0, 256, 65536, 0],
  [0, 65281, 1, 0, 0, 65281, 65536, 0],
  [0, 1, 1, 0, 0, 65281, 65281, 0],
  [0, 1, 1, 0, 0, 256, 65281, 0],
  [0, 256, 1, 0, 0, 1, 65281, 0],
  [0, 256, 1, 0, 0, 65536, 65281, 0],
  [0, 65536, 1, 0, 0, 256, 65281, 0],
  [0, 65536, 1, 0, 0, 65281, 65281, 0],
  [0, 65281, 1, 0, 0, 65536, 65281, 0],
  [0, 65281, 1, 0, 0, 1, 65281, 0],
  [0, 1, 1, 0, 1, 0, 0, 1],
  [0, 1, 1, 0, 1, 0, 0, 65536],
  [0, 256, 1, 0, 1, 0, 0, 256],
  [0, 256, 1, 0, 1, 0, 0, 65281],
  [0, 65536, 1, 0, 1, 0, 0, 65536],
  [0, 65536, 1, 0, 1, 0, 0, 1],
  [0, 65281, 1, 0, 1, 0, 0, 65281],
  [0, 65281, 1, 0, 1, 0, 0, 256],
  [0, 1, 1, 0, 256, 0, 0, 256],
  [0, 1, 1, 0, 256, 0, 0, 65281],
  [0, 256, 1, 0, 256, 0, 0, 65536],
  [0, 256, 1, 0, 256, 0, 0, 1],
  [0, 65536, 1, 0, 256, 0, 0, 65281],
  [0, 65536, 1, 0, 256, 0, 0, 256],
  [0, 65281, 1, 0, 256, 0, 0, 1],
  [0, 65281, 1, 0, 256, 0, 0, 65536],
  [0, 1, 1, 0, 65536, 0, 0, 65536],
  [0, 1, 1, 0, 65536, 0, 0, 1],
  [0, 256, 1, 0, 65536, 0, 0, 65281],
  [0, 256, 1, 0, 65536, 0, 0, 256],
  [0, 65536, 1, 0, 65536, 0, 0, 1],
  [0, 65536, 1, 0, 65536, 0, 0, 65536],
  [0, 65281, 1, 0, 65536, 0, 0, 256],
  [0, 65281, 1, 0, 65536, 0, 0, 65281],
  [0, 1, 1, 0, 65281, 0, 0, 65281],
  [0, 1, 1, 0, 65281, 0, 0, 256],
  [0, 256, 1, 0, 65281, 0, 0, 1],
  [0, 256, 1, 0, 65281, 0, 0, 65536],
  [0, 65536, 1, 0, 65281, 0, 0, 256],
  [0, 65536, 1, 0, 65281, 0, 0, 65281],
  [0, 65281, 1, 0, 65281, 0, 0, 65536],
  [0, 65281, 1, 0, 65281, 0, 0, 1],
  [1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 1, 0, 1, 0, 65536, 0],
  [1, 0, 256, 0, 1, 0, 256, 0],
  [1, 0, 256, 0, 1, 0, 65281, 0],
  [1, 0, 65536, 0, 1, 0, 65536, 0],
  [1, 0, 65536, 0, 1, 0, 1, 0],
  [1, 0, 65281, 0, 1, 0, 65281, 0],
  [1, 0, 65281, 0, 1, 0, 256, 0],
  [1, 0, 1, 0, 256, 0, 256, 0],
  [1, 0, 1, 0, 256, 0, 65281, 0],
  [1, 0, 256, 0, 256, 0, 65536, 0],
  [1, 0, 256, 0, 256, 0, 1, 0],
  [1, 0, 65536, 0, 256, 0, 65281, 0],
  [1, 0, 65536, 0, 256, 0, 256, 0],
  [1, 0, 65281, 0, 256, 0, 1, 0],
  [1, 0, 65281, 0, 256, 0, 65536, 0],
  [1, 0, 1, 0, 65536, 0, 65536, 0],
  [1, 0, 1, 0, 65536, 0, 1, 0],
  [1, 0, 256, 0, 65536, 0, 65281, 0],
  [1, 0, 256, 0, 65536, 0, 256, 0],
  [1, 0, 65536, 0, 65536, 0, 1, 0],
  [1, 0, 65536, 0, 65536, 0, 65536, 0],
  [1, 0, 65281, 0, 65536, 0, 256, 0],
  [1, 0, 65281, 0, 65536, 0, 65281, 0],
  [1, 0, 1, 0, 65281, 0, 65281, 0],
  [1, 0, 1, 0, 65281, 0, 256, 0],
  [1, 0, 256, 0, 65281, 0, 1, 0],
  [1, 0, 256, 0, 65281, 0, 65536, 0],
  [1, 0, 65536, 0, 65281, 0, 256, 0],
  [1, 0, 65536, 0, 65281, 0, 65281, 0],
  [1, 0, 65281, 0, 65281, 0, 65536, 0],
  [1, 0, 65281, 0, 65281, 0, 1, 0],
  [1, 0, 1, 0, 0, 1, 0, 1],
  [1, 0, 1, 0, 0, 1, 0, 65536],
  [1, 0, 256, 0, 0, 1, 0, 256],
  [1, 0, 256, 0, 0, 1, 0, 65281],
  [1, 0, 65536, 0, 0, 1, 0, 65536],
  [1, 0, 65536, 0, 0, 1, 0, 1],
  [1, 0, 65281, 0, 0, 1, 0, 65281],
  [1, 0, 65281, 0, 0, 1, 0, 256],
  [1, 0, 1, 0, 0, 256, 0, 256],
  [1, 0, 1, 0, 0, 256, 0, 65281],
  [1, 0, 256, 0, 0, 256, 0, 65536],
  [1, 0, 256, 0, 0, 256, 0, 1],
  [1, 0, 65536, 0, 0, 256, 0, 65281],
  [1, 0, 65536, 0, 0, 256, 0, 256],
  [1, 0, 65281, 0, 0, 256, 0, 1],
  [1, 0, 65281, 0, 0, 256, 0, 65536],
  [1, 0, 1, 0, 0, 65536, 0, 65536],
  [1, 0, 1, 0, 0, 65536, 0, 1],
  [1, 0, 256, 0, 0, 65536, 0, 65281],
  [1, 0, 256, 0, 0, 65536, 0, 256],
  [1, 0, 65536, 0, 0, 65536, 0, 1],
  [1, 0, 65536, 0, 0, 65536, 0, 65536],
  [1, 0, 65281, 0, 0, 65536, 0, 256],
  [1, 0, 65281, 0, 0, 65536, 0, 65281],
  [1, 0, 1, 0, 0, 65281, 0, 65281],
  [1, 0, 1, 0, 0, 65281, 0, 256],
  [1, 0, 256, 0, 0, 65281, 0, 1],
  [1, 0, 256, 0, 0, 65281, 0, 65536],
  [1, 0, 65536, 0, 0, 65281, 0, 256],
  [1, 0, 65536, 0, 0, 65281, 0, 65281],
  [1, 0, 65281, 0, 0, 65281, 0, 65536],
  [1, 0, 65281, 0, 0, 65281, 0, 1],
  [1, 0, 0, 1, 1, 0, 0, 1],
  [1, 0, 0, 1, 1, 0, 0, 65536],
  [1, 0, 0, 256, 1, 0, 0, 256],
  [1, 0, 0, 256, 1, 0, 0, 65281],
  [1, 0, 0, 65536, 1, 0, 0, 65536],
  [1, 0, 0, 65536, 1, 0, 0, 1],
  [1, 0, 0, 65281, 1, 0, 0, 65281],
  [1, 0, 0, 65281, 1, 0, 0, 256],
  [1, 0, 0, 1, 256, 0, 0, 256],
  [1, 0, 0, 1, 256, 0, 0, 65281],
  [1, 0, 0, 256, 256, 0, 0, 65536],
  [1, 0, 0, 256, 256, 0, 0, 1],
  [1, 0, 0, 65536, 256, 0, 0, 65281],
  [1, 0, 0, 65536, 256, 0, 0, 256],
  [1, 0, 0, 65281, 256, 0, 0, 1],
  [1, 0, 0, 65281, 256, 0, 0, 65536],
  [1, 0, 0, 1, 65536, 0, 0, 65536],
  [1, 0, 0, 1, 65536, 0, 0, 1],
  [1, 0, 0, 256, 65536, 0, 0, 65281],
  [1, 0, 0, 256, 65536, 0, 0, 256],
  [1, 0, 0, 65536, 65536, 0, 0, 1],
  [1, 0, 0, 65536, 65536, 0, 0, 65536],
  [1, 0, 0, 65281, 65536, 0, 0, 256],
  [1, 0, 0, 65281, 65536, 0, 0, 65281],
  [1, 0, 0, 1, 65281, 0, 0, 65281],
  [1, 0, 0, 1, 65281, 0, 0, 256],
  [1, 0, 0, 256, 65281, 0, 0, 1],
  [1, 0, 0, 256, 65281, 0, 0, 65536],
  [1, 0, 0, 65536, 65281, 0, 0, 256],
  [1, 0, 0, 65536, 65281, 0, 0, 65281],
  [1, 0, 0, 65281, 65281, 0, 0, 65536],
  [1, 0, 0, 65281, 65281, 0, 0, 1],
  [1, 0, 0, 1, 0, 1, 1, 0],
  [1, 0, 0, 1, 0, 1, 65536, 0],
  [1, 0, 0, 256, 0, 1, 256, 0],
  [1, 0, 0, 256, 0, 1, 65281, 0],
  [1, 0, 0, 65536, 0, 1, 65536, 0],
  [1, 0, 0, 65536, 0, 1, 1, 0],
  [1, 0, 0, 65281, 0, 1, 65281, 0],
  [1, 0, 0, 65281, 0, 1, 256, 0],
  [1, 0, 0, 1, 0, 256, 256, 0],
  [1, 0, 0, 1, 0, 256, 65281, 0],
  [1, 0, 0, 256, 0, 256, 65536, 0],
  [1, 0, 0, 256, 0, 256, 1, 0],
  [1, 0, 0, 65536, 0, 256, 65281, 0],
  [1, 0, 0, 65536, 0, 256, 256, 0],
  [1, 0, 0, 65281, 0, 256, 1, 0],
  [1, 0, 0, 65281, 0, 256, 65536, 0],
  [1, 0, 0, 1, 0, 65536, 65536, 0],
  [1, 0, 0, 1, 0, 65536, 1, 0],
  [1, 0, 0, 256, 0, 65536, 65281, 0],
  [1, 0, 0, 256, 0, 65536, 256, 0],
  [1, 0, 0, 65536, 0, 65536, 1, 0],
  [1, 0, 0, 65536, 0, 65536, 65536, 0],
  [1, 0, 0, 65281, 0, 65536, 256, 0],
  [1, 0, 0, 65281, 0, 65536, 65281, 0],
  [1, 0, 0, 1, 0, 65281, 65281, 0],
  [1, 0, 0, 1, 0, 65281, 256, 0],
  [1, 0, 0, 256, 0, 65281, 1, 0],
  [1, 0, 0, 256, 0, 65281, 65536, 0],
  [1, 0, 0, 65536, 0, 65281, 256, 0],
  [1, 0, 0, 65536, 0, 65281, 65281, 0],
  [1, 0, 0, 65281, 0, 65281, 65536, 0],
  [1, 0, 0, 65281, 0, 65281, 1, 0],
  [0, 1, 0, 1, 0, 1, 0, 1],
  [0, 1, 0, 1, 0, 1, 0, 65536],
  [0, 1, 0, 256, 0, 1, 0, 256],
  [0, 1, 0, 256, 0, 1, 0, 65281],
  [0, 1, 0, 65536, 0, 1, 0, 65536],
  [0, 1, 0, 65536, 0, 1, 0, 1],
  [0, 1, 0, 65281, 0, 1, 0, 65281],
  [0, 1, 0, 65281, 0, 1, 0, 256],
  [0, 1, 0, 1, 0, 256, 0, 256],
  [0, 1, 0, 1, 0, 256, 0, 65281],
  [0, 1, 0, 256, 0, 256, 0, 65536],
  [0, 1, 0, 256, 0, 256, 0, 1],
  [0, 1, 0, 65536, 0, 256, 0, 65281],
  [0, 1, 0, 65536, 0, 256, 0, 256],
  [0, 1, 0, 65281, 0, 256, 0, 1],
  [0, 1, 0, 65281, 0, 256, 0, 65536],
  [0, 1, 0, 1, 0, 65536, 0, 65536],
  [0, 1, 0, 1, 0, 65536, 0, 1],
  [0, 1, 0, 256, 0, 65536, 0, 65281],
  [0, 1, 0, 256, 0, 65536, 0, 256],
  [0, 1, 0, 65536, 0, 65536, 0, 1],
  [0, 1, 0, 65536, 0, 65536, 0, 65536],
  [0, 1, 0, 65281, 0, 65536, 0, 256],
  [0, 1, 0, 65281, 0, 65536, 0, 65281],
  [0, 1, 0, 1, 0, 65281, 0, 65281],
  [0, 1, 0, 1, 0, 65281, 0, 256],
  [0, 1, 0, 256, 0, 65281, 0, 1],
  [0, 1, 0, 256, 0, 65281, 0, 65536],
  [0, 1, 0, 65536, 0, 65281, 0, 256],
  [0, 1, 0, 65536, 0, 65281, 0, 65281],
  [0, 1, 0, 65281, 0, 65281, 0, 65536],
  [0, 1, 0, 65281, 0, 65281, 0, 1],
  [0, 1, 0, 1, 1, 0, 1, 0],
  [0, 1, 0, 1, 1, 0, 65536, 0],
  [0, 1, 0, 256, 1, 0, 256, 0],
  [0, 1, 0, 256, 1, 0, 65281, 0],
  [0, 1, 0, 65536, 1, 0, 65536, 0],
  [0, 1, 0, 65536, 1, 0, 1, 0],
  [0, 1, 0, 65281, 1, 0, 65281, 0],
  [0, 1, 0, 65281, 1, 0, 256, 0],
  [0, 1, 0, 1, 256, 0, 256, 0],
  [0, 1, 0, 1, 256, 0, 65281, 0],
  [0, 1, 0, 256, 256, 0, 65536, 0],
  [0, 1, 0, 256, 256, 0, 1, 0],
  [0, 1, 0, 65536, 256, 0, 65281, 0],
  [0, 1, 0, 65536, 256, 0, 256, 0],
  [0, 1, 0, 65281, 256, 0, 1, 0],
  [0, 1, 0, 65281, 256, 0, 65536, 0],
  [0, 1, 0, 1, 65536, 0, 65536, 0],
  [0, 1, 0, 1, 65536, 0, 1, 0],
  [0, 1, 0, 256, 65536, 0, 65281, 0],
  [0, 1, 0, 256, 65536, 0, 256, 0],
  [0, 1, 0, 65536, 65536, 0, 1, 0],
  [0, 1, 0, 65536, 65536, 0, 65536, 0],
  [0, 1, 0, 65281, 65536, 0, 256, 0],
  [0, 1, 0, 65281, 65536, 0, 65281, 0],
  [0, 1, 0, 1, 65281, 0, 65281, 0],
  [0, 1, 0, 1, 65281, 0, 256, 0],
  [0, 1, 0, 256, 65281, 0, 1, 0],
  [0, 1, 0, 256, 65281, 0, 65536, 0],
  [0, 1, 0, 65536, 65281, 0, 256, 0],
  [0, 1, 0, 65536, 65281, 0, 65281, 0],
  [0, 1, 0, 65281, 65281, 0, 65536, 0],
  [0, 1, 0, 65281, 65281, 0, 1, 0],
  [0, 1, 1, 0, 0, 1, 1, 0],
  [0, 1, 1, 0, 0, 1, 65536, 0],
  [0, 1, 256, 0, 0, 1, 256, 0],
  [0, 1, 256, 0, 0, 1, 65281, 0],
  [0, 1, 65536, 0, 0, 1, 65536, 0],
  [0, 1, 65536, 0, 0, 1, 1, 0],
  [0, 1, 65281, 0, 0, 1, 65281, 0],
  [0, 1, 65281, 0, 0, 1, 256, 0],
  [0, 1, 1, 0, 0, 256, 256, 0],
  [0, 1, 1, 0, 0, 256, 65281, 0],
  [0, 1, 256, 0, 0, 256, 65536, 0],
  [0, 1, 256, 0, 0, 256, 1, 0],
  [0, 1, 65536, 0, 0, 256, 65281, 0],
  [0, 1, 65536, 0, 0, 256, 256, 0],
  [0, 1, 65281, 0, 0, 256, 1, 0],
  [0, 1, 65281, 0, 0, 256, 65536, 0],
  [0, 1, 1, 0, 0, 65536, 65536, 0],
  [0, 1, 1, 0, 0, 65536, 1, 0],
  [0, 1, 256, 0, 0, 65536, 65281, 0],
  [0, 1, 256, 0, 0, 65536, 256, 0],
  [0, 1, 65536, 0, 0, 65536, 1, 0],
  [0, 1, 65536, 0, 0, 65536, 65536, 0],
  [0, 1, 65281, 0, 0, 65536, 256, 0],
  [0, 1, 65281, 0, 0, 65536, 65281, 0],
  [0, 1, 1, 0, 0, 65281, 65281, 0],
  [0, 1, 1, 0, 0, 65281, 256, 0],
  [0, 1, 256, 0, 0, 65281, 1, 0],
  [0, 1, 256, 0, 0, 65281, 65536, 0],
  [0, 1, 65536, 0, 0, 65281, 256, 0],
  [0, 1, 65536, 0, 0, 65281, 65281, 0],
  [0, 1, 65281, 0, 0, 65281, 65536, 0],
  [0, 1, 65281, 0, 0, 65281, 1, 0],
  [0, 1, 1, 0, 1, 0, 0, 1],
  [0, 1, 1, 0, 1, 0, 0, 65536],
  [0, 1, 256, 0, 1, 0, 0, 256],
  [0, 1, 256, 0, 1, 0, 0, 65281],
  [0, 1, 65536, 0, 1, 0, 0, 65536],
  [0, 1, 65536, 0, 1, 0, 0, 1],
  [0, 1, 65281, 0, 1, 0, 0, 65281],
  [0, 1, 65281, 0, 1, 0, 0, 256],
  [0, 1, 1, 0, 256, 0, 0, 256],
  [0, 1, 1, 0, 256, 0, 0, 65281],
  [0, 1, 256, 0, 256, 0, 0, 65536],
  [0, 1, 256, 0, 256, 0, 0, 1],
  [0, 1, 65536, 0, 256, 0, 0, 65281],
  [0, 1, 65536, 0, 256, 0, 0, 256],
  [0, 1, 65281, 0, 256, 0, 0, 1],
  [0, 1, 65281, 0, 256, 0, 0, 65536],
  [0, 1, 1, 0, 65536, 0, 0, 65536],
  [0, 1, 1, 0, 65536, 0, 0, 1],
  [0, 1, 256, 0, 65536, 0, 0, 65281],
  [0, 1, 256, 0, 65536, 0, 0, 256],
  [0, 1, 65536, 0, 65536, 0, 0, 1],
  [0, 1, 65536, 0, 65536, 0, 0, 65536],
  [0, 1, 65281, 0, 65536, 0, 0, 256],
  [0, 1, 65281, 0, 65536, 0, 0, 65281],
  [0, 1, 1, 0, 65281, 0, 0, 65281],
  [0, 1, 1, 0, 65281, 0, 0, 256],
  [0, 1, 256, 0, 65281, 0, 0, 1],
  [0, 1, 256, 0, 65281, 0, 0, 65536],
  [0, 1, 65536, 0, 65281, 0, 0, 256],
  [0, 1, 65536, 0, 65281, 0, 0, 65281],
  [0, 1, 65281, 0, 65281, 0, 0, 65536],
  [0, 1, 65281, 0, 65281, 0, 0, 1],
  [1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 65536, 1, 1, 1, 65536],
  [1, 1, 1, 1, 1, 65536, 1, 65536],
  [1, 1, 1, 65536, 1, 65536, 1, 1],
  [1, 1, 1, 1, 1, 1, 65536, 65536],
  [1, 1, 1, 65536, 1, 1, 65536, 1],
  [1, 1, 1, 1, 1, 65536, 65536, 1],
  [1, 1, 1, 65536, 1, 65536, 65536, 65536],
  [1, 256, 1, 256, 1, 256, 1, 256],
  [1, 256, 1, 65281, 1, 256, 1, 65281],
  [1, 256, 1, 256, 1, 65281, 1, 65281],
  [1, 256, 1, 65281, 1, 65281, 1, 256],
  [1, 256, 1, 256, 1, 256, 65536, 65281],
  [1, 256, 1, 65281, 1, 256, 65536, 256],
  [1, 256, 1, 256, 1, 65281, 65536, 256],
  [1, 256, 1, 65281, 1, 65281, 65536, 65281],
  [1, 65536, 1, 65536, 1, 65536, 1, 65536],
  [1, 65536, 1, 1, 1, 65536, 1, 1],
  [1, 65536, 1, 65536, 1, 1, 1, 1],
  [1, 65536, 1, 1, 1, 1, 1, 65536],
  [1, 65536, 1, 65536, 1, 65536, 65536, 1],
  [1, 65536, 1, 1, 1, 65536, 65536, 65536],
  [1, 65536, 1, 65536, 1, 1, 65536, 65536],
  [1, 65536, 1, 1, 1, 1, 65536, 1],
  [1, 65281, 1, 65281, 1, 65281, 1, 65281],
  [1, 65281, 1, 256, 1, 65281, 1, 256],
  [1, 65281, 1, 65281, 1, 256, 1, 256],
  [1, 65281, 1, 256, 1, 256, 1, 65281],
  [1, 65281, 1, 65281, 1, 65281, 65536, 256],
  [1, 65281, 1, 256, 1, 65281, 65536, 65281],
  [1, 65281, 1, 65281, 1, 256, 65536, 65281],
  [1, 65281, 1, 256, 1, 256, 65536, 256],
  [1, 1, 256, 256, 1, 1, 256, 256],
  [1, 1, 256, 65281, 1, 1, 256, 65281],
  [1, 1, 256, 256, 1, 65536, 256, 65281],
  [1, 1, 256, 65281, 1, 65536, 256, 256],
  [1, 1, 256, 256, 1, 1, 65281, 65281],
  [1, 1, 256, 65281, 1, 1, 65281, 256],
  [1, 1, 256, 256, 1, 65536, 65281, 256],
  [1, 1, 256, 65281, 1, 65536, 65281, 65281],
  [1, 256, 256, 65536, 1, 256, 256, 65536],
  [1, 256, 256, 1, 1, 256, 256, 1],
  [1, 256, 256, 65536, 1, 65281, 256, 1],
  [1, 256, 256, 1, 1, 65281, 256, 65536],
  [1, 256, 256, 65536, 1, 256, 65281, 1],
  [1, 256, 256, 1, 1, 256, 65281, 65536],
  [1, 256, 256, 65536, 1, 65281, 65281, 65536],
  [1, 256, 256, 1, 1, 65281, 65281, 1],
  [1, 65536, 256, 65281, 1, 65536, 256, 65281],
  [1, 65536, 256, 256, 1, 65536, 256, 256],
  [1, 65536, 256, 65281, 1, 1, 256, 256],
  [1, 65536, 256, 256, 1, 1, 256, 65281],
  [1, 65536, 256, 65281, 1, 65536, 65281, 256],
  [1, 65536, 256, 256, 1, 65536, 65281, 65281],
  [1, 65536, 256, 65281, 1, 1, 65281, 65281],
  [1, 65536, 256, 256, 1, 1, 65281, 256],
  [1, 65281, 256, 1, 1, 65281, 256, 1],
  [1, 65281, 256, 65536, 1, 65281, 256, 65536],
  [1, 65281, 256, 1, 1, 256, 256, 65536],
  [1, 65281, 256, 65536, 1, 256, 256, 1],
  [1, 65281, 256, 1, 1, 65281, 65281, 65536],
  [1, 65281, 256, 65536, 1, 65281, 65281, 1],
  [1, 65281, 256, 1, 1, 256, 65281, 1],
  [1, 65281, 256, 65536, 1, 256, 65281, 65536],
  [1, 1, 65536, 65536, 1, 1, 65536, 65536],
  [1, 1, 65536, 1, 1, 1, 65536, 1],
  [1, 1, 65536, 65536, 1, 65536, 65536, 1],
  [1, 1, 65536, 1, 1, 65536, 65536, 65536],
  [1, 1, 65536, 65536, 1, 1, 1, 1],
  [1, 1, 65536, 1, 1, 1, 1, 65536],
  [1, 1, 65536, 65536, 1, 65536, 1, 65536],
  [1, 1, 65536, 1, 1, 65536, 1, 1],
  [1, 256, 65536, 65281, 1, 256, 65536, 65281],
  [1, 256, 65536, 256, 1, 256, 65536, 256],
  [1, 256, 65536, 65281, 1, 65281, 65536, 256],
  [1, 256, 65536, 256, 1, 65281, 65536, 65281],
  [1, 256, 65536, 65281, 1, 256, 1, 256],
  [1, 256, 65536, 256, 1, 256, 1, 65281],
  [1, 256, 65536, 65281, 1, 65281, 1, 65281],
  [1, 256, 65536, 256, 1, 65281, 1, 256],
  [1, 65536, 65536, 1, 1, 65536, 65536, 1],
  [1, 65536, 65536, 65536, 1, 65536, 65536, 65536],
  [1, 65536, 65536, 1, 1, 1, 65536, 65536],
  [1, 65536, 65536, 65536, 1, 1, 65536, 1],
  [1, 65536, 65536, 1, 1, 65536, 1, 65536],
  [1, 65536, 65536, 65536, 1, 65536, 1, 1],
  [1, 65536, 65536, 1, 1, 1, 1, 1],
  [1, 65536, 65536, 65536, 1, 1, 1, 65536],
  [1, 65281, 65536, 256, 1, 65281, 65536, 256],
  [1, 65281, 65536, 65281, 1, 65281, 65536, 65281],
  [1, 65281, 65536, 256, 1, 256, 65536, 65281],
  [1, 65281, 65536, 65281, 1, 256, 65536, 256],
  [1, 65281, 65536, 256, 1, 65281, 1, 65281],
  [1, 65281, 65536, 65281, 1, 65281, 1, 256],
  [1, 65281, 65536, 256, 1, 256, 1, 256],
  [1, 65281, 65536, 65281, 1, 256, 1, 65281],
  [1, 1, 65281, 65281, 1, 1, 65281, 65281],
  [1, 1, 65281, 256, 1, 1, 65281, 256],
  [1, 1, 65281, 65281, 1, 65536, 65281, 256],
  [1, 1, 65281, 256, 1, 65536, 65281, 65281],
  [1, 1, 65281, 65281, 1, 1, 256, 256],
  [1, 1, 65281, 256, 1, 1, 256, 65281],
  [1, 1, 65281, 65281, 1, 65536, 256, 65281],
  [1, 1, 65281, 256, 1, 65536, 256, 256],
  [1, 256, 65281, 1, 1, 256, 65281, 1],
  [1, 256, 65281, 65536, 1, 256, 65281, 65536],
  [1, 256, 65281, 1, 1, 65281, 65281, 65536],
  [1, 256, 65281, 65536, 1, 65281, 65281, 1],
  [1, 256, 65281, 1, 1, 256, 256, 65536],
  [1, 256, 65281, 65536, 1, 256, 256, 1],
  [1, 256, 65281, 1, 1, 65281, 256, 1],
  [1, 256, 65281, 65536, 1, 65281, 256, 65536],
  [1, 65536, 65281, 256, 1, 65536, 65281, 256],
  [1, 65536, 65281, 65281, 1, 65536, 65281, 65281],
  [1, 65536, 65281, 256, 1, 1, 65281, 65281],
  [1, 65536, 65281, 65281, 1, 1, 65281, 256],
  [1, 65536, 65281, 256, 1, 65536, 256, 65281],
  [1, 65536, 65281, 65281, 1, 65536, 256, 256],
  [1, 65536, 65281, 256, 1, 1, 256, 256],
  [1, 65536, 65281, 65281, 1, 1, 256, 65281],
  [1, 65281, 65281, 65536, 1, 65281, 65281, 65536],
  [1, 65281, 65281, 1, 1, 65281, 65281, 1],
  [1, 65281, 65281, 65536, 1, 256, 65281, 1],
  [1, 65281, 65281, 1, 1, 256, 65281, 65536],
  [1, 65281, 65281, 65536, 1, 65281, 256, 1],
  [1, 65281, 65281, 1, 1, 65281, 256, 65536],
  [1, 65281, 65281, 65536, 1, 256, 256, 65536],
  [1, 65281, 65281, 1, 1, 256, 256, 1],
  [1, 1, 1, 1, 256, 256, 256, 256],
  [1, 1, 1, 65536, 256, 256, 256, 65281],
  [1, 1, 1, 1, 256, 65281, 256, 65281],
  [1, 1, 1, 65536, 256, 65281, 256, 256],
  [1, 1, 1, 1, 256, 256, 65281, 65281],
  [1, 1, 1, 65536, 256, 256, 65281, 256],
  [1, 1, 1, 1, 256, 65281, 65281, 256],
  [1, 1, 1, 65536, 256, 65281, 65281, 65281],
  [1, 256, 1, 256, 256, 65536, 256, 65536],
  [1, 256, 1, 65281, 256, 65536, 256, 1],
  [1, 256, 1, 256, 256, 1, 256, 1],
  [1, 256, 1, 65281, 256, 1, 256, 65536],
  [1, 256, 1, 256, 256, 65536, 65281, 1],
  [1, 256, 1, 65281, 256, 65536, 65281, 65536],
  [1, 256, 1, 256, 256, 1, 65281, 65536],
  [1, 256, 1, 65281, 256, 1, 65281, 1],
  [1, 65536, 1, 65536, 256, 65281, 256, 65281],
  [1, 65536, 1, 1, 256, 65281, 256, 256],
  [1, 65536, 1, 65536, 256, 256, 256, 256],
  [1, 65536, 1, 1, 256, 256, 256, 65281],
  [1, 65536, 1, 65536, 256, 65281, 65281, 256],
  [1, 65536, 1, 1, 256, 65281, 65281, 65281],
  [1, 65536, 1, 65536, 256, 256, 65281, 65281],
  [1, 65536, 1, 1, 256, 256, 65281, 256],
  [1, 65281, 1, 65281, 256, 1, 256, 1],
  [1, 65281, 1, 256, 256, 1, 256, 65536],
  [1, 65281, 1, 65281, 256, 65536, 256, 65536],
  [1, 65281, 1, 256, 256, 65536, 256, 1],
  [1, 65281, 1, 65281, 256, 1, 65281, 65536],
  [1, 65281, 1, 256, 256, 1, 65281, 1],
  [1, 65281, 1, 65281, 256, 65536, 65281, 1],
  [1, 65281, 1, 256, 256, 65536, 65281, 65536],
  [1, 1, 256, 256, 256, 256, 65536, 65536],
  [1, 1, 256, 65281, 256, 256, 65536, 1],
  [1, 1, 256, 256, 256, 65281, 65536, 1],
  [1, 1, 256, 65281, 256, 65281, 65536, 65536],
  [1, 1, 256, 256, 256, 256, 1, 1],
  [1, 1, 256, 65281, 256, 256, 1, 65536],
  [1, 1, 256, 256, 256, 65281, 1, 65536],
  [1, 1, 256, 65281, 256, 65281, 1, 1],
  [1, 256, 256, 65536, 256, 65536, 65536, 65281],
  [1, 256, 256, 1, 256, 65536, 65536, 256],
  [1, 256, 256, 65536, 256, 1, 65536, 256],
  [1, 256, 256, 1, 256, 1, 65536, 65281],
  [1, 256, 256, 65536, 256, 65536, 1, 256],
  [1, 256, 256, 1, 256, 65536, 1, 65281],
  [1, 256, 256, 65536, 256, 1, 1, 65281],
  [1, 256, 256, 1, 256, 1, 1, 256],
  [1, 65536, 256, 65281, 256, 65281, 65536, 1],
  [1, 65536, 256, 256, 256, 65281, 65536, 65536],
  [1, 65536, 256, 65281, 256, 256, 65536, 65536],
  [1, 65536, 256, 256, 256, 256, 65536, 1],
  [1, 65536, 256, 65281, 256, 65281, 1, 65536],
  [1, 65536, 256, 256, 256, 65281, 1, 1],
  [1, 65536, 256, 65281, 256, 256, 1, 1],
  [1, 65536, 256, 256, 256, 256, 1, 65536],
  [1, 65281, 256, 1, 256, 1, 65536, 256],
  [1, 65281, 256, 65536, 256, 1, 65536, 65281],
  [1, 65281, 256, 1, 256, 65536, 65536, 65281],
  [1, 65281, 256, 65536, 256, 65536, 65536, 256],
  [1, 65281, 256, 1, 256, 1, 1, 65281],
  [1, 65281, 256, 65536, 256, 1, 1, 256],
  [1, 65281, 256, 1, 256, 65536, 1, 256],
  [1, 65281, 256, 65536, 256, 65536, 1, 65281],
  [1, 1, 65536, 65536, 256, 256, 65281, 65281],
  [1, 1, 65536, 1, 256, 256, 65281, 256],
  [1, 1, 65536, 65536, 256, 65281, 65281, 256],
  [1, 1, 65536, 1, 256, 65281, 65281, 65281],
  [1, 1, 65536, 65536, 256, 256, 256, 256],
  [1, 1, 65536, 1, 256, 256, 256, 65281],
  [1, 1, 65536, 65536, 256, 65281, 256, 65281],
  [1, 1, 65536, 1, 256, 65281, 256, 256],
  [1, 256, 65536, 65281, 256, 65536, 65281, 1],
  [1, 256, 65536, 256, 256, 65536, 65281, 65536],
  [1, 256, 65536, 65281, 256, 1, 65281, 65536],
  [1, 256, 65536, 256, 256, 1, 65281, 1],
  [1, 256, 65536, 65281, 256, 65536, 256, 65536],
  [1, 256, 65536, 256, 256, 65536, 256, 1],
  [1, 256, 65536, 65281, 256, 1, 256, 1],
  [1, 256, 65536, 256, 256, 1, 256, 65536],
  [1, 65536, 65536, 1, 256, 65281, 65281, 256],
  [1, 65536, 65536, 65536, 256, 65281, 65281, 65281],
  [1, 65536, 65536, 1, 256, 256, 65281, 65281],
  [1, 65536, 65536, 65536, 256, 256, 65281, 256],
  [1, 65536, 65536, 1, 256, 65281, 256, 65281],
  [1, 65536, 65536, 65536, 256, 65281, 256, 256],
  [1, 65536, 65536, 1, 256, 256, 256, 256],
  [1, 65536, 65536, 65536, 256, 256, 256, 65281],
  [1, 65281, 65536, 256, 256, 1, 65281, 65536],
  [1, 65281, 65536, 65281, 256, 1, 65281, 1],
  [1, 65281, 65536, 256, 256, 65536, 65281, 1],
  [1, 65281, 65536, 65281, 256, 65536, 65281, 65536],
  [1, 65281, 65536, 256, 256, 1, 256, 1],
  [1, 65281, 65536, 65281, 256, 1, 256, 65536],
  [1, 65281, 65536, 256, 256, 65536, 256, 65536],
  [1, 65281, 65536, 65281, 256, 65536, 256, 1],
  [1, 1, 65281, 65281, 256, 256, 1, 1],
  [1, 1, 65281, 256, 256, 256, 1, 65536],
  [1, 1, 65281, 65281, 256, 65281, 1, 65536],
  [1, 1, 65281, 256, 256, 65281, 1, 1],
  [1, 1, 65281, 65281, 256, 256, 65536, 65536],
  [1, 1, 65281, 256, 256, 256, 65536, 1],
  [1, 1, 65281, 65281, 256, 65281, 65536, 1],
  [1, 1, 65281, 256, 256, 65281, 65536, 65536],
  [1, 256, 65281, 1, 256, 65536, 1, 256],
  [1, 256, 65281, 65536, 256, 65536, 1, 65281],
  [1, 256, 65281, 1, 256, 1, 1, 65281],
  [1, 256, 65281, 65536, 256, 1, 1, 256],
  [1, 256, 65281, 1, 256, 65536, 65536, 65281],
  [1, 256, 65281, 65536, 256, 65536, 65536, 256],
  [1, 256, 65281, 1, 256, 1, 65536, 256],
  [1, 256, 65281, 65536, 256, 1, 65536, 65281],
  [1, 65536, 65281, 256, 256, 65281, 1, 65536],
  [1, 65536, 65281, 65281, 256, 65281, 1, 1],
  [1, 65536, 65281, 256, 256, 256, 1, 1],
  [1, 65536, 65281, 65281, 256, 256, 1, 65536],
  [1, 65536, 65281, 256, 256, 65281, 65536, 1],
  [1, 65536, 65281, 65281, 256, 65281, 65536, 65536],
  [1, 65536, 65281, 256, 256, 256, 65536, 65536],
  [1, 65536, 65281, 65281, 256, 256, 65536, 1],
  [1, 65281, 65281, 65536, 256, 1, 1, 65281],
  [1, 65281, 65281, 1, 256, 1, 1, 256],
  [1, 65281, 65281, 65536, 256, 65536, 1, 256],
  [1, 65281, 65281, 1, 256, 65536, 1, 65281],
  [1, 65281, 65281, 65536, 256, 1, 65536, 256],
  [1, 65281, 65281, 1, 256, 1, 65536, 65281],
  [1, 65281, 65281, 65536, 256, 65536, 65536, 65281],
  [1, 65281, 65281, 1, 256, 65536, 65536, 256],
  [1, 1, 1, 1, 65536, 65536, 65536, 65536],
  [1, 1, 1, 65536, 65536, 65536, 65536, 1],
  [1, 1, 1, 1, 65536, 1, 65536, 1],
  [1, 1, 1, 65536, 65536, 1, 65536, 65536],
  [1, 1, 1, 1, 65536, 65536, 1, 1],
  [1, 1, 1, 65536, 65536, 65536, 1, 65536],
  [1, 1, 1, 1, 65536, 1, 1, 65536],
  [1, 1, 1, 65536, 65536, 1, 1, 1],
  [1, 256, 1, 256, 65536, 65281, 65536, 65281],
  [1, 256, 1, 65281, 65536, 65281, 65536, 256],
  [1, 256, 1, 256, 65536, 256, 65536, 256],
  [1, 256, 1, 65281, 65536, 256, 65536, 65281],
  [1, 256, 1, 256, 65536, 65281, 1, 256],
  [1, 256, 1, 65281, 65536, 65281, 1, 65281],
  [1, 256, 1, 256, 65536, 256, 1, 65281],
  [1, 256, 1, 65281, 65536, 256, 1, 256],
  [1, 65536, 1, 65536, 65536, 1, 65536, 1],
  [1, 65536, 1, 1, 65536, 1, 65536, 65536],
  [1, 65536, 1, 65536, 65536, 65536, 65536, 65536],
  [1, 65536, 1, 1, 65536, 65536, 65536, 1],
  [1, 65536, 1, 65536, 65536, 1, 1, 65536],
  [1, 65536, 1, 1, 65536, 1, 1, 1],
  [1, 65536, 1, 65536, 65536, 65536, 1, 1],
  [1, 65536, 1, 1, 65536, 65536, 1, 65536],
  [1, 65281, 1, 65281, 65536, 256, 65536, 256],
  [1, 65281, 1, 256, 65536, 256, 65536, 65281],
  [1, 65281, 1, 65281, 65536, 65281, 65536, 65281],
  [1, 65281, 1, 256, 65536, 65281, 65536, 256],
  [1, 65281, 1, 65281, 65536, 256, 1, 65281],
  [1, 65281, 1, 256, 65536, 256, 1, 256],
  [1, 65281, 1, 65281, 65536, 65281, 1, 256],
  [1, 65281, 1, 256, 65536, 65281, 1, 65281],
  [1, 1, 256, 256, 65536, 65536, 65281, 65281],
  [1, 1, 256, 65281, 65536, 65536, 65281, 256],
  [1, 1, 256, 256, 65536, 1, 65281, 256],
  [1, 1, 256, 65281, 65536, 1, 65281, 65281],
  [1, 1, 256, 256, 65536, 65536, 256, 256],
  [1, 1, 256, 65281, 65536, 65536, 256, 65281],
  [1, 1, 256, 256, 65536, 1, 256, 65281],
  [1, 1, 256, 65281, 65536, 1, 256, 256],
  [1, 256, 256, 65536, 65536, 65281, 65281, 1],
  [1, 256, 256, 1, 65536, 65281, 65281, 65536],
  [1, 256, 256, 65536, 65536, 256, 65281, 65536],
  [1, 256, 256, 1, 65536, 256, 65281, 1],
  [1, 256, 256, 65536, 65536, 65281, 256, 65536],
  [1, 256, 256, 1, 65536, 65281, 256, 1],
  [1, 256, 256, 65536, 65536, 256, 256, 1],
  [1, 256, 256, 1, 65536, 256, 256, 65536],
  [1, 65536, 256, 65281, 65536, 1, 65281, 256],
  [1, 65536, 256, 256, 65536, 1, 65281, 65281],
  [1, 65536, 256, 65281, 65536, 65536, 65281, 65281],
  [1, 65536, 256, 256, 65536, 65536, 65281, 256],
  [1, 65536, 256, 65281, 65536, 1, 256, 65281],
  [1, 65536, 256, 256, 65536, 1, 256, 256],
  [1, 65536, 256, 65281, 65536, 65536, 256, 256],
  [1, 65536, 256, 256, 65536, 65536, 256, 65281],
  [1, 65281, 256, 1, 65536, 256, 65281, 65536],
  [1, 65281, 256, 65536, 65536, 256, 65281, 1],
  [1, 65281, 256, 1, 65536, 65281, 65281, 1],
  [1, 65281, 256, 65536, 65536, 65281, 65281, 65536],
  [1, 65281, 256, 1, 65536, 256, 256, 1],
  [1, 65281, 256, 65536, 65536, 256, 256, 65536],
  [1, 65281, 256, 1, 65536, 65281, 256, 65536],
  [1, 65281, 256, 65536, 65536, 65281, 256, 1],
  [1, 1, 65536, 65536, 65536, 65536, 1, 1],
  [1, 1, 65536, 1, 65536, 65536, 1, 65536],
  [1, 1, 65536, 65536, 65536, 1, 1, 65536],
  [1, 1, 65536, 1, 65536, 1, 1, 1],
  [1, 1, 65536, 65536, 65536, 65536, 65536, 65536],
  [1, 1, 65536, 1, 65536, 65536, 65536, 1],
  [1, 1, 65536, 65536, 65536, 1, 65536, 1],
  [1, 1, 65536, 1, 65536, 1, 65536, 65536],
  [1, 256, 65536, 65281, 65536, 65281, 1, 256],
  [1, 256, 65536, 256, 65536, 65281, 1, 65281],
  [1, 256, 65536, 65281, 65536, 256, 1, 65281],
  [1, 256, 65536, 256, 65536, 256, 1, 256],
  [1, 256, 65536, 65281, 65536, 65281, 65536, 65281],
  [1, 256, 65536, 256, 65536, 65281, 65536, 256],
  [1, 256, 65536, 65281, 65536, 256, 65536, 256],
  [1, 256, 65536, 256, 65536, 256, 65536, 65281],
  [1, 65536, 65536, 1, 65536, 1, 1, 65536],
  [1, 65536, 65536, 65536, 65536, 1, 1, 1],
  [1, 65536, 65536, 1, 65536, 65536, 1, 1],
  [1, 65536, 65536, 65536, 65536, 65536, 1, 65536],
  [1, 65536, 65536, 1, 65536, 1, 65536, 1],
  [1, 65536, 65536, 65536, 65536, 1, 65536, 65536],
  [1, 65536, 65536, 1, 65536, 65536, 65536, 65536],
  [1, 65536, 65536, 65536, 65536, 65536, 65536, 1],
  [1, 65281, 65536, 256, 65536, 256, 1, 65281],
  [1, 65281, 65536, 65281, 65536, 256, 1, 256],
  [1, 65281, 65536, 256, 65536, 65281, 1, 256],
  [1, 65281, 65536, 65281, 65536, 65281, 1, 65281],
  [1, 65281, 65536, 256, 65536, 256, 65536, 256],
  [1, 65281, 65536, 65281, 65536, 256, 65536, 65281],
  [1, 65281, 65536, 256, 65536, 65281, 65536, 65281],
  [1, 65281, 65536, 65281, 65536, 65281, 65536, 256],
  [1, 1, 65281, 65281, 65536, 65536, 256, 256],
  [1, 1, 65281, 256, 65536, 65536, 256, 65281],
  [1, 1, 65281, 65281, 65536, 1, 256, 65281],
  [1, 1, 65281, 256, 65536, 1, 256, 256],
  [1, 1, 65281, 65281, 65536, 65536, 65281, 65281],
  [1, 1, 65281, 256, 65536, 65536, 65281, 256],
  [1, 1, 65281, 65281, 65536, 1, 65281, 256],
  [1, 1, 65281, 256, 65536, 1, 65281, 65281],
  [1, 256, 65281, 1, 65536, 65281, 256, 65536],
  [1, 256, 65281, 65536, 65536, 65281, 256, 1],
  [1, 256, 65281, 1, 65536, 256, 256, 1],
  [1, 256, 65281, 65536, 65536, 256, 256, 65536],
  [1, 256, 65281, 1, 65536, 65281, 65281, 1],
  [1, 256, 65281, 65536, 65536, 65281, 65281, 65536],
  [1, 256, 65281, 1, 65536, 256, 65281, 65536],
  [1, 256, 65281, 65536, 65536, 256, 65281, 1],
  [1, 65536, 65281, 256, 65536, 1, 256, 65281],
  [1, 65536, 65281, 65281, 65536, 1, 256, 256],
  [1, 65536, 65281, 256, 65536, 65536, 256, 256],
  [1, 65536, 65281, 65281, 65536, 65536, 256, 65281],
  [1, 65536, 65281, 256, 65536, 1, 65281, 256],
  [1, 65536, 65281, 65281, 65536, 1, 65281, 65281],
  [1, 65536, 65281, 256, 65536, 65536, 65281, 65281],
  [1, 65536, 65281, 65281, 65536, 65536, 65281, 256],
  [1, 65281, 65281, 65536, 65536, 256, 256, 1],
  [1, 65281, 65281, 1, 65536, 256, 256, 65536],
  [1, 65281, 65281, 65536, 65536, 65281, 256, 65536],
  [1, 65281, 65281, 1, 65536, 65281, 256, 1],
  [1, 65281, 65281, 65536, 65536, 256, 65281, 65536],
  [1, 65281, 65281, 1, 65536, 256, 65281, 1],
  [1, 65281, 65281, 65536, 65536, 65281, 65281, 1],
  [1, 65281, 65281, 1, 65536, 65281, 65281, 65536],
  [1, 1, 1, 1, 65281, 65281, 65281, 65281],
  [1, 1, 1, 65536, 65281, 65281, 65281, 256],
  [1, 1, 1, 1, 65281, 256, 65281, 256],
  [1, 1, 1, 65536, 65281, 256, 65281, 65281],
  [1, 1, 1, 1, 65281, 65281, 256, 256],
  [1, 1, 1, 65536, 65281, 65281, 256, 65281],
  [1, 1, 1, 1, 65281, 256, 256, 65281],
  [1, 1, 1, 65536, 65281, 256, 256, 256],
  [1, 256, 1, 256, 65281, 1, 65281, 1],
  [1, 256, 1, 65281, 65281, 1, 65281, 65536],
  [1, 256, 1, 256, 65281, 65536, 65281, 65536],
  [1, 256, 1, 65281, 65281, 65536, 65281, 1],
  [1, 256, 1, 256, 65281, 1, 256, 65536],
  [1, 256, 1, 65281, 65281, 1, 256, 1],
  [1, 256, 1, 256, 65281, 65536, 256, 1],
  [1, 256, 1, 65281, 65281, 65536, 256, 65536],
  [1, 65536, 1, 65536, 65281, 256, 65281, 256],
  [1, 65536, 1, 1, 65281, 256, 65281, 65281],
  [1, 65536, 1, 65536, 65281, 65281, 65281, 65281],
  [1, 65536, 1, 1, 65281, 65281, 65281, 256],
  [1, 65536, 1, 65536, 65281, 256, 256, 65281],
  [1, 65536, 1, 1, 65281, 256, 256, 256],
  [1, 65536, 1, 65536, 65281, 65281, 256, 256],
  [1, 65536, 1, 1, 65281, 65281, 256, 65281],
  [1, 65281, 1, 65281, 65281, 65536, 65281, 65536],
  [1, 65281, 1, 256, 65281, 65536, 65281, 1],
  [1, 65281, 1, 65281, 65281, 1, 65281, 1],
  [1, 65281, 1, 256, 65281, 1, 65281, 65536],
  [1, 65281, 1, 65281, 65281, 65536, 256, 1],
  [1, 65281, 1, 256, 65281, 65536, 256, 65536],
  [1, 65281, 1, 65281, 65281, 1, 256, 65536],
  [1, 65281, 1, 256, 65281, 1, 256, 1],
  [1, 1, 256, 256, 65281, 65281, 1, 1],
  [1, 1, 256, 65281, 65281, 65281, 1, 65536],
  [1, 1, 256, 256, 65281, 256, 1, 65536],
  [1, 1, 256, 65281, 65281, 256, 1, 1],
  [1, 1, 256, 256, 65281, 65281, 65536, 65536],
  [1, 1, 256, 65281, 65281, 65281, 65536, 1],
  [1, 1, 256, 256, 65281, 256, 65536, 1],
  [1, 1, 256, 65281, 65281, 256, 65536, 65536],
  [1, 256, 256, 65536, 65281, 1, 1, 256],
  [1, 256, 256, 1, 65281, 1, 1, 65281],
  [1, 256, 256, 65536, 65281, 65536, 1, 65281],
  [1, 256, 256, 1, 65281, 65536, 1, 256],
  [1, 256, 256, 65536, 65281, 1, 65536, 65281],
  [1, 256, 256, 1, 65281, 1, 65536, 256],
  [1, 256, 256, 65536, 65281, 65536, 65536, 256],
  [1, 256, 256, 1, 65281, 65536, 65536, 65281],
  [1, 65536, 256, 65281, 65281, 256, 1, 65536],
  [1, 65536, 256, 256, 65281, 256, 1, 1],
  [1, 65536, 256, 65281, 65281, 65281, 1, 1],
  [1, 65536, 256, 256, 65281, 65281, 1, 65536],
  [1, 65536, 256, 65281, 65281, 256, 65536, 1],
  [1, 65536, 256, 256, 65281, 256, 65536, 65536],
  [1, 65536, 256, 65281, 65281, 65281, 65536, 65536],
  [1, 65536, 256, 256, 65281, 65281, 65536, 1],
  [1, 65281, 256, 1, 65281, 65536, 1, 65281],
  [1, 65281, 256, 65536, 65281, 65536, 1, 256],
  [1, 65281, 256, 1, 65281, 1, 1, 256],
  [1, 65281, 256, 65536, 65281, 1, 1, 65281],
  [1, 65281, 256, 1, 65281, 65536, 65536, 256],
  [1, 65281, 256, 65536, 65281, 65536, 65536, 65281],
  [1, 65281, 256, 1, 65281, 1, 65536, 65281],
  [1, 65281, 256, 65536, 65281, 1, 65536, 256],
  [1, 1, 65536, 65536, 65281, 65281, 256, 256],
  [1, 1, 65536, 1, 65281, 65281, 256, 65281],
  [1, 1, 65536, 65536, 65281, 256, 256, 65281],
  [1, 1, 65536, 1, 65281, 256, 256, 256],
  [1, 1, 65536, 65536, 65281, 65281, 65281, 65281],
  [1, 1, 65536, 1, 65281, 65281, 65281, 256],
  [1, 1, 65536, 65536, 65281, 256, 65281, 256],
  [1, 1, 65536, 1, 65281, 256, 65281, 65281],
  [1, 256, 65536, 65281, 65281, 1, 256, 65536],
  [1, 256, 65536, 256, 65281, 1, 256, 1],
  [1, 256, 65536, 65281, 65281, 65536, 256, 1],
  [1, 256, 65536, 256, 65281, 65536, 256, 65536],
  [1, 256, 65536, 65281, 65281, 1, 65281, 1],
  [1, 256, 65536, 256, 65281, 1, 65281, 65536],
  [1, 256, 65536, 65281, 65281, 65536, 65281, 65536],
  [1, 256, 65536, 256, 65281, 65536, 65281, 1],
  [1, 65536, 65536, 1, 65281, 256, 256, 65281],
  [1, 65536, 65536, 65536, 65281, 256, 256, 256],
  [1, 65536, 65536, 1, 65281, 65281, 256, 256],
  [1, 65536, 65536, 65536, 65281, 65281, 256, 65281],
  [1, 65536, 65536, 1, 65281, 256, 65281, 256],
  [1, 65536, 65536, 65536, 65281, 256, 65281, 65281],
  [1, 65536, 65536, 1, 65281, 65281, 65281, 65281],
  [1, 65536, 65536, 65536, 65281, 65281, 65281, 256],
  [1, 65281, 65536, 256, 65281, 65536, 256, 1],
  [1, 65281, 65536, 65281, 65281, 65536, 256, 65536],
  [1, 65281, 65536, 256, 65281, 1, 256, 65536],
  [1, 65281, 65536, 65281, 65281, 1, 256, 1],
  [1, 65281, 65536, 256, 65281, 65536, 65281, 65536],
  [1, 65281, 65536, 65281, 65281, 65536, 65281, 1],
  [1, 65281, 65536, 256, 65281, 1, 65281, 1],
  [1, 65281, 65536, 65281, 65281, 1, 65281, 65536],
  [1, 1, 65281, 65281, 65281, 65281, 65536, 65536],
  [1, 1, 65281, 256, 65281, 65281, 65536, 1],
  [1, 1, 65281, 65281, 65281, 256, 65536, 1],
  [1, 1, 65281, 256, 65281, 256, 65536, 65536],
  [1, 1, 65281, 65281, 65281, 65281, 1, 1],
  [1, 1, 65281, 256, 65281, 65281, 1, 65536],
  [1, 1, 65281, 65281, 65281, 256, 1, 65536],
  [1, 1, 65281, 256, 65281, 256, 1, 1],
  [1, 256, 65281, 1, 65281, 1, 65536, 65281],
  [1, 256, 65281, 65536, 65281, 1, 65536, 256],
  [1, 256, 65281, 1, 65281, 65536, 65536, 256],
  [1, 256, 65281, 65536, 65281, 65536, 65536, 65281],
  [1, 256, 65281, 1, 65281, 1, 1, 256],
  [1, 256, 65281, 65536, 65281, 1, 1, 65281],
  [1, 256, 65281, 1, 65281, 65536, 1, 65281],
  [1, 256, 65281, 65536, 65281, 65536, 1, 256],
  [1, 65536, 65281, 256, 65281, 256, 65536, 1],
  [1, 65536, 65281, 65281, 65281, 256, 65536, 65536],
  [1, 65536, 65281, 256, 65281, 65281, 65536, 65536],
  [1, 65536, 65281, 65281, 65281, 65281, 65536, 1],
  [1, 65536, 65281, 256, 65281, 256, 1, 65536],
  [1, 65536, 65281, 65281, 65281, 256, 1, 1],
  [1, 65536, 65281, 256, 65281, 65281, 1, 1],
  [1, 65536, 65281, 65281, 65281, 65281, 1, 65536],
  [1, 65281, 65281, 65536, 65281, 65536, 65536, 256],
  [1, 65281, 65281, 1, 65281, 65536, 65536, 65281],
  [1, 65281, 65281, 65536, 65281, 1, 65536, 65281],
  [1, 65281, 65281, 1, 65281, 1, 65536, 256],
  [1, 65281, 65281, 65536, 65281, 65536, 1, 65281],
  [1, 65281, 65281, 1, 65281, 65536, 1, 256],
  [1, 65281, 65281, 65536, 65281, 1, 1, 256],
  [1, 65281, 65281, 1, 65281, 1, 1, 65281],
]

set_option maxHeartbeats 0 in
private theorem raySamples3_eq : raySamples3 = rays3 := by decide +kernel

private def quotientKey (a b : List F) (i j : Fin 8) (s : List F) : ℕ :=
  sampleKey (normalize (quotientSamples a b i j s))

private def entriesFor (a b : List F) (i j : Fin 8) : List Entry :=
  raySamples3.map fun s => (quotientKey a b i j s, normalize s)

private def validCut (m : Measurement_B3) (a b : List F) : Bool :=
  let entries := sortEntries 12 (entriesFor a b m.row₀ m.row₁)
  (detRows a b m.row₀ m.row₁ != 0) &&
    (orderedEntries entries && (groupEntries entries).all runCheck)

private theorem no_secondary_cover (m : Measurement_B3) (a b : List F)
    (ha : a = sample (secondary m 0)) (hb : b = sample (secondary m 1))
    (hpass : validCut m a b = true) : ¬ Covered (quadraticRays 3) (secondary m) 3 := by
  classical
  let Q := quotientPair (secondary m) (rows m)
  let entries := sortEntries 12 (entriesFor a b m.row₀ m.row₁)
  let key (u : Ket F 3) := sampleKey (normalize (sample (Q u)))
  let row (u : Ket F 3) : Entry := (key u, normalize (sample u))
  have hm (u : Ket F 3) (hu : u ∈ quadraticRays 3) : row u ∈ entries := by
    apply (sortEntries_perm 12 _).mem_iff.2
    apply List.mem_map.mpr
    exact ⟨sample u, raySamples3_eq.symm ▸ sample_mem_rays3 u hu, by simp [row, key, Q, quotientKey, ha, hb, quotientSamples_eq]⟩
  change ((detRows a b m.row₀ m.row₁ != 0) &&
    (orderedEntries entries && (groupEntries entries).all runCheck)) = true at hpass
  obtain ⟨hdet, horder, checks⟩ := by simpa only [Bool.and_eq_true] using hpass
  have hsorted := orderedEntries_sorted entries horder
  have qnz (u : Ket F 3) (hu : u ∈ quadraticRays 3) : Q u ≠ 0 := by
    obtain ⟨g, hg, hrow⟩ := group_mem entries (hm u hu)
    have hn : (row u).1 ≠ 0 := runCheck_nonzero hg (List.all_eq_true.mp checks g hg) hrow
    apply normalized_key_nonzero (Q u)
    exact hn
  have hd : secondary m 0 (rows m 0) * secondary m 1 (rows m 1) ≠
      secondary m 0 (rows m 1) * secondary m 1 (rows m 0) := by
    have h : detRows a b m.row₀ m.row₁ ≠ 0 := bne_iff_ne.mp hdet
    apply sub_ne_zero.mp
    rw [ha, hb, detRows] at h
    simp only [read_sample] at h
    unfold rows
    exact h
  intro ⟨atoms, hcard, hpool, hspan⟩
  let vec (i : Fin atoms.card) : Ket F 3 := (atoms.equivFin.symm i : atoms).val
  have vm (i : Fin atoms.card) : vec i ∈ atoms := (atoms.equivFin.symm i).property
  have vrange : Set.range vec = (↑atoms : Set (Ket F 3)) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact vm i
    · intro hv
      exact ⟨atoms.equivFin ⟨v, hv⟩, by simp [vec]⟩
  have hspan' (i) : secondary m i ∈ Submodule.span F (Set.range vec) := by
    rw [vrange]
    exact hspan i
  obtain ⟨atLeast, _, minors⟩ :=
    O2M2.two_column_cover_quotient_rank_bound (secondary m) (rows m) hd vec hspan'
  let ref : Fin atoms.card := ⟨0, by omega⟩
  have hkey (i : Fin atoms.card) : key (vec i) = key (vec ref) := by
    have vnz := qnz (vec i) (hpool (vm i))
    have rnz := qnz (vec ref) (hpool (vm ref))
    obtain ⟨c, hc⟩ := (O2.zero_minors_iff_scalar_multiple _ _ rnz).mp (minors hcard i ref)
    have hcnz : c ≠ 0 := by
      rintro rfl
      exact vnz (by simpa using hc)
    exact congrArg sampleKey ((congrArg (normalize ∘ sample) hc).trans
      (normalize_sample_smul c hcnz _))
  obtain ⟨g, hg, href⟩ := group_mem entries (hm (vec ref) (hpool (vm ref)))
  obtain ⟨u, v, hmem⟩ := runCheck_span g (List.all_eq_true.mp checks g hg)
  let space := Submodule.span F ({u, v} : Set (Ket F 3))
  have hvspace (i) : vec i ∈ space := by
    obtain ⟨g', hg', hi⟩ := group_mem entries (hm (vec i) (hpool (vm i)))
    have he : g' = g := group_unique hsorted hg' hg hi href (hkey i)
    have hs := hmem (row (vec i)) (he ▸ hi)
    have hn : vec i ≠ 0 := by
      intro e
      apply qnz (vec i) (hpool (vm i))
      rw [e, Q.map_zero]
    have hlead := nonzero_lead hn
    change restore (normalize (sample (vec i))) ∈ space at hs
    rw [normalize, ← sample_smul, restore_sample] at hs
    simpa only [smul_inv_smul₀ hlead] using Submodule.smul_mem space (lead (sample (vec i))) hs
  let two : Fin 2 → Ket F 3 := ![u, v]
  have htwo : Set.range two = ({u, v} : Set (Ket F 3)) := by
    ext x
    simp [two, or_comm]
  have hspace : ∀ i, secondary m i ∈ Submodule.span F (Set.range two) := by
    rw [htwo]
    exact fun i => (Submodule.span_le.mpr (Set.range_subset_iff.mpr hvspace)) (hspan' i)
  obtain ⟨_, killed, _⟩ :=
    O2M2.two_column_cover_quotient_rank_bound (secondary m) (rows m) hd two hspace
  have spaceKer : space ≤ LinearMap.ker Q := by
    change Submodule.span F ({u, v} : Set (Ket F 3)) ≤ LinearMap.ker Q
    rw [← htwo]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i =>
      LinearMap.mem_ker.mpr (killed (by decide) i))
  exact qnz (vec ref) (hpool (vm ref)) (LinearMap.mem_ker.mp (spaceKer (hvspace ref)))

private def shiftSource (m : Measurement_B3) (x : Fin 16) : Fin 16 :=
  ⟨(x.val ^^^ m.shift) % 16, Nat.mod_lt _ (by decide)⟩

private def phaseAt (m : Measurement_B3) (x : Fin 16) : ℕ :=
  (m.phase + if (27030 : ℕ).testBit (m.mask &&& x.val) then 2 else 0) % 4

private def moveDigit (phase a : ℕ) : ℕ :=
  if a = 0 then 0 else (phase + (a - 1)) % 4 + 1

private theorem moveDigit_semantics (p a : ℕ) (hp : p < 4) (ha : a < 5) :
    decode (moveDigit p a) = phaseValue p * decode a := by
  interval_cases p <;> interval_cases a <;> decide +kernel

private theorem source_point (a b : Fin 16) :
    point (n := 4) ((a.val ^^^ b.val) % 16) = point a.val + point b.val := by
  revert a b
  decide +kernel

private theorem phaseAt_semantics (p : Fin 4) (mask x : Fin 16) :
    phaseValue ((p.val + if (27030 : ℕ).testBit (mask.val &&& x.val) then 2 else 0) % 4) =
      (256 : F) ^ (p.val : ℕ) * (-1 : F) ^ (dotProduct (point mask.val : Bits 4) (point x.val)).val := by
  revert p mask x
  decide +kernel

private def fixedCheck (m : Measurement_B3) (digits : List ℕ) : Bool :=
  (List.finRange 16).all fun x =>
    let y := shiftSource m x
    if x ≤ y then digits[x.val]! == moveDigit (phaseAt m x) digits[y.val]!
    else true

private theorem moveDigit_cancel (p q a : ℕ) (hp : p < 4) (hq : q < 4)
    (ha : a < 5) (sum : (p + q) % 4 = 0) :
    moveDigit p (moveDigit q a) = a := by
  interval_cases p <;> interval_cases q <;> interval_cases a <;>
    first | contradiction | decide +kernel

private theorem fixedCheck_point (m : Measurement_B3) (digits : List ℕ)
    (hd : ∀ i : Fin 16, digits[i.val]! < 5) (hcheck : fixedCheck m digits = true)
    (hinv : ∀ x, shiftSource m (shiftSource m x) = x ∧
      (phaseAt m x + phaseAt m (shiftSource m x)) % 4 = 0) (x : Fin 16) :
    digits[x.val]! = moveDigit (phaseAt m x) digits[(shiftSource m x).val]! := by
  let y := shiftSource m x
  obtain ⟨hshift, hphase⟩ := hinv x
  have tested (i : Fin 16) (hi : i ≤ shiftSource m i) :
      digits[i.val]! = moveDigit (phaseAt m i) digits[(shiftSource m i).val]! := by
    have step := List.all_eq_true.mp hcheck i (List.mem_finRange _)
    simpa only [ite_eq_left hi, beq_iff_eq] using step
  by_cases hxy : x ≤ y
  · exact tested x hxy
  · have hyx : y ≤ x := (lt_of_not_ge hxy).le
    have hy : y ≤ shiftSource m y := by rw [show shiftSource m y = x from hshift]; exact hyx
    have step := tested y hy
    rw [show shiftSource m y = x from hshift] at step
    change digits[x.val]! = moveDigit (phaseAt m x) digits[y.val]!
    rw [step]
    exact (moveDigit_cancel (phaseAt m x) (phaseAt m y) digits[x.val]!
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (hd x) hphase).symm

private theorem fixedCheck_eq (m : Measurement_B3) (hs : m.shift < 16) (hm : m.mask < 16)
    (hp : m.phase < 4) (u : Ket F 4) (digits : List ℕ)
    (hu : sample u = digits.map decode) (hd : ∀ i : Fin 16, digits[i.val]! < 5)
    (hcheck : fixedCheck m digits = true)
    (hinv : ∀ x, shiftSource m (shiftSource m x) = x ∧
      (phaseAt m x + phaseAt m (shiftSource m x)) % 4 = 0) :
    O2M2.pauliLinear 256 m.cut.label.1 m.cut.label.2 u = u := by
  funext x
  obtain ⟨i, rfl⟩ := points4 x
  have read (i : Fin 16) : u (point i.val) = decode digits[i.val]! := by
    rw [← read_sample u i, hu]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases digits[i.val]? <;> rfl
  have source : point (n := 4) (shiftSource m i).val = point i.val + point m.shift :=
    source_point i ⟨m.shift, hs⟩
  have phase := phaseAt_semantics ⟨m.phase, hp⟩ ⟨m.mask, hm⟩ i
  have step := fixedCheck_point m digits hd hcheck hinv i
  have eq := (congrArg decode step).trans
    (moveDigit_semantics _ _ (Nat.mod_lt _ (by decide)) (hd (shiftSource m i)))
  change (256 : F) ^ (m.phase : ZMod 4).val *
    (-1 : F) ^ (dotProduct (point m.mask : Bits 4) (point i.val)).val *
    u (point i.val + point m.shift) = u (point i.val)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp, ← source, read i, read (shiftSource m i)]
  change decode digits[i.val]! = phaseValue (phaseAt m i) * _ at eq
  have phase' : phaseValue (phaseAt m i) = _ := phase
  rw [← phase']
  exact eq.symm

private theorem digits_bounded {dim l c : ℕ} (s : List ℕ) (i : Fin 16) :
    (s.map (amplitude dim l c))[i.val]! < 5 := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases hi : s[i.val]? with
  | none => change 0 < 5; decide
  | some a =>
    change amplitude dim l c a < 5
    unfold amplitude
    split
    · have := fastPhase_bound dim l c a
      omega
    · decide
private def measurements : Array Measurement_B3 := #[
  ⟨0, 7, 2, 0, 3, 0, 0, 4⟩,
  ⟨0, 11, 2, 0, 5, 0, 0, 2⟩,
  ⟨0, 5, 2, 0, 2, 0, 0, 1⟩,
  ⟨0, 9, 2, 0, 4, 0, 0, 1⟩,
  ⟨1, 4, 0, 0, 0, 0, 0, 1⟩,
  ⟨1, 4, 2, 0, 0, 0, 0, 1⟩,
  ⟨1, 5, 1, 0, 0, 0, 0, 1⟩,
  ⟨1, 5, 3, 0, 0, 0, 0, 1⟩,
  ⟨12, 2, 2, 2, 0, 0, 0, 2⟩,
  ⟨12, 6, 1, 2, 0, 0, 0, 4⟩,
  ⟨1, 6, 0, 0, 0, 0, 0, 1⟩,
  ⟨1, 6, 2, 0, 0, 0, 0, 1⟩,
  ⟨1, 7, 1, 0, 0, 0, 0, 1⟩,
  ⟨1, 7, 3, 0, 0, 0, 0, 1⟩,
  ⟨12, 10, 1, 2, 0, 0, 0, 4⟩,
  ⟨12, 2, 0, 2, 0, 0, 0, 2⟩,
  ⟨12, 6, 3, 2, 0, 0, 2, 3⟩,
  ⟨0, 7, 0, 0, 3, 1, 1, 5⟩,
  ⟨12, 10, 3, 2, 0, 0, 2, 3⟩,
  ⟨12, 14, 0, 2, 0, 0, 0, 2⟩,
  ⟨12, 14, 2, 2, 0, 0, 0, 2⟩,
  ⟨0, 11, 0, 0, 5, 1, 1, 3⟩,
  ⟨1, 10, 0, 0, 0, 0, 0, 1⟩,
  ⟨1, 10, 2, 0, 0, 0, 0, 1⟩,
  ⟨1, 11, 1, 0, 0, 0, 0, 1⟩,
  ⟨1, 11, 3, 0, 0, 0, 0, 1⟩,
  ⟨0, 5, 0, 0, 2, 1, 1, 2⟩,
  ⟨0, 9, 0, 0, 4, 1, 1, 3⟩,
  ⟨2, 0, 0, 1, 0, 0, 0, 1⟩,
  ⟨2, 0, 2, 1, 0, 0, 0, 1⟩,
  ⟨2, 2, 1, 1, 0, 0, 0, 1⟩,
  ⟨2, 2, 3, 1, 0, 0, 0, 1⟩,
  ⟨2, 12, 0, 1, 0, 0, 0, 1⟩,
  ⟨2, 12, 2, 1, 0, 0, 0, 1⟩,
  ⟨2, 14, 1, 1, 0, 0, 0, 1⟩,
  ⟨2, 14, 3, 1, 0, 0, 0, 1⟩,
  ⟨3, 13, 1, 0, 0, 0, 0, 1⟩,
  ⟨3, 13, 3, 0, 0, 0, 0, 1⟩,
  ⟨3, 15, 0, 0, 0, 0, 0, 1⟩,
  ⟨3, 15, 2, 0, 0, 0, 0, 1⟩,
  ⟨1, 15, 1, 0, 0, 0, 0, 1⟩,
  ⟨1, 15, 3, 0, 0, 0, 0, 1⟩,
  ⟨3, 14, 1, 0, 0, 0, 0, 1⟩,
  ⟨3, 12, 0, 0, 0, 0, 0, 1⟩,
  ⟨1, 14, 0, 0, 0, 0, 0, 1⟩,
  ⟨1, 14, 2, 0, 0, 0, 0, 1⟩,
  ⟨3, 12, 2, 0, 0, 0, 0, 1⟩,
  ⟨3, 14, 3, 0, 0, 0, 0, 1⟩,
  ⟨4, 0, 0, 2, 0, 0, 0, 2⟩,
  ⟨4, 0, 2, 2, 0, 0, 0, 2⟩,
  ⟨4, 4, 1, 2, 0, 0, 0, 2⟩,
  ⟨4, 4, 3, 2, 0, 0, 0, 2⟩,
  ⟨4, 8, 0, 2, 0, 0, 0, 2⟩,
  ⟨4, 8, 2, 2, 0, 0, 0, 2⟩,
  ⟨4, 12, 1, 2, 0, 0, 0, 2⟩,
  ⟨4, 12, 3, 2, 0, 0, 0, 2⟩,
]

private abbrev MIndex := Fin 56

private def measurement (i : MIndex) : Measurement_B3 := measurements[i.val]!

private theorem measurement_involution (j : MIndex) (x : Fin 16) :
    let m := measurement j
    shiftSource m (shiftSource m x) = x ∧
      (phaseAt m x + phaseAt m (shiftSource m x)) % 4 = 0 := by
  revert j x
  decide +kernel

private def col0 : List F := [65282, 0, 0, 512, 0, 0, 255, 0, 0, 0, 255, 0, 257, 0, 0, 65535]
private def col1 : List F := [0, 0, 257, 0, 65282, 0, 0, 512, 65282, 0, 0, 512, 0, 0, 255, 0]

private theorem cols4_eval (b : Fin 2) (i : Fin 16) :
    cols4 b (point i.val) = (if b = 0 then col0 else col1)[i.val]! := by
  revert b i
  decide +kernel

private def sectionIndex (m : Measurement_B3) (i : Fin 8) : Fin 16 :=
  let block := 2 ^ m.pivot.val
  let offset := (m.offset + dotProduct (point m.tail : Bits 3) (point i.val)).val
  ⟨((i.val % block) + block * (offset + 2 * (i.val / block))) % 16,
    Nat.mod_lt _ (by decide)⟩

private theorem section_ok (j : MIndex) (i : Fin 8) :
    let m := measurement j
    point (n := 4) (sectionIndex m i).val =
      m.pivot.insertNth (m.offset + dotProduct (point m.tail : Bits 3) (point i.val)) (point i.val) := by
  revert j i
  decide +kernel

private theorem measurement_bounds (j : MIndex) :
    let m := measurement j
    m.shift < 16 ∧ m.mask < 16 ∧ m.phase < 4 ∧ HermitianPauli m.cut.label := by
  revert j
  unfold HermitianPauli
  decide +kernel

private def secondaryValues (m : Measurement_B3) (b : Fin 2) : List F :=
  let col := if b = 0 then col0 else col1
  (List.finRange 8).map fun i =>
    let x := sectionIndex m i
    col[x.val]! - phaseValue (phaseAt m x) * col[(shiftSource m x).val]!

private theorem secondaryValues_eq (j : MIndex) (b : Fin 2) :
    secondaryValues (measurement j) b = sample (secondary (measurement j) b) := by
  let m := measurement j
  obtain ⟨hs, hm, hp, _⟩ := measurement_bounds j
  unfold secondaryValues sample
  simp only [List.finRange, List.map_ofFn]
  congr 1
  funext i
  change _ = secondary m b (point i.val)
  simp only [secondary, Function.comp_apply, negativeBranch, LinearMap.comp_apply,
    LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Pi.sub_apply, O2M2.pauliLinear, LinearMap.smul_apply, smul_eq_mul, Measurement_B3.cut]
  rw [← section_ok j i]
  have hx : point (n := 4) (shiftSource m (sectionIndex m i)).val =
      point (sectionIndex m i).val + point m.shift := source_point _ ⟨m.shift, hs⟩
  rw [← hx, cols4_eval b, cols4_eval b]
  have hphase := phaseAt_semantics ⟨m.phase, hp⟩ ⟨m.mask, hm⟩ (sectionIndex m i)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp]
  rw [← hphase]
  rfl

private def checkMeasurement (i : MIndex) : Bool :=
  let m := measurement i
  validCut m (secondaryValues m 0) (secondaryValues m 1)


/-- Each row packs one measurement index per cross-term code, using seven bits per index. -/
private def checkChart (dim : ℕ) (coords : List ℕ) (witnesses : Array ℕ)
    (linear : ℕ) : Bool :=
  let row := witnesses[linear]!
  (List.range (2 ^ (dim * (dim - 1) / 2))).all fun cross =>
    let j := (row >>> (7 * cross)) % 128
    if hj : j < 56 then
      fixedCheck (measurement ⟨j, hj⟩) (coords.map (amplitude dim linear cross))
    else false

private theorem checkChart_sound {dim : ℕ} {coords : List ℕ} {witnesses : Array ℕ}
    {l c : ℕ} {u : Ket F 4} (hl : checkChart dim coords witnesses l = true)
    (hc : c ∈ List.range (2 ^ (dim * (dim - 1) / 2)))
    (hu : sample u = (coords.map (amplitude dim l c)).map decode) :
    ∃ i : MIndex, O2M2.pauliLinear 256 (measurement i).cut.label.1
      (measurement i).cut.label.2 u = u := by
  unfold checkChart at hl
  have h := List.all_eq_true.mp hl c hc
  dsimp only at h
  split at h
  next hi =>
    let i : MIndex := ⟨_, hi⟩
    obtain ⟨hs, hm, hp, _⟩ := measurement_bounds i
    exact ⟨i, fixedCheck_eq _ hs hm hp u _ hu (digits_bounded coords) h (measurement_involution i)⟩
  next => simp at h

private theorem all_range_append (f : ℕ → Bool) (i j : ℕ)
    (h₀ : (List.range i).all f = true) (h₁ : (List.range' i j).all f = true) :
    (List.range (i + j)).all f = true := by
  rw [List.range_eq_range', ← List.range'_append_1, ← List.range_eq_range', Nat.zero_add,
    List.all_append, Bool.and_eq_true_iff]
  exact ⟨h₀, h₁⟩

set_option maxHeartbeats 0

private def charts0 : List (List ℕ × Array ℕ) := [
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[17]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[0]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[0]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[0]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1]),
  ([16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16], #[0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[1]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16], #[0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16], #[0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16], #[1]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16], #[0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16], #[17]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16], #[2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0], #[0]),
]

private theorem charts0_eq : charts0.map Prod.fst = shapes ([] : List (Fin 4)) := by
  decide +kernel

private theorem charts0_valid : charts0.all (fun (s, w) =>
    (List.range 1).all (checkChart 0 s w)) = true := by
  decide +kernel

private def charts1 : List (List ℕ × Array ℕ) := [
  ([0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[4, 7, 5, 6]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[21, 21, 21, 21]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[21, 21, 21, 21]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[26, 26, 26, 26]),
  ([16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[4, 7, 5, 6]),
  ([16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[26, 26, 26, 26]),
  ([16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[5, 6, 4, 7]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[21, 21, 21, 21]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[5, 6, 4, 7]),
  ([16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16], #[4, 7, 5, 6]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1], #[1, 1, 1, 1]),
  ([16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16], #[4, 7, 5, 6]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16], #[21, 21, 21, 21]),
  ([16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16], #[5, 6, 4, 7]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1], #[5, 6, 4, 7]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16], #[2, 2, 2, 2]),
  ([16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16], #[2, 2, 2, 2]),
]

private theorem charts1_eq : charts1.map Prod.fst = shapes ([0] : List (Fin 4)) := by
  decide +kernel

private theorem charts1_valid : charts1.all (fun (s, w) =>
    (List.range 4).all (checkChart 1 s w)) = true := by
  decide +kernel

private def charts2 : List (List ℕ × Array ℕ) := [
  ([0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[26, 26, 26, 26]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[21, 21, 21, 21]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[21, 21, 21, 21]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[26, 26, 26, 26]),
  ([16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1], #[1, 1, 1, 1]),
  ([16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1], #[26, 26, 26, 26]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16], #[21, 21, 21, 21]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16], #[21, 21, 21, 21]),
  ([16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16], #[26, 26, 26, 26]),
]

private theorem charts2_eq : charts2.map Prod.fst = shapes ([1] : List (Fin 4)) := by
  decide +kernel

private theorem charts2_valid : charts2.all (fun (s, w) =>
    (List.range 4).all (checkChart 1 s w)) = true := by
  decide +kernel

private def charts3 : List (List ℕ × Array ℕ) := [
  ([0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542]),
  ([0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780]),
  ([0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542]),
  ([0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780]),
  ([0, 16, 2, 16, 16, 1, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 3, 16, 1, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 1, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16, 1, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 2, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671]),
  ([16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909]),
  ([16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671]),
  ([16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909]),
  ([16, 1, 16, 3, 0, 16, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 1, 2, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 16, 0, 16, 2, 16, 16, 1, 16, 3, 16, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 2, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 3, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 16, 0, 16, 16, 3, 16, 1, 2, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16], #[1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3], #[522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780]),
  ([16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16], #[1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542]),
  ([16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16], #[522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 2, 16, 16, 1, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 1, 2, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 2, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 1, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 16, 3, 16, 16, 2, 16, 0, 16, 16, 16, 16, 1, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 16, 16, 1, 16, 3, 0, 16, 2, 16, 16, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 3, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 2, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 16, 16, 1, 2, 16, 0, 16, 16, 3, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3], #[1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16], #[651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909]),
  ([16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16], #[1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671]),
  ([16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16], #[651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 3, 0, 16, 2, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 2, 16, 0, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 3, 16, 16, 2, 16, 16, 1, 16, 16, 0, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 2, 16, 16, 16, 16, 3, 16, 1, 16, 16, 0, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 1, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 2, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 0, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 0, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 1, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
]

private theorem charts3_eq : charts3.map Prod.fst = shapes ([0, 1] : List (Fin 4)) := by
  decide +kernel

private theorem charts3_valid : charts3.all (fun (s, w) =>
    (List.range 16).all (checkChart 2 s w)) = true := by
  decide +kernel

private def charts4 : List (List ℕ × Array ℕ) := [
  ([0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[21, 21, 21, 21]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[21, 21, 21, 21]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[15, 16, 8, 9]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[26, 26, 26, 26]),
  ([16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[15, 16, 8, 9]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[8, 9, 15, 16]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[26, 26, 26, 26]),
  ([16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[8, 9, 15, 16]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 1, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[15, 14, 8, 9]),
  ([16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16], #[21, 21, 21, 21]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 1, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16], #[15, 14, 8, 9]),
  ([16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16], #[21, 21, 21, 21]),
  ([16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 0, 16, 16, 16, 16, 16], #[8, 9, 15, 14]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 0, 16, 16, 16, 16], #[8, 9, 15, 14]),
  ([16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16], #[2, 2, 2, 2]),
]

private theorem charts4_eq : charts4.map Prod.fst = shapes ([2] : List (Fin 4)) := by
  decide +kernel

private theorem charts4_valid : charts4.all (fun (s, w) =>
    (List.range 4).all (checkChart 1 s w)) = true := by
  decide +kernel

private def charts5 : List (List ℕ × Array ℕ) := [
  ([0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[534, 921, 663, 792, 534, 921, 663, 792, 534, 921, 663, 792, 534, 921, 663, 792]),
  ([0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780]),
  ([0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[527, 911, 655, 783, 528, 912, 656, 784, 520, 904, 648, 776, 521, 905, 649, 777]),
  ([0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780]),
  ([0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 1, 16, 3, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[1958, 1957, 1959, 1956, 2086, 2085, 2087, 2084, 1062, 1061, 1063, 1060, 1190, 1189, 1191, 1188]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16], #[2447, 2447, 2447, 2447, 2320, 2320, 2320, 2320, 2568, 2568, 2568, 2568, 1801, 1801, 1801, 1801]),
  ([0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 3, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 2, 16, 16, 16], #[1939, 1939, 1939, 1939, 2066, 2066, 2066, 2066, 1044, 1044, 1044, 1044, 1166, 1166, 1166, 1166]),
  ([0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[535, 920, 662, 793, 535, 920, 662, 793, 535, 920, 662, 793, 535, 920, 662, 793]),
  ([16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781]),
  ([16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[520, 904, 648, 776, 521, 905, 649, 777, 527, 911, 655, 783, 528, 912, 656, 784]),
  ([16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781]),
  ([16, 1, 0, 16, 16, 3, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 1, 0, 16, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[1063, 1061, 1062, 1060, 1191, 1189, 1190, 1188, 1959, 1957, 1958, 1956, 2087, 2085, 2086, 2084]),
  ([16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16], #[2568, 2568, 2568, 2568, 1801, 1801, 1801, 1801, 2447, 2447, 2447, 2447, 2320, 2320, 2320, 2320]),
  ([16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 0, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 3, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 0, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 3, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16], #[1044, 1044, 1044, 1044, 1166, 1166, 1166, 1166, 1939, 1939, 1939, 1939, 2066, 2066, 2066, 2066]),
  ([16, 16, 0, 16, 16, 16, 16, 3, 16, 1, 16, 16, 2, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16], #[535, 920, 662, 793, 535, 920, 662, 793, 535, 920, 662, 793, 535, 920, 662, 793]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3], #[522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780]),
  ([16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16], #[527, 911, 655, 783, 526, 910, 654, 782, 520, 904, 648, 776, 521, 905, 649, 777]),
  ([16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16], #[522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 3, 2, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 16, 2, 16, 16, 3, 0, 16, 16, 1, 16, 16, 16, 16], #[1959, 1956, 1958, 1957, 1831, 1828, 1830, 1829, 1063, 1060, 1062, 1061, 1191, 1188, 1190, 1189]),
  ([16, 16, 16, 16, 16, 3, 2, 16, 0, 16, 16, 1, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16], #[2575, 2575, 2575, 2575, 1808, 1808, 1808, 1808, 2440, 2440, 2440, 2440, 2313, 2313, 2313, 2313]),
  ([16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 1, 16, 16, 16, 3, 0, 16, 16, 16, 2, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 1, 16, 3, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 1, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[1940, 1940, 1940, 1940, 2062, 2062, 2062, 2062, 1043, 1043, 1043, 1043, 1170, 1170, 1170, 1170]),
  ([16, 16, 16, 1, 16, 16, 2, 16, 0, 16, 16, 16, 16, 3, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3], #[534, 921, 663, 792, 534, 921, 663, 792, 534, 921, 663, 792, 534, 921, 663, 792]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16], #[523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781]),
  ([16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16], #[520, 904, 648, 776, 521, 905, 649, 777, 527, 911, 655, 783, 526, 910, 654, 782]),
  ([16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16], #[523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 3, 2, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 2, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 3, 2, 16, 16, 1, 0, 16, 16, 16, 16, 16], #[1062, 1060, 1063, 1061, 1190, 1188, 1191, 1189, 1958, 1956, 1959, 1957, 1830, 1828, 1831, 1829]),
  ([16, 16, 16, 16, 2, 16, 16, 3, 16, 1, 0, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3], #[2440, 2440, 2440, 2440, 2313, 2313, 2313, 2313, 2575, 2575, 2575, 2575, 1808, 1808, 1808, 1808]),
  ([16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 1, 16, 16, 16, 3, 16, 16, 16, 16, 0, 16, 16, 16, 2, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 0, 16, 2, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 0, 16, 16, 3, 16, 16], #[1043, 1043, 1043, 1043, 1170, 1170, 1170, 1170, 1940, 1940, 1940, 1940, 2062, 2062, 2062, 2062]),
  ([16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
]

private theorem charts5_eq : charts5.map Prod.fst = shapes ([0, 2] : List (Fin 4)) := by
  decide +kernel

private theorem charts5_valid : charts5.all (fun (s, w) =>
    (List.range 16).all (checkChart 2 s w)) = true := by
  decide +kernel

private def charts6 : List (List ℕ × Array ℕ) := [
  ([0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[1948, 1951, 1949, 1950, 2076, 2079, 2077, 2078, 1052, 1055, 1053, 1054, 1180, 1183, 1181, 1182]),
  ([0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 1, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[1958, 1957, 1959, 1956, 2086, 2085, 2087, 2084, 1062, 1061, 1063, 1060, 1190, 1189, 1191, 1188]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 2, 16, 16, 16], #[1939, 1939, 1939, 1939, 2066, 2066, 2066, 2066, 1044, 1044, 1044, 1044, 1166, 1166, 1166, 1166]),
  ([0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 1, 16, 16, 2, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 2, 16, 16, 16], #[1939, 1939, 1939, 1939, 2066, 2066, 2066, 2066, 1044, 1044, 1044, 1044, 1166, 1166, 1166, 1166]),
  ([0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 16, 1, 16, 2, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 0, 16, 1, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[1948, 1951, 1949, 1950, 2076, 2079, 2077, 2078, 1052, 1055, 1053, 1054, 1180, 1183, 1181, 1182]),
  ([16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 0, 1, 16, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[1959, 1956, 1958, 1957, 2087, 2084, 2086, 2085, 1063, 1060, 1062, 1061, 1191, 1188, 1190, 1189]),
  ([16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 2, 16, 16], #[1939, 1939, 1939, 1939, 2066, 2066, 2066, 2066, 1044, 1044, 1044, 1044, 1166, 1166, 1166, 1166]),
  ([16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 1, 2, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16, 16], #[1939, 1939, 1939, 1939, 2066, 2066, 2066, 2066, 1044, 1044, 1044, 1044, 1166, 1166, 1166, 1166]),
  ([16, 0, 16, 16, 16, 16, 16, 3, 16, 16, 1, 16, 2, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 16, 16, 2, 16, 3, 16, 0, 16, 1, 16, 16, 16, 16, 16], #[1948, 1951, 1949, 1950, 1820, 1823, 1821, 1822, 1052, 1055, 1053, 1054, 1180, 1183, 1181, 1182]),
  ([16, 16, 16, 16, 16, 2, 16, 3, 0, 16, 1, 16, 16, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 2, 3, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 16, 2, 16, 16, 3, 0, 16, 16, 1, 16, 16, 16, 16], #[1959, 1956, 1958, 1957, 1831, 1828, 1830, 1829, 1063, 1060, 1062, 1061, 1191, 1188, 1190, 1189]),
  ([16, 16, 16, 16, 16, 2, 3, 16, 0, 16, 16, 1, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 1, 16, 16, 16, 3, 16, 0, 16, 16, 16, 2, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 1, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 2, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 1, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3, 16], #[1940, 1940, 1940, 1940, 2062, 2062, 2062, 2062, 1043, 1043, 1043, 1043, 1170, 1170, 1170, 1170]),
  ([16, 16, 1, 16, 16, 2, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 1, 16, 16, 16, 3, 0, 16, 16, 16, 2, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 1, 16, 16, 3, 16, 0, 16, 16, 16, 16, 2, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 1, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3], #[1940, 1940, 1940, 1940, 2062, 2062, 2062, 2062, 1043, 1043, 1043, 1043, 1170, 1170, 1170, 1170]),
  ([16, 16, 16, 1, 16, 2, 16, 16, 0, 16, 16, 16, 16, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 2, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 16, 16, 2, 16, 3, 16, 0, 16, 1, 16, 16, 16, 16], #[1948, 1951, 1949, 1950, 1820, 1823, 1821, 1822, 1052, 1055, 1053, 1054, 1180, 1183, 1181, 1182]),
  ([16, 16, 16, 16, 2, 16, 3, 16, 16, 0, 16, 1, 16, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 2, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16, 16], #[1958, 1957, 1959, 1956, 1830, 1829, 1831, 1828, 1062, 1061, 1063, 1060, 1190, 1189, 1191, 1188]),
  ([16, 16, 16, 16, 2, 16, 16, 3, 16, 0, 1, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 1, 16, 16, 16, 3, 16, 0, 16, 16, 16, 2, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 1, 16, 16, 3, 16, 16, 0, 16, 16, 2, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 1, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3], #[1940, 1940, 1940, 1940, 2062, 2062, 2062, 2062, 1043, 1043, 1043, 1043, 1170, 1170, 1170, 1170]),
  ([16, 16, 16, 1, 2, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 1, 16, 16, 16, 16, 3, 16, 0, 16, 16, 2, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16], #[1940, 1940, 1940, 1940, 2062, 2062, 2062, 2062, 1043, 1043, 1043, 1043, 1170, 1170, 1170, 1170]),
  ([16, 16, 1, 16, 2, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
]

private theorem charts6_eq : charts6.map Prod.fst = shapes ([1, 2] : List (Fin 4)) := by
  decide +kernel

private theorem charts6_valid : charts6.all (fun (s, w) =>
    (List.range 16).all (checkChart 2 s w)) = true := by
  decide +kernel

private def charts7 : List (List ℕ × Array ℕ) := [
  ([0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16, 16, 16, 16, 16], #[5647856245476124, 7350003330829468, 6215238607260572, 6782620969045020, 5647857050782495, 7350004136135839, 6215239412566943, 6782621774351391, 5647856513911581, 7350003599264925, 6215238875696029, 6782621237480477, 5647856782347038, 7350003867700382, 6215239144131486, 6782621505915934, 5647856245476124, 7350003330829468, 6215238607260572, 6782620969045020, 5647857050782495, 7350004136135839, 6215239412566943, 6782621774351391, 5647856513911581, 7350003599264925, 6215238875696029, 6782621237480477, 5647856782347038, 7350003867700382, 6215239144131486, 6782621505915934, 5647856245476124, 7350003330829468, 6215238607260572, 6782620969045020, 5647857050782495, 7350004136135839, 6215239412566943, 6782621774351391, 5647856513911581, 7350003599264925, 6215238875696029, 6782621237480477, 5647856782347038, 7350003867700382, 6215239144131486, 6782621505915934, 5647856245476124, 7350003330829468, 6215238607260572, 6782620969045020, 5647857050782495, 7350004136135839, 6215239412566943, 6782621774351391, 5647856513911581, 7350003599264925, 6215238875696029, 6782621237480477, 5647856782347038, 7350003867700382, 6215239144131486, 6782621505915934]),
  ([0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 4, 5, 6, 7], #[5647611163906972, 7349655170045084, 6214959165952796, 6782307167999004, 5647611163906591, 7349655170045087, 6214959165952671, 6782307167999007, 5647611163906845, 7349655170045085, 6214959165952925, 6782307167999005, 5647611163906718, 7349655170045086, 6214959165952542, 6782307167999006, 5647645792080796, 7349689798218908, 6214993794126620, 6782341796172828, 5647645792080415, 7349689798218911, 6214993794126495, 6782341796172831, 5647645792080669, 7349689798218909, 6214993794126749, 6782341796172829, 5647645792080542, 7349689798218910, 6214993794126366, 6782341796172830, 5647368766690204, 7349412772828316, 6214716768736028, 6782064770782236, 5647368766689823, 7349412772828319, 6214716768735903, 6782064770782239, 5647368766690077, 7349412772828317, 6214716768736157, 6782064770782237, 5647368766689950, 7349412772828318, 6214716768735774, 6782064770782238, 5647403394864028, 7349447401002140, 6214751396909852, 6782099398956060, 5647403394863647, 7349447401002143, 6214751396909727, 6782099398956063, 5647403394863901, 7349447401002141, 6214751396909981, 6782099398956061, 5647403394863774, 7349447401002142, 6214751396909598, 6782099398956062]),
  ([0, 1, 16, 16, 4, 5, 16, 16, 16, 16, 2, 3, 16, 16, 6, 7], #[5648884353275926, 7350929164720153, 6216232623757335, 6783580894238744, 5648884353275926, 7350929164720153, 6216232623757335, 6783580894238744, 5648884353275926, 7350929164720153, 6216232623757335, 6783580894238744, 5648884353275926, 7350929164720153, 6216232623757335, 6783580894238744, 5648987432491414, 7351032243935641, 6216335702972823, 6783683973454232, 5648987432491414, 7351032243935641, 6216335702972823, 6783683973454232, 5648987432491414, 7351032243935641, 6216335702972823, 6783683973454232, 5648987432491414, 7351032243935641, 6216335702972823, 6783683973454232, 5648918713014422, 7350963524458649, 6216266983495831, 6783615253977240, 5648918713014422, 7350963524458649, 6216266983495831, 6783615253977240, 5648918713014422, 7350963524458649, 6216266983495831, 6783615253977240, 5648918713014422, 7350963524458649, 6216266983495831, 6783615253977240, 5648953072752918, 7350997884197145, 6216301343234327, 6783649613715736, 5648953072752918, 7350997884197145, 6216301343234327, 6783649613715736, 5648953072752918, 7350997884197145, 6216301343234327, 6783649613715736, 5648953072752918, 7350997884197145, 6216301343234327, 6783649613715736]),
  ([0, 1, 16, 16, 16, 16, 6, 7, 16, 16, 2, 3, 4, 5, 16, 16], #[5647611163904403, 7349655170042259, 6214959165950355, 6782307167996307, 5647611163904403, 7349655170042259, 6214959165950355, 6782307167996307, 5647611163904403, 7349655170042259, 6214959165950355, 6782307167996307, 5647611163904403, 7349655170042259, 6214959165950355, 6782307167996307, 5647645792078098, 7349689798215954, 6214993794124050, 6782341796170002, 5647645792078098, 7349689798215954, 6214993794124050, 6782341796170002, 5647645792078098, 7349689798215954, 6214993794124050, 6782341796170002, 5647645792078098, 7349689798215954, 6214993794124050, 6782341796170002, 5647368766687764, 7349412772825620, 6214716768733716, 6782064770779668, 5647368766687764, 7349412772825620, 6214716768733716, 6782064770779668, 5647368766687764, 7349412772825620, 6214716768733716, 6782064770779668, 5647368766687764, 7349412772825620, 6214716768733716, 6782064770779668, 5647403394860814, 7349447400998670, 6214751396906766, 6782099398952718, 5647403394860814, 7349447400998670, 6214751396906766, 6782099398952718, 5647403394860814, 7349447400998670, 6214751396906766, 6782099398952718, 5647403394860814, 7349447400998670, 6214751396906766, 6782099398952718]),
  ([0, 16, 2, 16, 4, 16, 6, 16, 16, 1, 16, 3, 16, 5, 16, 7], #[15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435]),
  ([0, 16, 2, 16, 16, 5, 16, 7, 16, 1, 16, 3, 4, 16, 6, 16], #[10780131488895004, 10780131488895004, 10780131488895004, 10780131488895004, 10780131495235999, 10780131495235999, 10780131495235999, 10780131495235999, 10780131491008669, 10780131491008669, 10780131491008669, 10780131491008669, 10780131493122334, 10780131493122334, 10780131493122334, 10780131493122334, 10212818117136412, 10212818117136412, 10212818117136412, 10212818117136412, 10212818123477407, 10212818123477407, 10212818123477407, 10212818123477407, 10212818119250077, 10212818119250077, 10212818119250077, 10212818119250077, 10212818121363742, 10212818121363742, 10212818121363742, 10212818121363742, 11347237091610652, 11347237091610652, 11347237091610652, 11347237091610652, 11347237097951647, 11347237097951647, 11347237097951647, 11347237097951647, 11347237093724317, 11347237093724317, 11347237093724317, 11347237093724317, 11347237095837982, 11347237095837982, 11347237095837982, 11347237095837982, 7943183720189980, 7943183720189980, 7943183720189980, 7943183720189980, 7943183726530975, 7943183726530975, 7943183726530975, 7943183726530975, 7943183722303645, 7943183722303645, 7943183722303645, 7943183722303645, 7943183724417310, 7943183724417310, 7943183724417310, 7943183724417310]),
  ([0, 16, 16, 3, 4, 16, 16, 7, 16, 1, 2, 16, 16, 5, 6, 16], #[11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005]),
  ([0, 16, 16, 3, 16, 5, 6, 16, 16, 1, 2, 16, 4, 16, 16, 7], #[26063343087572774, 20473425971958319, 24378891273819559, 21014385692824234, 23807145227375909, 21594927832290094, 26617496947972004, 22144683646178219, 24378891273819559, 21014385692824234, 26063343087572774, 20473425971958319, 26617496947972004, 22144683646178219, 23807145227375909, 21594927832290094, 26063377713633062, 20473460598018607, 24378925899879847, 21014420318884522, 23807179853436197, 21594962458350382, 26617531574032292, 22144718272238507, 24378925899879847, 21014420318884522, 26063377713633062, 20473460598018607, 26617531574032292, 22144718272238507, 23807179853436197, 21594962458350382, 26063100692469542, 20473183576855087, 24378648878716327, 21014143297721002, 23806902832272677, 21594685437186862, 26617254552868772, 22144441251074987, 24378648878716327, 21014143297721002, 26063100692469542, 20473183576855087, 26617254552868772, 22144441251074987, 23806902832272677, 21594685437186862, 26063135307962150, 20473218192347695, 24378683494208935, 21014177913213610, 23806937447765285, 21594720052679470, 26617289168361380, 22144475866567595, 24378683494208935, 21014177913213610, 26063135307962150, 20473218192347695, 26617289168361380, 22144475866567595, 23806937447765285, 21594720052679470]),
  ([16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 4, 5, 6, 7], #[5647890873650076, 7349969239526428, 6215204515957532, 6782655597218972, 5647891142085535, 7349969507961887, 6215204784392991, 6782655865654431, 5647890605214621, 7349968971090973, 6215204247522077, 6782655328783517, 5647891410520990, 7349969776397342, 6215205052828446, 6782656134089886, 5647890873650076, 7349969239526428, 6215204515957532, 6782655597218972, 5647891142085535, 7349969507961887, 6215204784392991, 6782655865654431, 5647890605214621, 7349968971090973, 6215204247522077, 6782655328783517, 5647891410520990, 7349969776397342, 6215205052828446, 6782656134089886, 5647890873650076, 7349969239526428, 6215204515957532, 6782655597218972, 5647891142085535, 7349969507961887, 6215204784392991, 6782655865654431, 5647890605214621, 7349968971090973, 6215204247522077, 6782655328783517, 5647891410520990, 7349969776397342, 6215205052828446, 6782656134089886, 5647890873650076, 7349969239526428, 6215204515957532, 6782655597218972, 5647891142085535, 7349969507961887, 6215204784392991, 6782655865654431, 5647890605214621, 7349968971090973, 6215204247522077, 6782655328783517, 5647891410520990, 7349969776397342, 6215205052828446, 6782656134089886]),
  ([16, 16, 16, 16, 4, 5, 6, 7, 0, 1, 2, 3, 16, 16, 16, 16], #[5647611163906844, 7349655170044956, 6214959165952924, 6782307167999132, 5647611163906719, 7349655170044959, 6214959165952543, 6782307167999135, 5647611163906973, 7349655170044957, 6214959165952797, 6782307167999133, 5647611163906590, 7349655170044958, 6214959165952670, 6782307167999134, 5647576535733020, 7349620541871132, 6214924537779100, 6782272539825308, 5647576535732895, 7349620541871135, 6214924537778719, 6782272539825311, 5647576535733149, 7349620541871133, 6214924537778973, 6782272539825309, 5647576535732766, 7349620541871134, 6214924537778846, 6782272539825310, 5647368766690076, 7349412772828188, 6214716768736156, 6782064770782364, 5647368766689951, 7349412772828191, 6214716768735775, 6782064770782367, 5647368766690205, 7349412772828189, 6214716768736029, 6782064770782365, 5647368766689822, 7349412772828190, 6214716768735902, 6782064770782366, 5647403394863900, 7349447401002012, 6214751396909980, 6782099398956188, 5647403394863775, 7349447401002015, 6214751396909599, 6782099398956191, 5647403394864029, 7349447401002013, 6214751396909853, 6782099398956189, 5647403394863646, 7349447401002014, 6214751396909726, 6782099398956190]),
  ([16, 16, 2, 3, 16, 16, 6, 7, 0, 1, 16, 16, 4, 5, 16, 16], #[5648918981449751, 7350963256023064, 6216266715060246, 6783615522412569, 5648918981449751, 7350963256023064, 6216266715060246, 6783615522412569, 5648918981449751, 7350963256023064, 6216266715060246, 6783615522412569, 5648918981449751, 7350963256023064, 6216266715060246, 6783615522412569, 5648953341188503, 7350997615761816, 6216301074798998, 6783649882151321, 5648953341188503, 7350997615761816, 6216301074798998, 6783649882151321, 5648953341188503, 7350997615761816, 6216301074798998, 6783649882151321, 5648953341188503, 7350997615761816, 6216301074798998, 6783649882151321, 5648884621711511, 7350928896284824, 6216232355322006, 6783581162674329, 5648884621711511, 7350928896284824, 6216232355322006, 6783581162674329, 5648884621711511, 7350928896284824, 6216232355322006, 6783581162674329, 5648884621711511, 7350928896284824, 6216232355322006, 6783581162674329, 5648987700926743, 7351031975500056, 6216335434537238, 6783684241889561, 5648987700926743, 7351031975500056, 6216335434537238, 6783684241889561, 5648987700926743, 7351031975500056, 6216335434537238, 6783684241889561, 5648987700926743, 7351031975500056, 6216335434537238, 6783684241889561]),
  ([16, 16, 2, 3, 4, 5, 16, 16, 0, 1, 16, 16, 16, 16, 6, 7], #[5647611163904532, 7349655170042388, 6214959165950484, 6782307167996436, 5647611163904532, 7349655170042388, 6214959165950484, 6782307167996436, 5647611163904532, 7349655170042388, 6214959165950484, 6782307167996436, 5647611163904532, 7349655170042388, 6214959165950484, 6782307167996436, 5647645792077582, 7349689798215438, 6214993794123534, 6782341796169486, 5647645792077582, 7349689798215438, 6214993794123534, 6782341796169486, 5647645792077582, 7349689798215438, 6214993794123534, 6782341796169486, 5647645792077582, 7349689798215438, 6214993794123534, 6782341796169486, 5647368766687635, 7349412772825491, 6214716768733587, 6782064770779539, 5647368766687635, 7349412772825491, 6214716768733587, 6782064770779539, 5647368766687635, 7349412772825491, 6214716768733587, 6782064770779539, 5647368766687635, 7349412772825491, 6214716768733587, 6782064770779539, 5647403394861330, 7349447400999186, 6214751396907282, 6782099398953234, 5647403394861330, 7349447400999186, 6214751396907282, 6782099398953234, 5647403394861330, 7349447400999186, 6214751396907282, 6782099398953234, 5647403394861330, 7349447400999186, 6214751396907282, 6782099398953234]),
  ([16, 1, 16, 3, 16, 5, 16, 7, 0, 16, 2, 16, 4, 16, 6, 16], #[1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715]),
  ([16, 1, 16, 3, 4, 16, 6, 16, 0, 16, 2, 16, 16, 5, 16, 7], #[11347479490924700, 11347479490924700, 11347479490924700, 11347479490924700, 11347479493071135, 11347479493071135, 11347479493071135, 11347479493071135, 11347479488843805, 11347479488843805, 11347479488843805, 11347479488843805, 11347479495152030, 11347479495152030, 11347479495152030, 11347479495152030, 7943426119504028, 7943426119504028, 7943426119504028, 7943426119504028, 7943426121650463, 7943426121650463, 7943426121650463, 7943426121650463, 7943426117423133, 7943426117423133, 7943426117423133, 7943426117423133, 7943426123731358, 7943426123731358, 7943426123731358, 7943426123731358, 10779889093775516, 10779889093775516, 10779889093775516, 10779889093775516, 10779889095921951, 10779889095921951, 10779889095921951, 10779889095921951, 10779889091694621, 10779889091694621, 10779889091694621, 10779889091694621, 10779889098002846, 10779889098002846, 10779889098002846, 10779889098002846, 10212575722016924, 10212575722016924, 10212575722016924, 10212575722016924, 10212575724163359, 10212575724163359, 10212575724163359, 10212575724163359, 10212575719936029, 10212575719936029, 10212575719936029, 10212575719936029, 10212575726244254, 10212575726244254, 10212575726244254, 10212575726244254]),
  ([16, 1, 2, 16, 16, 5, 6, 16, 0, 16, 16, 3, 4, 16, 16, 7], #[567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905]),
  ([16, 1, 2, 16, 4, 16, 16, 7, 0, 16, 16, 3, 16, 5, 6, 16], #[24378891275933095, 21014385694937770, 26063343089686310, 20473425974071855, 26617496950085540, 22144683648291755, 23807145229489445, 21594927834403630, 26063343089686310, 20473425974071855, 24378891275933095, 21014385694937770, 23807145229489445, 21594927834403630, 26617496950085540, 22144683648291755, 24378925891425703, 21014420310430378, 26063377705178918, 20473460589564463, 26617531565578148, 22144718263784363, 23807179844982053, 21594962449896238, 26063377705178918, 20473460589564463, 24378925891425703, 21014420310430378, 23807179844982053, 21594962449896238, 26617531565578148, 22144718263784363, 24378648876602791, 21014143295607466, 26063100690356006, 20473183574741551, 26617254550755236, 22144441248961451, 23806902830159141, 21594685435073326, 26063100690356006, 20473183574741551, 24378648876602791, 21014143295607466, 23806902830159141, 21594685435073326, 26617254550755236, 22144441248961451, 24378683502663079, 21014177921667754, 26063135316416294, 20473218200801839, 26617289176815524, 22144475875021739, 23806937456219429, 21594720061133614, 26063135316416294, 20473218200801839, 24378683502663079, 21014177921667754, 23806937456219429, 21594720061133614, 26617289176815524, 22144475875021739]),
]

private theorem charts7_eq : charts7.map Prod.fst = shapes ([0, 1, 2] : List (Fin 4)) := by
  decide +kernel

private theorem charts7_valid : charts7.all (fun (s, w) =>
    (List.range 64).all (checkChart 3 s w)) = true := by
  decide +kernel

private def charts8 : List (List ℕ × Array ℕ) := [
  ([0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[21, 21, 21, 21]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[21, 21, 21, 21]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[15, 16, 8, 9]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[17, 17, 17, 17]),
  ([0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[26, 26, 26, 26]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[15, 16, 8, 9]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[8, 9, 15, 16]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[26, 26, 26, 26]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[8, 9, 15, 16]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[21, 21, 21, 21]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16], #[15, 9, 8, 14]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[15, 9, 8, 14]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16], #[17, 17, 17, 17]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16], #[8, 14, 15, 9]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16], #[1, 1, 1, 1]),
  ([16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16], #[2, 2, 2, 2]),
  ([16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16], #[3, 3, 3, 3]),
  ([16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16], #[21, 21, 21, 21]),
  ([16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16], #[8, 14, 15, 9]),
  ([16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16], #[0, 0, 0, 0]),
  ([16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16], #[3, 3, 3, 3]),
]

private theorem charts8_eq : charts8.map Prod.fst = shapes ([3] : List (Fin 4)) := by
  decide +kernel

private theorem charts8_valid : charts8.all (fun (s, w) =>
    (List.range 4).all (checkChart 1 s w)) = true := by
  decide +kernel

private def charts9 : List (List ℕ × Array ℕ) := [
  ([0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16], #[2820, 3207, 2949, 3078, 2820, 3207, 2949, 3078, 2820, 3207, 2949, 3078, 2820, 3207, 2949, 3078]),
  ([0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542]),
  ([0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[527, 911, 655, 783, 528, 912, 656, 784, 520, 904, 648, 776, 521, 905, 649, 777]),
  ([0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[1958, 1957, 1959, 1956, 2086, 2085, 2087, 2084, 1062, 1061, 1063, 1060, 1190, 1189, 1191, 1188]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16, 16, 16], #[2447, 2447, 2447, 2447, 2066, 2066, 2066, 2066, 2568, 2568, 2568, 2568, 1166, 1166, 1166, 1166]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 2, 16, 16, 16], #[1939, 1939, 1939, 1939, 2320, 2320, 2320, 2320, 1044, 1044, 1044, 1044, 1801, 1801, 1801, 1801]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 2, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[2948, 3079, 2821, 3206, 2948, 3079, 2821, 3206, 2948, 3079, 2821, 3206, 2948, 3079, 2821, 3206]),
  ([16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16], #[1412, 1543, 1285, 1670, 1412, 1543, 1285, 1670, 1412, 1543, 1285, 1670, 1412, 1543, 1285, 1670]),
  ([16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[520, 904, 648, 776, 521, 905, 649, 777, 527, 911, 655, 783, 528, 912, 656, 784]),
  ([16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781]),
  ([16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[1063, 1061, 1062, 1060, 1191, 1189, 1190, 1188, 1959, 1957, 1958, 1956, 2087, 2085, 2086, 2084]),
  ([16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 3, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16], #[2568, 2568, 2568, 2568, 1166, 1166, 1166, 1166, 2447, 2447, 2447, 2447, 2066, 2066, 2066, 2066]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 16, 3, 16, 16, 2, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 16, 3, 16, 16, 16, 16, 2, 16], #[1044, 1044, 1044, 1044, 1801, 1801, 1801, 1801, 1939, 1939, 1939, 1939, 2320, 2320, 2320, 2320]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16], #[2821, 3206, 2948, 3079, 2821, 3206, 2948, 3079, 2821, 3206, 2948, 3079, 2821, 3206, 2948, 3079]),
  ([16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3], #[1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671, 1413, 1542, 1284, 1671]),
  ([16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16], #[655, 783, 527, 911, 649, 777, 521, 905, 648, 776, 520, 904, 654, 782, 526, 910]),
  ([16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16], #[651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909, 651, 780, 522, 909]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16], #[1959, 1956, 1958, 1957, 1191, 1188, 1190, 1189, 1063, 1060, 1062, 1061, 1831, 1828, 1830, 1829]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 16, 3, 2, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[2575, 2575, 2575, 2575, 1170, 1170, 1170, 1170, 2440, 2440, 2440, 2440, 2062, 2062, 2062, 2062]),
  ([16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 2, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[1940, 1940, 1940, 1940, 2313, 2313, 2313, 2313, 1043, 1043, 1043, 1043, 1808, 1808, 1808, 1808]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3], #[2949, 3078, 2820, 3207, 2949, 3078, 2820, 3207, 2949, 3078, 2820, 3207, 2949, 3078, 2820, 3207]),
  ([16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16], #[1285, 1670, 1412, 1543, 1285, 1670, 1412, 1543, 1285, 1670, 1412, 1543, 1285, 1670, 1412, 1543]),
  ([16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16], #[648, 776, 520, 904, 654, 782, 526, 910, 655, 783, 527, 911, 649, 777, 521, 905]),
  ([16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16], #[650, 781, 523, 908, 650, 781, 523, 908, 650, 781, 523, 908, 650, 781, 523, 908]),
  ([16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 16, 16, 1, 0, 16, 16, 3, 2, 16, 16, 16, 16, 16], #[1062, 1060, 1063, 1061, 1830, 1828, 1831, 1829, 1958, 1956, 1959, 1957, 1190, 1188, 1191, 1189]),
  ([16, 16, 16, 16, 16, 1, 0, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 1, 16, 16, 0, 16, 16, 3, 16, 16, 2, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[2440, 2440, 2440, 2440, 2062, 2062, 2062, 2062, 2575, 2575, 2575, 2575, 1170, 1170, 1170, 1170]),
  ([16, 16, 16, 1, 16, 16, 0, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 1, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 2, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[1043, 1043, 1043, 1043, 1808, 1808, 1808, 1808, 1940, 1940, 1940, 1940, 2313, 2313, 2313, 2313]),
  ([16, 1, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
]

private theorem charts9_eq : charts9.map Prod.fst = shapes ([0, 3] : List (Fin 4)) := by
  decide +kernel

private theorem charts9_valid : charts9.all (fun (s, w) =>
    (List.range 16).all (checkChart 2 s w)) = true := by
  decide +kernel

private def charts10 : List (List ℕ × Array ℕ) := [
  ([0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[1948, 1951, 1949, 1950, 2076, 2079, 2077, 2078, 1052, 1055, 1053, 1054, 1180, 1183, 1181, 1182]),
  ([0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[1958, 1957, 1959, 1956, 2086, 2085, 2087, 2084, 1062, 1061, 1063, 1060, 1190, 1189, 1191, 1188]),
  ([0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 2, 16, 16, 16], #[1939, 1939, 1939, 1939, 2320, 2320, 2320, 2320, 1044, 1044, 1044, 1044, 1801, 1801, 1801, 1801]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3, 16, 2, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 2, 16, 16, 16], #[1939, 1939, 1939, 1939, 2320, 2320, 2320, 2320, 1044, 1044, 1044, 1044, 1801, 1801, 1801, 1801]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16, 16, 2, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[1948, 1951, 1949, 1950, 2076, 2079, 2077, 2078, 1052, 1055, 1053, 1054, 1180, 1183, 1181, 1182]),
  ([16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[1959, 1956, 1958, 1957, 2087, 2084, 2086, 2085, 1063, 1060, 1062, 1061, 1191, 1188, 1190, 1189]),
  ([16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 2, 16, 16], #[1939, 1939, 1939, 1939, 2320, 2320, 2320, 2320, 1044, 1044, 1044, 1044, 1801, 1801, 1801, 1801]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16, 2, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16, 16], #[1939, 1939, 1939, 1939, 2320, 2320, 2320, 2320, 1044, 1044, 1044, 1044, 1801, 1801, 1801, 1801]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16], #[1948, 1951, 1949, 1950, 1180, 1183, 1181, 1182, 1052, 1055, 1053, 1054, 1820, 1823, 1821, 1822]),
  ([16, 16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16], #[1959, 1956, 1958, 1957, 1191, 1188, 1190, 1189, 1063, 1060, 1062, 1061, 1831, 1828, 1830, 1829]),
  ([16, 16, 16, 16, 0, 16, 16, 1, 16, 2, 3, 16, 16, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 1, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[1940, 1940, 1940, 1940, 2313, 2313, 2313, 2313, 1043, 1043, 1043, 1043, 1808, 1808, 1808, 1808]),
  ([16, 16, 1, 16, 0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[1940, 1940, 1940, 1940, 2313, 2313, 2313, 2313, 1043, 1043, 1043, 1043, 1808, 1808, 1808, 1808]),
  ([16, 16, 16, 1, 0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16], #[1948, 1951, 1949, 1950, 1180, 1183, 1181, 1182, 1052, 1055, 1053, 1054, 1820, 1823, 1821, 1822]),
  ([16, 16, 16, 16, 16, 0, 16, 1, 2, 16, 3, 16, 16, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16], #[1958, 1957, 1959, 1956, 1190, 1189, 1191, 1188, 1062, 1061, 1063, 1060, 1830, 1829, 1831, 1828]),
  ([16, 16, 16, 16, 16, 0, 1, 16, 2, 16, 16, 3, 16, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 3, 16, 2, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 1, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[1940, 1940, 1940, 1940, 2313, 2313, 2313, 2313, 1043, 1043, 1043, 1043, 1808, 1808, 1808, 1808]),
  ([16, 16, 16, 1, 16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[1940, 1940, 1940, 1940, 2313, 2313, 2313, 2313, 1043, 1043, 1043, 1043, 1808, 1808, 1808, 1808]),
  ([16, 16, 1, 16, 16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
]

private theorem charts10_eq : charts10.map Prod.fst = shapes ([1, 3] : List (Fin 4)) := by
  decide +kernel

private theorem charts10_valid : charts10.all (fun (s, w) =>
    (List.range 16).all (checkChart 2 s w)) = true := by
  decide +kernel

private def charts11 : List (List ℕ × Array ℕ) := [
  ([0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7, 16, 16, 16, 16], #[12525981181347076, 14214934932424327, 13088965765039493, 13651950348731910, 12539175320929540, 14228129072006791, 13102159904621957, 13665144488314374, 12530379227874564, 14219332978951815, 13093363811566981, 13656348395259398, 12534777274402052, 14223731025479303, 13097761858094469, 13660746441786886, 12525981181347076, 14214934932424327, 13088965765039493, 13651950348731910, 12539175320929540, 14228129072006791, 13102159904621957, 13665144488314374, 12530379227874564, 14219332978951815, 13093363811566981, 13656348395259398, 12534777274402052, 14223731025479303, 13097761858094469, 13660746441786886, 12525981181347076, 14214934932424327, 13088965765039493, 13651950348731910, 12539175320929540, 14228129072006791, 13102159904621957, 13665144488314374, 12530379227874564, 14219332978951815, 13093363811566981, 13656348395259398, 12534777274402052, 14223731025479303, 13097761858094469, 13660746441786886, 12525981181347076, 14214934932424327, 13088965765039493, 13651950348731910, 12539175320929540, 14228129072006791, 13102159904621957, 13665144488314374, 12530379227874564, 14219332978951815, 13093363811566981, 13656348395259398, 12534777274402052, 14223731025479303, 13097761858094469, 13660746441786886]),
  ([0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 4, 5, 6, 7], #[5647611163906972, 7349655170045084, 6214959165952796, 6782307167999004, 5647611163906591, 7349655170045087, 6214959165952671, 6782307167999007, 5647611163906845, 7349655170045085, 6214959165952925, 6782307167999005, 5647611163906718, 7349655170045086, 6214959165952542, 6782307167999006, 5647645792080796, 7349689798218908, 6214993794126620, 6782341796172828, 5647645792080415, 7349689798218911, 6214993794126495, 6782341796172831, 5647645792080669, 7349689798218909, 6214993794126749, 6782341796172829, 5647645792080542, 7349689798218910, 6214993794126366, 6782341796172830, 5647368766690204, 7349412772828316, 6214716768736028, 6782064770782236, 5647368766689823, 7349412772828319, 6214716768735903, 6782064770782239, 5647368766690077, 7349412772828317, 6214716768736157, 6782064770782237, 5647368766689950, 7349412772828318, 6214716768735774, 6782064770782238, 5647403394864028, 7349447401002140, 6214751396909852, 6782099398956060, 5647403394863647, 7349447401002143, 6214751396909727, 6782099398956063, 5647403394863901, 7349447401002141, 6214751396909981, 6782099398956061, 5647403394863774, 7349447401002142, 6214751396909598, 6782099398956062]),
  ([0, 1, 16, 16, 16, 16, 2, 3, 4, 5, 16, 16, 16, 16, 6, 7], #[12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116]),
  ([0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 6, 7, 4, 5, 16, 16], #[2296299709958547, 3998343716096403, 2863647712004499, 3430995714050451, 2296299709958547, 3998343716096403, 2863647712004499, 3430995714050451, 2296299709958547, 3998343716096403, 2863647712004499, 3430995714050451, 2296299709958547, 3998343716096403, 2863647712004499, 3430995714050451, 2296403594479632, 3998447600617488, 2863751596525584, 3431099598571536, 2296403594479632, 3998447600617488, 2863751596525584, 3431099598571536, 2296403594479632, 3998447600617488, 2863751596525584, 3431099598571536, 2296403594479632, 3998447600617488, 2863751596525584, 3431099598571536, 2296057312741908, 3998101318879764, 2863405314787860, 3430753316833812, 2296057312741908, 3998101318879764, 2863405314787860, 3430753316833812, 2296057312741908, 3998101318879764, 2863405314787860, 3430753316833812, 2296057312741908, 3998101318879764, 2863405314787860, 3430753316833812, 2296265081783433, 3998309087921289, 2863613083829385, 3430961085875337, 2296265081783433, 3998309087921289, 2863613083829385, 3430961085875337, 2296265081783433, 3998309087921289, 2863613083829385, 3430961085875337, 2296265081783433, 3998309087921289, 2863613083829385, 3430961085875337]),
  ([0, 16, 2, 16, 16, 1, 16, 3, 4, 16, 6, 16, 16, 5, 16, 7], #[14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530]),
  ([0, 16, 2, 16, 16, 1, 16, 3, 16, 5, 16, 7, 4, 16, 6, 16], #[10780131488895004, 10780131488895004, 10780131488895004, 10780131488895004, 10780131495235999, 10780131495235999, 10780131495235999, 10780131495235999, 10780131491008669, 10780131491008669, 10780131491008669, 10780131491008669, 10780131493122334, 10780131493122334, 10780131493122334, 10780131493122334, 9078191373619228, 9078191373619228, 9078191373619228, 9078191373619228, 9078191379960223, 9078191379960223, 9078191379960223, 9078191379960223, 9078191375732893, 9078191375732893, 9078191375732893, 9078191375732893, 9078191377846558, 9078191377846558, 9078191377846558, 9078191377846558, 11347237091610652, 11347237091610652, 11347237091610652, 11347237091610652, 11347237097951647, 11347237097951647, 11347237097951647, 11347237097951647, 11347237093724317, 11347237093724317, 11347237093724317, 11347237093724317, 11347237095837982, 11347237095837982, 11347237095837982, 11347237095837982, 5106616861397020, 5106616861397020, 5106616861397020, 5106616861397020, 5106616867738015, 5106616867738015, 5106616867738015, 5106616867738015, 5106616863510685, 5106616863510685, 5106616863510685, 5106616863510685, 5106616865624350, 5106616865624350, 5106616865624350, 5106616865624350]),
  ([0, 16, 16, 3, 16, 1, 2, 16, 4, 16, 16, 7, 16, 5, 6, 16], #[9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385]),
  ([0, 16, 16, 3, 16, 1, 2, 16, 16, 5, 6, 16, 4, 16, 16, 7], #[26063343087572774, 20473425971958319, 24378891273819559, 21014385692824234, 23807145227375909, 21594927832290094, 26617496947972004, 22144683646178219, 24378891273819559, 21014385692824234, 26063343087572774, 20473425971958319, 26617496947972004, 22144683646178219, 23807145227375909, 21594927832290094, 26063446965753638, 20473529850139183, 24378995152000423, 21014489571005098, 23807249105556773, 21595031710470958, 26617600826152868, 22144787524359083, 24378995152000423, 21014489571005098, 26063446965753638, 20473529850139183, 26617600826152868, 22144787524359083, 23807249105556773, 21595031710470958, 26063100692469542, 20473183576855087, 24378648878716327, 21014143297721002, 23806902832272677, 21594685437186862, 26617254552868772, 22144441251074987, 24378648878716327, 21014143297721002, 26063100692469542, 20473183576855087, 26617254552868772, 22144441251074987, 23806902832272677, 21594685437186862, 26063308438263590, 20473391322649135, 24378856624510375, 21014351043515050, 23807110578066725, 21594893182980910, 26617462298662820, 22144648996869035, 24378856624510375, 21014351043515050, 26063308438263590, 20473391322649135, 26617462298662820, 22144648996869035, 23807110578066725, 21594893182980910]),
  ([16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7], #[12530413856032133, 14219298350761478, 13093329183376644, 13656383023416967, 12534811902592389, 14223696397321734, 13097727229936900, 13660781069977223, 12526015809537413, 14214900304266758, 13088931136881924, 13651984976922247, 12539209949087109, 14228094443816454, 13102125276431620, 13665179116471943, 12530413856032133, 14219298350761478, 13093329183376644, 13656383023416967, 12534811902592389, 14223696397321734, 13097727229936900, 13660781069977223, 12526015809537413, 14214900304266758, 13088931136881924, 13651984976922247, 12539209949087109, 14228094443816454, 13102125276431620, 13665179116471943, 12530413856032133, 14219298350761478, 13093329183376644, 13656383023416967, 12534811902592389, 14223696397321734, 13097727229936900, 13660781069977223, 12526015809537413, 14214900304266758, 13088931136881924, 13651984976922247, 12539209949087109, 14228094443816454, 13102125276431620, 13665179116471943, 12530413856032133, 14219298350761478, 13093329183376644, 13656383023416967, 12534811902592389, 14223696397321734, 13097727229936900, 13660781069977223, 12526015809537413, 14214900304266758, 13088931136881924, 13651984976922247, 12539209949087109, 14228094443816454, 13102125276431620, 13665179116471943]),
  ([16, 16, 16, 16, 0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16], #[6214959165952796, 6782307167999004, 5647611163906972, 7349655170045084, 6214959165952671, 6782307167999007, 5647611163906591, 7349655170045087, 6214959165952925, 6782307167999005, 5647611163906845, 7349655170045085, 6214959165952542, 6782307167999006, 5647611163906718, 7349655170045086, 6214751396909852, 6782099398956060, 5647403394864028, 7349447401002140, 6214751396909727, 6782099398956063, 5647403394863647, 7349447401002143, 6214751396909981, 6782099398956061, 5647403394863901, 7349447401002141, 6214751396909598, 6782099398956062, 5647403394863774, 7349447401002142, 6214716768736028, 6782064770782236, 5647368766690204, 7349412772828316, 6214716768735903, 6782064770782239, 5647368766689823, 7349412772828319, 6214716768736157, 6782064770782237, 5647368766690077, 7349412772828317, 6214716768735774, 6782064770782238, 5647368766689950, 7349412772828318, 6214924537778972, 6782272539825180, 5647576535733148, 7349620541871260, 6214924537778847, 6782272539825183, 5647576535732767, 7349620541871263, 6214924537779101, 6782272539825181, 5647576535733021, 7349620541871261, 6214924537778718, 6782272539825182, 5647576535732894, 7349620541871262]),
  ([16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 6, 7, 4, 5, 16, 16], #[12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557, 12582985866625675, 14249880128717580, 13141503147442698, 13691362847900557]),
  ([16, 16, 2, 3, 0, 1, 16, 16, 4, 5, 16, 16, 16, 16, 6, 7], #[2863647712004628, 3430995714050580, 2296299709958676, 3998343716096532, 2863647712004628, 3430995714050580, 2296299709958676, 3998343716096532, 2863647712004628, 3430995714050580, 2296299709958676, 3998343716096532, 2863647712004628, 3430995714050580, 2296299709958676, 3998343716096532, 2863751596524681, 3431099598570633, 2296403594478729, 3998447600616585, 2863751596524681, 3431099598570633, 2296403594478729, 3998447600616585, 2863751596524681, 3431099598570633, 2296403594478729, 3998447600616585, 2863751596524681, 3431099598570633, 2296403594478729, 3998447600616585, 2863405314787731, 3430753316833683, 2296057312741779, 3998101318879635, 2863405314787731, 3430753316833683, 2296057312741779, 3998101318879635, 2863405314787731, 3430753316833683, 2296057312741779, 3998101318879635, 2863405314787731, 3430753316833683, 2296057312741779, 3998101318879635, 2863613083830288, 3430961085876240, 2296265081784336, 3998309087922192, 2863613083830288, 3430961085876240, 2296265081784336, 3998309087922192, 2863613083830288, 3430961085876240, 2296265081784336, 3998309087922192, 2863613083830288, 3430961085876240, 2296265081784336, 3998309087922192]),
  ([16, 1, 16, 3, 0, 16, 2, 16, 16, 5, 16, 7, 4, 16, 6, 16], #[1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810]),
  ([16, 1, 16, 3, 0, 16, 2, 16, 4, 16, 6, 16, 16, 5, 16, 7], #[11347479490924700, 11347479490924700, 11347479490924700, 11347479490924700, 11347479493071135, 11347479493071135, 11347479493071135, 11347479493071135, 11347479488843805, 11347479488843805, 11347479488843805, 11347479488843805, 11347479495152030, 11347479495152030, 11347479495152030, 11347479495152030, 5106755376189596, 5106755376189596, 5106755376189596, 5106755376189596, 5106755378336031, 5106755378336031, 5106755378336031, 5106755378336031, 5106755374108701, 5106755374108701, 5106755374108701, 5106755374108701, 5106755380416926, 5106755380416926, 5106755380416926, 5106755380416926, 10779889093775516, 10779889093775516, 10779889093775516, 10779889093775516, 10779889095921951, 10779889095921951, 10779889095921951, 10779889095921951, 10779889091694621, 10779889091694621, 10779889091694621, 10779889091694621, 10779889098002846, 10779889098002846, 10779889098002846, 10779889098002846, 9078052863021212, 9078052863021212, 9078052863021212, 9078052863021212, 9078052865167647, 9078052865167647, 9078052865167647, 9078052865167647, 9078052860940317, 9078052860940317, 9078052860940317, 9078052860940317, 9078052867248542, 9078052867248542, 9078052867248542, 9078052867248542]),
  ([16, 1, 2, 16, 0, 16, 16, 3, 16, 5, 6, 16, 4, 16, 16, 7], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 1, 2, 16, 0, 16, 16, 3, 4, 16, 16, 7, 16, 5, 6, 16], #[24378891275933095, 21014385694937770, 26063343089686310, 20473425974071855, 26617496950085540, 22144683648291755, 23807145229489445, 21594927834403630, 26063343089686310, 20473425974071855, 24378891275933095, 21014385694937770, 23807145229489445, 21594927834403630, 26617496950085540, 22144683648291755, 24378995137205671, 21014489556210346, 26063446950958886, 20473529835344431, 26617600811358116, 22144787509564331, 23807249090762021, 21595031695676206, 26063446950958886, 20473529835344431, 24378995137205671, 21014489556210346, 23807249090762021, 21595031695676206, 26617600811358116, 22144787509564331, 24378648876602791, 21014143295607466, 26063100690356006, 20473183574741551, 26617254550755236, 22144441248961451, 23806902830159141, 21594685435073326, 26063100690356006, 20473183574741551, 24378648876602791, 21014143295607466, 23806902830159141, 21594685435073326, 26617254550755236, 22144441248961451, 24378856639305127, 21014351058309802, 26063308453058342, 20473391337443887, 26617462313457572, 22144649011663787, 23807110592861477, 21594893197775662, 26063308453058342, 20473391337443887, 24378856639305127, 21014351058309802, 23807110592861477, 21594893197775662, 26617462313457572, 22144649011663787]),
]

private theorem charts11_eq : charts11.map Prod.fst = shapes ([0, 1, 3] : List (Fin 4)) := by
  decide +kernel

private theorem charts11_valid : charts11.all (fun (s, w) =>
    (List.range 64).all (checkChart 3 s w)) = true := by
  decide +kernel

private def charts12 : List (List ℕ × Array ℕ) := [
  ([0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16, 16], #[2575, 1808, 2440, 2313, 1170, 1940, 2062, 1043, 2440, 2313, 2575, 1808, 2062, 1043, 1170, 1940]),
  ([0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16], #[2575, 1808, 2440, 2313, 1170, 1940, 2062, 1043, 2440, 2313, 2575, 1808, 2062, 1043, 1170, 1940]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 3, 16, 16, 16], #[1043, 1170, 1940, 2062, 1808, 2440, 2313, 2575, 1940, 2062, 1043, 1170, 2313, 2575, 1808, 2440]),
  ([0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 3, 16, 16, 16], #[1043, 1170, 1940, 2062, 1808, 2440, 2313, 2575, 1940, 2062, 1043, 1170, 2313, 2575, 1808, 2440]),
  ([16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16], #[2575, 1808, 2440, 2313, 1170, 1940, 2062, 1043, 2440, 2313, 2575, 1808, 2062, 1043, 1170, 1940]),
  ([16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[2575, 1808, 2440, 2313, 1170, 1940, 2062, 1043, 2440, 2313, 2575, 1808, 2062, 1043, 1170, 1940]),
  ([16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 3, 16, 16], #[1043, 1170, 1940, 2062, 1808, 2440, 2313, 2575, 1940, 2062, 1043, 1170, 2313, 2575, 1808, 2440]),
  ([16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[1043, 1170, 1940, 2062, 1808, 2440, 2313, 2575, 1940, 2062, 1043, 1170, 2313, 2575, 1808, 2440]),
  ([16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16], #[2440, 2313, 2575, 1808, 2062, 1043, 1170, 1940, 2575, 1808, 2440, 2313, 1170, 1940, 2062, 1043]),
  ([16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 0, 16, 16, 16, 1, 16, 2, 16, 16, 16, 3, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16], #[2440, 2313, 2575, 1808, 2062, 1043, 1170, 1940, 2575, 1808, 2440, 2313, 1170, 1940, 2062, 1043]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 3, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 3, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16], #[3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483, 3483]),
  ([16, 16, 0, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[1940, 2062, 1043, 1170, 2313, 2575, 1808, 2440, 1043, 1170, 1940, 2062, 1808, 2440, 2313, 2575]),
  ([16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354, 3354]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129]),
  ([16, 16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[1940, 2062, 1043, 1170, 2313, 2575, 1808, 2440, 1043, 1170, 1940, 2062, 1808, 2440, 2313, 2575]),
  ([16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3], #[2440, 2313, 2575, 1808, 2062, 1043, 1170, 1940, 2575, 1808, 2440, 2313, 1170, 1940, 2062, 1043]),
  ([16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 0, 16, 16, 16, 1, 16, 2, 16, 16, 16, 3, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 0, 16, 16, 16, 1, 2, 16, 16, 16, 3, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3], #[2440, 2313, 2575, 1808, 2062, 1043, 1170, 1940, 2575, 1808, 2440, 2313, 1170, 1940, 2062, 1043]),
  ([16, 16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 0, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16], #[2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193, 2193]),
  ([16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 0, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3], #[1940, 2062, 1043, 1170, 2313, 2575, 1808, 2440, 1043, 1170, 1940, 2062, 1808, 2440, 2313, 2575]),
  ([16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16], #[387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]),
  ([16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16], #[2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709, 2709]),
  ([16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16], #[258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258]),
  ([16, 16, 16, 0, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3], #[1940, 2062, 1043, 1170, 2313, 2575, 1808, 2440, 1043, 1170, 1940, 2062, 1808, 2440, 2313, 2575]),
]

private theorem charts12_eq : charts12.map Prod.fst = shapes ([2, 3] : List (Fin 4)) := by
  decide +kernel

private theorem charts12_valid : charts12.all (fun (s, w) =>
    (List.range 16).all (checkChart 2 s w)) = true := by
  decide +kernel

private def charts13 : List (List ℕ × Array ℕ) := [
  ([0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7, 16, 16], #[11355898931151375, 11369196149949327, 11360331337417359, 11364763743683343, 7978197602107920, 7991494820905872, 7982630008373904, 7987062414639888, 10792948694614536, 10806245913412488, 10797381100880520, 10801813507146504, 10229998474854921, 10243295693652873, 10234430881120905, 10238863287386889, 5163446497018386, 5176743715816338, 5167878903284370, 5172311309550354, 8541147832353300, 8554445051151252, 8545580238619284, 8550012644885268, 9104098041627150, 9117395260425102, 9108530447893134, 9112962854159118, 4600496277258771, 4613793496056723, 4604928683524755, 4609361089790739, 10792948694614536, 10806245913412488, 10797381100880520, 10801813507146504, 10229998474854921, 10243295693652873, 10234430881120905, 10238863287386889, 11355898931151375, 11369196149949327, 11360331337417359, 11364763743683343, 7978197602107920, 7991494820905872, 7982630008373904, 7987062414639888, 9104098041627150, 9117395260425102, 9108530447893134, 9112962854159118, 4600496277258771, 4613793496056723, 4604928683524755, 4609361089790739, 5163446497018386, 5176743715816338, 5167878903284370, 5172311309550354, 8541147832353300, 8554445051151252, 8545580238619284, 8550012644885268]),
  ([0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 4, 5, 16, 16, 6, 7], #[5858341319082518, 7547295070159769, 6421325902774935, 6984310486467352, 5871535458664982, 7560489209742233, 6434520042357399, 6997504626049816, 5862739365610006, 7551693116687257, 6425723949302423, 6988708532994840, 5867137412137494, 7556091163214745, 6430121995829911, 6993106579522328, 5858341319082518, 7547295070159769, 6421325902774935, 6984310486467352, 5871535458664982, 7560489209742233, 6434520042357399, 6997504626049816, 5862739365610006, 7551693116687257, 6425723949302423, 6988708532994840, 5867137412137494, 7556091163214745, 6430121995829911, 6993106579522328, 5858341319082518, 7547295070159769, 6421325902774935, 6984310486467352, 5871535458664982, 7560489209742233, 6434520042357399, 6997504626049816, 5862739365610006, 7551693116687257, 6425723949302423, 6988708532994840, 5867137412137494, 7556091163214745, 6430121995829911, 6993106579522328, 5858341319082518, 7547295070159769, 6421325902774935, 6984310486467352, 5871535458664982, 7560489209742233, 6434520042357399, 6997504626049816, 5862739365610006, 7551693116687257, 6425723949302423, 6988708532994840, 5867137412137494, 7556091163214745, 6430121995829911, 6993106579522328]),
  ([0, 1, 16, 16, 16, 16, 2, 3, 4, 5, 16, 16, 16, 16, 6, 7], #[12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116, 12578553191924234, 14254312803419021, 13145935822144139, 13686930173199116]),
  ([0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 4, 5, 6, 7, 16, 16], #[4547719718928915, 4561016937726867, 4552152125194899, 4556584531460883, 5110669938688530, 5123967157486482, 5115102344954514, 5119534751220498, 8488371274023444, 8501668492821396, 8492803680289428, 8497236086555412, 9051321483297294, 9064618702095246, 9055753889563278, 9060186295829262, 7925421043778064, 7938718262576016, 7929853450044048, 7934285856310032, 10740172136284680, 10753469355082632, 10744604542550664, 10749036948816648, 10177221916525065, 10190519135323017, 10181654322791049, 10186086729057033, 11303122372821519, 11316419591619471, 11307554779087503, 11311987185353487, 8488371274023444, 8501668492821396, 8492803680289428, 8497236086555412, 9051321483297294, 9064618702095246, 9055753889563278, 9060186295829262, 4547719718928915, 4561016937726867, 4552152125194899, 4556584531460883, 5110669938688530, 5123967157486482, 5115102344954514, 5119534751220498, 10177221916525065, 10190519135323017, 10181654322791049, 10186086729057033, 11303122372821519, 11316419591619471, 11307554779087503, 11311987185353487, 7925421043778064, 7938718262576016, 7929853450044048, 7934285856310032, 10740172136284680, 10753469355082632, 10744604542550664, 10749036948816648]),
  ([0, 16, 16, 1, 2, 16, 16, 3, 4, 16, 16, 5, 6, 16, 16, 7], #[21480760393582512, 20917810438064048, 22043710349100976, 20354860482545584, 21454166761408563, 20891216805890099, 22017116716927027, 20328266850371635, 21476328255652913, 20913378300134449, 22039278211171377, 20350428344615985, 21471896117855410, 20908946162336946, 22034846073373874, 20345996206818482, 21432003924887856, 20869053969369392, 21994953880406320, 20306104013850928, 21458599167724083, 20895649212205619, 22021549123242547, 20332699256687155, 21463031037003569, 20900081081485105, 22025980992522033, 20337131125966641, 21427572055525810, 20864622100007346, 21990522011044274, 20301672144488882, 21476327987217456, 20913378031698992, 22039277942735920, 20350428076180528, 21471896386290867, 20908946430772403, 22034846341809331, 20345996475253939, 21480760662017969, 20917810706499505, 22043710617536433, 20354860750981041, 21454166492973106, 20891216537454642, 22017116448491570, 20328266581936178, 21463030768568112, 20900080813049648, 22025980724086576, 20337130857531184, 21427572323961267, 20864622368442803, 21990522279479731, 20301672412924339, 21432004193323313, 20869054237804849, 21994954148841777, 20306104282286385, 21458598899288626, 20895648943770162, 22021548854807090, 20332698988251698]),
  ([0, 16, 16, 1, 2, 16, 16, 3, 16, 5, 4, 16, 16, 7, 6, 16], #[11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005]),
  ([0, 16, 16, 1, 16, 3, 2, 16, 4, 16, 16, 5, 16, 7, 6, 16], #[9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385]),
  ([0, 16, 16, 1, 16, 3, 2, 16, 16, 5, 4, 16, 6, 16, 16, 7], #[24242317538150822, 20864620220959151, 25931167673141671, 20301668923263402, 24246749944383782, 20869052627192111, 25935600079374631, 20306101329496362, 24273344381913638, 20895647064721967, 25962194516904487, 20332695767026218, 24277776788064038, 20900079470872367, 25966626923054887, 20337128173176618, 24268911975598118, 20891214658406447, 25957762110588967, 20328263360710698, 24291074006713382, 20913376689521711, 25979924141704231, 20350425391825962, 24286641600480422, 20908944283288751, 25975491735471271, 20345992985593002, 24295506413078438, 20917809095886767, 25984356548069287, 20354857798191018, 24273344381913638, 20895647064721967, 25962194516904487, 20332695767026218, 24277776788064038, 20900079470872367, 25966626923054887, 20337128173176618, 24242317538150822, 20864620220959151, 25931167673141671, 20301668923263402, 24246749944383782, 20869052627192111, 25935600079374631, 20306101329496362, 24286641600480422, 20908944283288751, 25975491735471271, 20345992985593002, 24295506413078438, 20917809095886767, 25984356548069287, 20354857798191018, 24268911975598118, 20891214658406447, 25957762110588967, 20328263360710698, 24291074006713382, 20913376689521711, 25979924141704231, 20350425391825962]),
  ([16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7], #[10797346741142024, 10801847866885000, 10792983054353032, 10806211553673992, 10234396521382409, 10238897647125385, 10230032834593417, 10243261333914377, 11360296977678863, 11364798103421839, 11355933290889871, 11369161790210831, 7982595648635408, 7987096774378384, 7978231961846416, 7991460461167376, 9108496088154638, 9112997213897614, 9104132401365646, 9117360900686606, 4604894323786259, 4609395449529235, 4600530636997267, 4613759136318227, 5167844543545874, 5172345669288850, 5163480856756882, 5176709356077842, 8545545878880788, 8550047004623764, 8541182192091796, 8554410691412756, 11360296977678863, 11364798103421839, 11355933290889871, 11369161790210831, 7982595648635408, 7987096774378384, 7978231961846416, 7991460461167376, 10797346741142024, 10801847866885000, 10792983054353032, 10806211553673992, 10234396521382409, 10238897647125385, 10230032834593417, 10243261333914377, 5167844543545874, 5172345669288850, 5163480856756882, 5176709356077842, 8545545878880788, 8550047004623764, 8541182192091796, 8554410691412756, 9108496088154638, 9112997213897614, 9104132401365646, 9117360900686606, 4604894323786259, 4609395449529235, 4600530636997267, 4613759136318227]),
  ([16, 16, 0, 1, 16, 16, 2, 3, 4, 5, 16, 16, 6, 7, 16, 16], #[6421291543036439, 6984344846205848, 5858375678821014, 7547260710421273, 6434485682618903, 6997538985788312, 5871569818403478, 7560454850003737, 6425689589563927, 6988742892733336, 5862773725348502, 7551658756948761, 6430087636091415, 6993140939260824, 5867171771875990, 7556056803476249, 6421291543036439, 6984344846205848, 5858375678821014, 7547260710421273, 6434485682618903, 6997538985788312, 5871569818403478, 7560454850003737, 6425689589563927, 6988742892733336, 5862773725348502, 7551658756948761, 6430087636091415, 6993140939260824, 5867171771875990, 7556056803476249, 6421291543036439, 6984344846205848, 5858375678821014, 7547260710421273, 6434485682618903, 6997538985788312, 5871569818403478, 7560454850003737, 6425689589563927, 6988742892733336, 5862773725348502, 7551658756948761, 6430087636091415, 6993140939260824, 5867171771875990, 7556056803476249, 6421291543036439, 6984344846205848, 5858375678821014, 7547260710421273, 6434485682618903, 6997538985788312, 5871569818403478, 7560454850003737, 6425689589563927, 6988742892733336, 5862773725348502, 7551658756948761, 6430087636091415, 6993140939260824, 5867171771875990, 7556056803476249]),
  ([16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7, 16, 16], #[13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525, 13145901462405643, 13686964532937612, 12578587551662730, 14254278443680525]),
  ([16, 16, 0, 1, 2, 3, 16, 16, 4, 5, 16, 16, 16, 16, 6, 7], #[8492769320550932, 8497270446293908, 8488405633761940, 8501634133082900, 9055719529824782, 9060220655567758, 9051355843035790, 9064584342356750, 4552117765456403, 4556618891199379, 4547754078667411, 4560982577988371, 5115067985216018, 5119569110958994, 5110704298427026, 5123932797747986, 10181619963052553, 10186121088795529, 10177256276263561, 10190484775584521, 11307520419349007, 11312021545091983, 11303156732560015, 11316385231880975, 7929819090305552, 7934320216048528, 7925455403516560, 7938683902837520, 10744570182812168, 10749071308555144, 10740206496023176, 10753434995344136, 4552117765456403, 4556618891199379, 4547754078667411, 4560982577988371, 5115067985216018, 5119569110958994, 5110704298427026, 5123932797747986, 8492769320550932, 8497270446293908, 8488405633761940, 8501634133082900, 9055719529824782, 9060220655567758, 9051355843035790, 9064584342356750, 7929819090305552, 7934320216048528, 7925455403516560, 7938683902837520, 10744570182812168, 10749071308555144, 10740206496023176, 10753434995344136, 10181619963052553, 10186121088795529, 10177256276263561, 10190484775584521, 11307520419349007, 11312021545091983, 11303156732560015, 11316385231880975]),
  ([16, 1, 0, 16, 16, 3, 2, 16, 16, 5, 4, 16, 16, 7, 6, 16], #[22039277942735920, 20913378031698992, 21476327987217456, 20350428076180528, 22034846341809331, 20908946430772403, 21471896386290867, 20345996475253939, 22043710617536433, 20917810706499505, 21480760662017969, 20354860750981041, 22017116448491570, 20891216537454642, 21454166492973106, 20328266581936178, 22025980724086576, 20900080813049648, 21463030768568112, 20337130857531184, 21990522279479731, 20864622368442803, 21427572323961267, 20301672412924339, 21994954148841777, 20869054237804849, 21432004193323313, 20306104282286385, 22021548854807090, 20895648943770162, 21458598899288626, 20332698988251698, 22043710349100976, 20917810438064048, 21480760393582512, 20354860482545584, 22017116716927027, 20891216805890099, 21454166761408563, 20328266850371635, 22039278211171377, 20913378300134449, 21476328255652913, 20350428344615985, 22034846073373874, 20908946162336946, 21471896117855410, 20345996206818482, 21994953880406320, 20869053969369392, 21432003924887856, 20306104013850928, 22021549123242547, 20895649212205619, 21458599167724083, 20332699256687155, 22025980992522033, 20900081081485105, 21463031037003569, 20337131125966641, 21990522011044274, 20864622100007346, 21427572055525810, 20301672144488882]),
  ([16, 1, 0, 16, 16, 3, 2, 16, 4, 16, 16, 5, 6, 16, 16, 7], #[567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905]),
  ([16, 1, 0, 16, 2, 16, 16, 3, 16, 5, 4, 16, 6, 16, 16, 7], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 1, 0, 16, 2, 16, 16, 3, 4, 16, 16, 5, 16, 7, 6, 16], #[24273344650349095, 20895645722544682, 25962194248469030, 20332697109203503, 24277777056499495, 20900078128695082, 25966626654619430, 20337129515353903, 24242317806586279, 20864618878781866, 25931167404706214, 20301670265440687, 24246750212819239, 20869051285014826, 25935599810939174, 20306102671673647, 24286641868915879, 20908942941111466, 25975491467035814, 20345994327770287, 24295506681513895, 20917807753709482, 25984356279633830, 20354859140368303, 24268912244033575, 20891213316229162, 25957761842153510, 20328264702887983, 24291074275148839, 20913375347344426, 25979923873268774, 20350426734003247, 24242317806586279, 20864618878781866, 25931167404706214, 20301670265440687, 24246750212819239, 20869051285014826, 25935599810939174, 20306102671673647, 24273344650349095, 20895645722544682, 25962194248469030, 20332697109203503, 24277777056499495, 20900078128695082, 25966626654619430, 20337129515353903, 24268912244033575, 20891213316229162, 25957761842153510, 20328264702887983, 24291074275148839, 20913375347344426, 25979923873268774, 20350426734003247, 24286641868915879, 20908942941111466, 25975491467035814, 20345994327770287, 24295506681513895, 20917807753709482, 25984356279633830, 20354859140368303]),
]

private theorem charts13_eq : charts13.map Prod.fst = shapes ([0, 2, 3] : List (Fin 4)) := by
  decide +kernel

private theorem charts13_valid : charts13.all (fun (s, w) =>
    (List.range 64).all (checkChart 3 s w)) = true := by
  decide +kernel

private def charts14 : List (List ℕ × Array ℕ) := [
  ([0, 16, 1, 16, 2, 16, 3, 16, 4, 16, 5, 16, 6, 16, 7, 16], #[18103054218020764, 19791904889882527, 18666004441974685, 19228954665928606, 18076459780540444, 19765310452402207, 18639410004494365, 19202360228448286, 18098621811655708, 19787472483517471, 18661572035609629, 19224522259563550, 18094189405422748, 19783040077284511, 18657139629376669, 19220089853330590, 18054297749326108, 19743148421187871, 18617247973280029, 19180198197233950, 18080892186855964, 19769742858717727, 18643842410809885, 19206792634763806, 18085324593006364, 19774175264868127, 18648274816960285, 19211225040914206, 18049865343093148, 19738716014954911, 18612815567047069, 19175765791000990, 18098621811655708, 19787472483517471, 18661572035609629, 19224522259563550, 18094189405422748, 19783040077284511, 18657139629376669, 19220089853330590, 18103054218020764, 19791904889882527, 18666004441974685, 19228954665928606, 18076459780540444, 19765310452402207, 18639410004494365, 19202360228448286, 18085324593006364, 19774175264868127, 18648274816960285, 19211225040914206, 18049865343093148, 19738716014954911, 18612815567047069, 19175765791000990, 18054297749326108, 19743148421187871, 18617247973280029, 19180198197233950, 18080892186855964, 19769742858717727, 18643842410809885, 19206792634763806]),
  ([0, 16, 1, 16, 2, 16, 3, 16, 16, 4, 16, 5, 16, 6, 16, 7], #[15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435, 15319331015937435]),
  ([0, 16, 1, 16, 16, 2, 16, 3, 4, 16, 5, 16, 16, 6, 16, 7], #[14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530, 14751948385717530]),
  ([0, 16, 1, 16, 16, 2, 16, 3, 16, 4, 16, 5, 6, 16, 7, 16], #[18103054218020764, 19791904889882527, 18666004441974685, 19228954665928606, 18076459780540444, 19765310452402207, 18639410004494365, 19202360228448286, 18098621811655708, 19787472483517471, 18661572035609629, 19224522259563550, 18094189405422748, 19783040077284511, 18657139629376669, 19220089853330590, 18054297749326108, 19743148421187871, 18617247973280029, 19180198197233950, 18080892186855964, 19769742858717727, 18643842410809885, 19206792634763806, 18085324593006364, 19774175264868127, 18648274816960285, 19211225040914206, 18049865343093148, 19738716014954911, 18612815567047069, 19175765791000990, 18098621811655708, 19787472483517471, 18661572035609629, 19224522259563550, 18094189405422748, 19783040077284511, 18657139629376669, 19220089853330590, 18103054218020764, 19791904889882527, 18666004441974685, 19228954665928606, 18076459780540444, 19765310452402207, 18639410004494365, 19202360228448286, 18085324593006364, 19774175264868127, 18648274816960285, 19211225040914206, 18049865343093148, 19738716014954911, 18612815567047069, 19175765791000990, 18054297749326108, 19743148421187871, 18617247973280029, 19180198197233950, 18080892186855964, 19769742858717727, 18643842410809885, 19206792634763806]),
  ([0, 16, 16, 1, 2, 16, 16, 3, 4, 16, 16, 5, 6, 16, 16, 7], #[21480760393582512, 20917810438064048, 22043710349100976, 20354860482545584, 21454166761408563, 20891216805890099, 22017116716927027, 20328266850371635, 21476328255652913, 20913378300134449, 22039278211171377, 20350428344615985, 21471896117855410, 20908946162336946, 22034846073373874, 20345996206818482, 21432003924887856, 20869053969369392, 21994953880406320, 20306104013850928, 21458599167724083, 20895649212205619, 22021549123242547, 20332699256687155, 21463031037003569, 20900081081485105, 22025980992522033, 20337131125966641, 21427572055525810, 20864622100007346, 21990522011044274, 20301672144488882, 21476327987217456, 20913378031698992, 22039277942735920, 20350428076180528, 21471896386290867, 20908946430772403, 22034846341809331, 20345996475253939, 21480760662017969, 20917810706499505, 22043710617536433, 20354860750981041, 21454166492973106, 20891216537454642, 22017116448491570, 20328266581936178, 21463030768568112, 20900080813049648, 22025980724086576, 20337130857531184, 21427572323961267, 20864622368442803, 21990522279479731, 20301672412924339, 21432004193323313, 20869054237804849, 21994954148841777, 20306104282286385, 21458598899288626, 20895648943770162, 22021548854807090, 20332698988251698]),
  ([0, 16, 16, 1, 2, 16, 16, 3, 16, 4, 5, 16, 16, 6, 7, 16], #[11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005, 11915035234618005]),
  ([0, 16, 16, 1, 16, 2, 3, 16, 4, 16, 16, 5, 16, 6, 7, 16], #[9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385, 9645504713738385]),
  ([0, 16, 16, 1, 16, 2, 3, 16, 16, 4, 5, 16, 6, 16, 16, 7], #[24295506413078438, 26547305966716837, 25984356548069287, 23732555920689060, 24268911975598118, 26520711529236517, 25957762110588967, 23705961483208740, 24291074006713382, 26542873560351781, 25979924141704231, 23728123514324004, 24286641600480422, 26538441154118821, 25975491735471271, 23723691108091044, 24246749944383782, 26498549498022181, 25935600079374631, 23683799451994404, 24273344381913638, 26525143935552037, 25962194516904487, 23710393889524260, 24277776788064038, 26529576341702437, 25966626923054887, 23714826295674660, 24242317538150822, 26494117091789221, 25931167673141671, 23679367045761444, 24291074006713382, 26542873560351781, 25979924141704231, 23728123514324004, 24286641600480422, 26538441154118821, 25975491735471271, 23723691108091044, 24295506413078438, 26547305966716837, 25984356548069287, 23732555920689060, 24268911975598118, 26520711529236517, 25957762110588967, 23705961483208740, 24277776788064038, 26529576341702437, 25966626923054887, 23714826295674660, 24242317538150822, 26494117091789221, 25931167673141671, 23679367045761444, 24246749944383782, 26498549498022181, 25935600079374631, 23683799451994404, 24273344381913638, 26525143935552037, 25962194516904487, 23710393889524260]),
  ([16, 0, 16, 1, 16, 2, 16, 3, 16, 4, 16, 5, 16, 6, 16, 7], #[18103054218020764, 19791904889882527, 18666004441974685, 19228954665928606, 18076459780540444, 19765310452402207, 18639410004494365, 19202360228448286, 18098621811655708, 19787472483517471, 18661572035609629, 19224522259563550, 18094189405422748, 19783040077284511, 18657139629376669, 19220089853330590, 18054297749326108, 19743148421187871, 18617247973280029, 19180198197233950, 18080892186855964, 19769742858717727, 18643842410809885, 19206792634763806, 18085324593006364, 19774175264868127, 18648274816960285, 19211225040914206, 18049865343093148, 19738716014954911, 18612815567047069, 19175765791000990, 18098621811655708, 19787472483517471, 18661572035609629, 19224522259563550, 18094189405422748, 19783040077284511, 18657139629376669, 19220089853330590, 18103054218020764, 19791904889882527, 18666004441974685, 19228954665928606, 18076459780540444, 19765310452402207, 18639410004494365, 19202360228448286, 18085324593006364, 19774175264868127, 18648274816960285, 19211225040914206, 18049865343093148, 19738716014954911, 18612815567047069, 19175765791000990, 18054297749326108, 19743148421187871, 18617247973280029, 19180198197233950, 18080892186855964, 19769742858717727, 18643842410809885, 19206792634763806]),
  ([16, 0, 16, 1, 16, 2, 16, 3, 4, 16, 5, 16, 6, 16, 7, 16], #[1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715, 1702147890659715]),
  ([16, 0, 16, 1, 2, 16, 3, 16, 16, 4, 16, 5, 6, 16, 7, 16], #[1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810, 1134765260439810]),
  ([16, 0, 16, 1, 2, 16, 3, 16, 4, 16, 5, 16, 16, 6, 16, 7], #[18103054218020764, 19791904889882527, 18666004441974685, 19228954665928606, 18076459780540444, 19765310452402207, 18639410004494365, 19202360228448286, 18098621811655708, 19787472483517471, 18661572035609629, 19224522259563550, 18094189405422748, 19783040077284511, 18657139629376669, 19220089853330590, 18054297749326108, 19743148421187871, 18617247973280029, 19180198197233950, 18080892186855964, 19769742858717727, 18643842410809885, 19206792634763806, 18085324593006364, 19774175264868127, 18648274816960285, 19211225040914206, 18049865343093148, 19738716014954911, 18612815567047069, 19175765791000990, 18098621811655708, 19787472483517471, 18661572035609629, 19224522259563550, 18094189405422748, 19783040077284511, 18657139629376669, 19220089853330590, 18103054218020764, 19791904889882527, 18666004441974685, 19228954665928606, 18076459780540444, 19765310452402207, 18639410004494365, 19202360228448286, 18085324593006364, 19774175264868127, 18648274816960285, 19211225040914206, 18049865343093148, 19738716014954911, 18612815567047069, 19175765791000990, 18054297749326108, 19743148421187871, 18617247973280029, 19180198197233950, 18080892186855964, 19769742858717727, 18643842410809885, 19206792634763806]),
  ([16, 0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7, 16], #[22043710349100976, 20354860482545584, 21480760393582512, 20917810438064048, 22017116716927027, 20328266850371635, 21454166761408563, 20891216805890099, 22039278211171377, 20350428344615985, 21476328255652913, 20913378300134449, 22034846073373874, 20345996206818482, 21471896117855410, 20908946162336946, 21994953880406320, 20306104013850928, 21432003924887856, 20869053969369392, 22021549123242547, 20332699256687155, 21458599167724083, 20895649212205619, 22025980992522033, 20337131125966641, 21463031037003569, 20900081081485105, 21990522011044274, 20301672144488882, 21427572055525810, 20864622100007346, 22039277942735920, 20350428076180528, 21476327987217456, 20913378031698992, 22034846341809331, 20345996475253939, 21471896386290867, 20908946430772403, 22043710617536433, 20354860750981041, 21480760662017969, 20917810706499505, 22017116448491570, 20328266581936178, 21454166492973106, 20891216537454642, 22025980724086576, 20337130857531184, 21463030768568112, 20900080813049648, 21990522279479731, 20301672412924339, 21427572323961267, 20864622368442803, 21994954148841777, 20306104282286385, 21432004193323313, 20869054237804849, 22021548854807090, 20332698988251698, 21458598899288626, 20895648943770162]),
  ([16, 0, 1, 16, 16, 2, 3, 16, 4, 16, 16, 5, 6, 16, 16, 7], #[567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905, 567382630219905]),
  ([16, 0, 1, 16, 2, 16, 16, 3, 16, 4, 5, 16, 6, 16, 16, 7], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([16, 0, 1, 16, 2, 16, 16, 3, 4, 16, 16, 5, 16, 6, 7, 16], #[24295506681513895, 26547305698281380, 25984356279633830, 23732556189124517, 24268912244033575, 26520711260801060, 25957761842153510, 23705961751644197, 24291074275148839, 26542873291916324, 25979923873268774, 23728123782759461, 24286641868915879, 26538440885683364, 25975491467035814, 23723691376526501, 24246750212819239, 26498549229586724, 25935599810939174, 23683799720429861, 24273344650349095, 26525143667116580, 25962194248469030, 23710394157959717, 24277777056499495, 26529576073266980, 25966626654619430, 23714826564110117, 24242317806586279, 26494116823353764, 25931167404706214, 23679367314196901, 24291074275148839, 26542873291916324, 25979923873268774, 23728123782759461, 24286641868915879, 26538440885683364, 25975491467035814, 23723691376526501, 24295506681513895, 26547305698281380, 25984356279633830, 23732556189124517, 24268912244033575, 26520711260801060, 25957761842153510, 23705961751644197, 24277777056499495, 26529576073266980, 25966626654619430, 23714826564110117, 24242317806586279, 26494116823353764, 25931167404706214, 23679367314196901, 24246750212819239, 26498549229586724, 25935599810939174, 23683799720429861, 24273344650349095, 26525143667116580, 25962194248469030, 23710394157959717]),
]

private theorem charts14_eq : charts14.map Prod.fst = shapes ([1, 2, 3] : List (Fin 4)) := by
  decide +kernel

private theorem charts14_valid : charts14.all (fun (s, w) =>
    (List.range 64).all (checkChart 3 s w)) = true := by
  decide +kernel

private def chartRange (dim : ℕ) (indices : List ℕ) (charts : List (List ℕ × Array ℕ)) : Bool :=
  charts.all fun pair => indices.all (checkChart dim pair.1 pair.2)

private theorem chartRange_append (dim start count : ℕ) (charts : List (List ℕ × Array ℕ))
    (hp : chartRange dim (List.range start) charts = true)
    (hn : chartRange dim (List.range' start count) charts = true) :
    chartRange dim (List.range (start + count)) charts = true := by
  apply List.all_eq_true.mpr
  intro pair hm
  exact all_range_append (checkChart dim pair.1 pair.2) start count
    (List.all_eq_true.mp hp pair hm) (List.all_eq_true.mp hn pair hm)

private def charts15 : List (List ℕ × Array ℕ) := [
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], #[251278130274001529279329735717362662964729210164419156313727278026156182180912152872440995696821659225082457212913815861650781592688668, 234243887424462411700742867790226487532419310569003046291150855540323979888660284415764604326970494492207277525258105481081017551935516, 256956904391274014417957677942814967049002721863425135567539426813018565704028572145097242640019080901039532245094117803081466441193500, 228565113307189926562134164825612266689949704309321943205198792715311965286030513416691132249345981200947269708499230837424355968915484, 251411226542375072887149966803752246801829556079871709880095735213809770771347800985511219374529872329467410138575909838694616706127903, 234376983692835955308582338137454154611321496369300472856487922485899890290127274613466425610893470934873652247087992914401682018916383, 257090000659647558025787528659623592507000339389866510568811682093405374003693448120590209429009786347020402236608098439110388523030559, 228698209575563470169964015542420892147950454797094920646071728865167547209307086550573557248290165030939246854660241895763617534547999, 251322495696792710481936479412825857577096861271586576883246904958867766379072750869979034388858001679802499423060434734050142872213533, 234288252847253592903378470376946807007489185762976000389282708508702995136911539004062505287095064649411272207502858620426429569030173, 257001269814065195620574041268697203282268687544001260828839021282655835213036856356875581402698241401265561003003728390527614179170333, 228609478729981107764721669260237378060513445903092534937886161149281803744948141037709608743936913998689345994310707157924452969322525, 251366861119583891684543223108289052189460862010284406053699938836905720971568744636155623723133204170837298446518185910233555936548894, 234332618270044774105985214072410001619856319463005431999336423256209723353019229928628552831323745524457178385607640218920182117160990, 257045635236856376823171165333741356273735416671710268564388257067960570096303622260629427625690951550704442960609592907725940275107870, 228653844152772288967338032586119614293782014915646415672404006692508860439246249026095052573144387486409649748084365131399608418801694, 251278130146087229579157390651018731625772096378094921090467478712649648435273429391659684367840005010363339210685981967947544563620252, 234243887296548112000570522723882556193462196782678811067891056226817446143021560934983292997988840277488159523030271587377780522867100, 256956904263359714717785332876471035710045608077100900344279627499512031958389848664315931311037426686320414242866283909378229412125084, 228565113179275626861961819759268335350992590522997707981938993401805431540391789935909820920364326986228151706271396943721118939847068, 251411226414460773186977621737408315462872442293547474656835935900303237025709077504729908045548218114748292136348075944991379677059487, 234376983564921655608409993071110223272364382582976237633228123172393356544488551132685114281911816720154534244860159020698444989847967, 257090000531733258325615183593279661168043225603542275345551882779898840258054724639808898100028132132301284234380264545407151493962143, 228698209447649170469791670476076960808993341010770685422811929551661013463668363069792245919308510816220128852432408002060380505479583, 251322495568878410781764134346481926238139747485262341659987105645361232633434027389197723059876347465083381420832600840346905843145117, 234288252719339293203206125310602875668532071976651765166022909195196461391272815523281193958113410434692154205275024726723192539961757, 257001269686150895920401696202353271943311573757677025605579221969149301467398132876094270073716587186546443000775894496824377150101917, 228609478602066808064549324193893446721556332116768299714626361835775269999309417556928297414955259783970227992082873264221215940254109, 251366860991669591984370878041945120850503748223960170830440139523399187225930021155374312394151549956118180444290352016530318907480478, 234332618142130474405812869006066070280899205676681196776076623942703189607380506447847241502342091309738060383379806325216945088092574, 257045635108942077122998820267397424934778302885386033341128457754454036350664898779848116296709297335985324958381759014022703246039454, 228653844024857989267165687519775682954824901129322180449144207379002326693607525545313741244162733271690531745856531237696371389733278, 251278130252682484372757804678132013579953490685081017493390604761874369974045895147632136345117073085753700435655078907116350246819996, 234243887403143366794170936750995838147643591089664907470814182276042167681794026690955744975265908352878520747999368526546586206066844, 256956904369954969511385746903584317664227002384086996747202753548736753497162314420288383288314494761710775467835380848547035095324828, 228565113285870881655562233786381617305173984829983804384862119451030153079164255691882272897641395061618512931240493882889924623046812, 251411226521056027980578035764521597417053836600533571059759061949527958564481543260702360022825286190138653361317172884160185360259231, 234376983671516910402010407098223505226545776889962334036151249221618078083261016888657566259188884795544895469829255959867250673047711, 257090000638328513119215597620392943122224619910528371748475008829123561796827190395781350077305200207691645459349361484575957177161887, 228698209554244425263392084503190242763174735317756781825735055600885735002440828825764697896585578891610490077401504941229186188679327, 251322495675473665575364548373595208192321141792248438062910231694585954172206493145170175037153415540473742645801697779515711526344861, 234288252825934547996806539337716157622713466283637861568946035244421182930045281279253645935390478510082515430244121665891998223161501, 257001269792746150714002110229466553897492968064663122008502348018374023006170598632066722050993655261936804225744991435993182833301661, 228609478708662062858149738221006728675737726423754396117549487884999991538081883312900749392232327859360589217051970203390021623453853, 251366861098264846777971292069058402804685142530946267233363265572623908764702486911346764371428618031508541669259448955699124590680222, 234332618248725729199413283033179352235080599983667293178999749991927911146152972203819693479619159385128421608348903264385750771292318, 257045635215537331916599234294510706888959697192372129744051583803678757889437364535820568273986365411375686183350855953191508929239198, 228653844131453244060766101546888964909006295436308276852067333428227048232379991301286193221439801347080892970825628176865177072933022, 251278130231363439466185873638901364195177771205742878673053931497592557767185963564415971382619795561730431997507315936736931018250524, 234243887381824321887599005711765188762867871610326768650477509011760355474934095107739580012768630828855252309851605556167166977497372, 256956904348635924604813815864353668279451282904748857926866080284454941290302382837072218325817217237687507029687617878167615866755356, 228565113264551836748990302747150967920398265350645665564525446186748340872304324108666107935144117537595244493092730912510505394477340, 251411226499736983074006104725290948032278117121195432239422388685246146357621611677486195060328008666115384923169409913780766131689759, 234376983650197865495438476058992855841770057410624195215814575957336265876401085305441401296691607271521627031681492989487831444478239, 257090000617009468212643666581162293737448900431190232928138335564841749589967258812565185114807922683668377021201598514196537948592415, 228698209532925380356820153463959593378399015838418643005398382336603922795580897242548532934088301367587221639253741970849766960109855, 251322495654154620668792617334364558807545422312910299242573558430304141965346561561954010074656138016450474207653934809136292297775389, 234288252804615503090234608298485508237937746804299722748609361980139370723185349696037480972893200986059246992096358695512578994592029, 257001269771427105807430179190235904512717248585324983188165674754092210799310667048850557088496377737913535787597228465613763604732189, 228609478687343017951577807181776079290962006944416257297212814620718179331221951729684584429735050335337320778904207233010602394884381, 251366861076945801871399361029827753419909423051608128413026592308342096557842555328130599408931340507485273231111685985319705362110750, 234332618227406684292841351993948702850304880504329154358663076727646098939293040620603528517121881861105153170201140294006331542722846, 257045635194218287010027303255280057504183977713033990923714910539396945682577432952604403311489087887352417745203092982812089700669726, 228653844110134199154194170507658315524230575956970138031730660163945236025520059718070028258942523823057624532677865206485757844363550, 251278130039491924350989045238972057954419373887283154185478086450398826055704252124511232330751753496804566462388825655112747985213468, 234243887189952806772402177311835882522109474291867044162901663964566623763452383667834840960900588763929386774733115274542983944460316, 256956904156764409489616987464424362038692885586289133439290235237261209578820671397167479273949175172761641494569127596543432833718300, 228565113072680321633793474347221661679639868032185941076949601139554609160822612668761368883276075472669378957974240630886322361440284, 251411226307865467958809276325361641791519719802735707751846543638052414646139900237581456008459966601189519388050919632156583098652703, 234376983458326350380241647659063549601011660092164470728238730910142534164919373865536662244823565206595761496563002707863648411441183, 257090000425137953097446838181232987496690503112730508440562490517648017878485547372660446062939880618742511486083108232572354915555359, 228698209341053865241623325064030287137640618519958918517822537289410191084099185802643793882220259302661356104135251689225583927072799, 251322495462283105553595788934435252566787024994450574754997713383110410253864850122049271022788095951524608672535444527512109264738333, 234288252612743987975037779898556201997179349485839998261033516932945639011703638256132741921025158921133381456977868413888395961554973, 257001269579555590692233350790306598271958851266865258700589829706898479087828955608945818036628335672987670252478738183989580571695133, 228609478495471502836380978781846773050203609625956532809636969573524447619740240289779845377867008270411455243785716951386419361847325, 251366860885074286756202532629898447179151025733148403925450747261148364846360843888225860357063298442559407695993195703695522329073694, 234332618035535169177644523594019396609546483185869429871087231680452367227811329180698789465253839796179287635082650012382148509685790, 257045635002346771894830474855350751263425580394574266436139065492203213971095721512699664259621045822426552210084602701187906667632670, 228653843918262684038997342107729009283472178638510413544154815116751504314038348278165289207074481758131758997559374924861574811326494, 251278130167406284572642907967236059353982081494198194011217405219536680810295708194367579177172990814290396914577069455533792726948252, 234243887317867166994056040040099883921672181898782083988640982733704478518043839737691187807321826081415217226921359074964028686195100, 256956904284678769711270850192688363438255593193204173265029554006399064333412127467023826120370412490247471946757371396964477575453084, 228565113200594681855447337075485663079202575639100980902688919908692463915414068738617715729697312790155209410162484431307367103175068, 251411226435779828180463139053625643191082427409650747577585862407190269400731356307437802854881203918675349840239163432577627840387487, 234376983586240710601895510387327551000574367699079510553978049679280388919510829935393009091244802524081591948751246508284693153175967, 257090000553052313319100700909496988896253210719645548266301809286785872633077003442516792909361117936228341938271352032993399657290143, 228698209468968225463277187792294288537203326126873958343561856058548045838690641872500140728641496620147186556323495489646628668807583, 251322495590197465775249651662699253966349732601365614580737032152248265008456306191905617869209333269010439124723688327933154006473117, 234288252740658348196691642626820203396742057092755038086772835702083493766295094325989088767446396238619211909166112214309440703289757, 257001269707469950913887213518570599671521558873780298526329148476036333842420411678802164883049572990473500704666981984410625313429917, 228609478623385863058034841510110774449766317232871572635376288342662302374331696359636192224288245587897285695973960751807464103582109, 251366861012988646977856395358162448578713733340063443751190066030286219600952299958082207203484535760045238148181439504116567070808478, 234332618163449529399298386322283398009109190792784469696826550449590221982402785250555136311675077113665118087270893812803193251420574, 257045635130261132116484337583614752662988288001489306261878384261341068725687177582556011106042283139912382662272846501608951409367454, 228653844046177044260651204835993010683034886245425453369894133885889359068629804348021636053495719075617589449747618725282619553061278, 251278130188725319392301252729480030395323535336771198731140825241213272848993292558092014292834560058409876086981507908706383020759196, 234243887339186201813714384802343854963013635741355088708564402755381070556741424101415622922983395325534696399325797528136618980006044, 256956904305997804530929194954932334479597047035777177984952974028075656372109711830748261236031981734366951119161809850137067869264028, 228565113221913716675105681837729634120544029481673985622612339930369055954111653102342150845358882034274688582566922884479957396986012, 251411226457098863000121483815869614232423881252223752297509282428866861439428940671162237970542773162794829012643601885750218134198431, 234376983607559745421553855149571522041915821541652515273901469700956980958208414299117444206906371768201071121155684961457283446986911, 257090000574371348138759045671740959937594664562218552986225229308462464671774587806241228025022687180347821110675790486165989951101087, 228698209490287260282935532554538259578544779969446963063485276080224637877388226236224575844303065864266665728727933942819218962618527, 251322495611516500594907996424943225007691186443938619300660452173924857047153890555630052984870902513129918297128126781105744300284061, 234288252761977383016349987389064174438083510935328042806696255723760085804992678689713523883107965482738691081570550667482030997100701, 257001269728788985733545558280814570712863012716353303246252568497712925881117996042526599998711142234592979877071420437583215607240861, 228609478644704897877693186272354745491107771075444577355299708364338894413029280723360627339949814832016764868378399204980054397393053, 251366861034307681797514740120406419620055187182636448471113486051962811639649884321806642319146105004164717320585877957289157364619422, 234332618184768564218956731084527369050450644635357474416749970471266814021100369614279571427336646357784597259675332265975783545231518, 257045635151580166936142682345858723704329741844062310981801804283017660764384761946280446221703852384031861834677284954781541703178398, 228653844067496079080309549598236981724376340087998458089817553907565951107327388711746071169157288319737068622152057178455209846872222, 251278130018172889531330700476728086913077920044710149465554666428722234017002713922291363221835616368119157078040028461843275118090524, 234243887168633771952743832549591911480768020449294039442978243942890031724750845465614971851984451635243977390384318081273511077337372, 256956904135445374669958642702180390997351431743716128719366815215584617540119133194947610165033038044076232110220330403273959966595356, 228565113051361286814135129584977690638298414189612936357026181117878017122121074466541499774359938343983969573625443437616849494317340, 251411226286546433139150931563117670750178265960162703031923123616375822607438362035361586899543829472504110003702122438887110231529759, 234376983437007315560583302896819578559670206249591466008315310888465942126217835663316793135907428077910352112214205514594175544318239, 257090000403818918277788493418989016455349049270157503720639070495971425839784009170440576954023743490057102101734311039302882048432415, 228698209319734830421964980301786316096299164677385913797899117267733599045397647600423924773304122173975946719786454495956111059949855, 251322495440964070733937444172191281525445571151877570035074293361433818215163311919829401913871958822839199288186647334242636397615389, 234288252591424953155379435136312230955837895643266993541110096911269046973002100053912872812109021792447972072629071220618923094432029, 257001269558236555872575006028062627230617397424292253980666409685221887049127417406725948927712198544302260868129940990720107704572189, 228609478474152468016722634019602802008862155783383528089713549551847855581038702087559976268950871141726045859436919758116946494724381, 251366860863755251936544187867654476137809571890575399205527327239471772807659305686005991248147161313873998311644398510426049461950750, 234332618014216134357986178831775425568205029343296425151163811658775775189109790978478920356337702667493878250733852819112675642562846, 257045634981027737075172130093106780222084126552001261716215645470526621932394183310479795150704908693741142825735805507918433800509726, 228653843896943649219338997345485038242130724795937408824231395095074912275336810075945420098158344629446349613210577731592101944203550, 251278130252682474285844218401145335236519225048315883392977351519269149805887501766635840491535932690415841381856113130006403885373468, 234243887403143356707257350474009159804209325452899773370400929033436947513635633309959449121684767957540661694200402749436639844620316, 256956904369954959424472160626597639320792736747321862646789500306131533329003921039292087434733354366372916414036415071437088733878300, 228565113285870871568648647509394938961739719193218670284448866208424932911005862310885977044060254666280653877441528105779978261600284, 251411226521056017893664449487534919073619570963768436959345808706922738396323149879706064169244145794800794307518207107050238998812703, 234376983671516900315096820821236826883111511253197199935737995979012857915102623507661270405607744400207036416030290182757304311601183, 257090000638328503032302011343406264778790354273763237648061755586518341628668797014785054223724059812353786405550395707466010815715359, 228698209554244415176478498226203564419740469680991647725321802358280514834282435444768402043004438496272631023602539164119239827232799, 251322495675473655488450962096608529848886876155483303962496978451980734004048099764173879183572275145135883592002732002405765164898333, 234288252825934537909892953060729479279279200646872727468532782001815962761886887898257350081809338114744656376445155888782051861714973, 257001269792746140627088523952479875554058702427897987908089094775768802838012205251070426197412514866598945171946025658883236471855133, 228609478708662052771236151944020050332303460786989262017136234642394771369923489931904453538651187464022730163253004426280075262007325, 251366861098264836691057705792071724461250876894181133132950012330018688596544093530350468517847477636170682615460483178589178229233694, 234332618248725719112499696756192673891646334346902159078586496749322690977994578822823397626038018989790562554549937487275804409845790, 257045635215537321829685648017524028545525431555606995643638330561073537721278971154824272420405225016037827129551890176081562567792670, 228653844131453233973852515269902286565572029799543142751654080185621828064221597920289897367858660951743033917026662399755230711486494, 251278130231363449553099459915888042538612036842508012773467184740197777935344356945412267236200935957068291051306281713846877379697052, 234243887381824331974512591988751867106302137247091902750890762254365575643092488488735875866349771224193111363650571333277113338943900, 256956904348635934691727402141340346622885548541513992027279333527060161458460776218068514179398357633025366083486583655277562228201884, 228565113264551846835903889024137646263832530987410799664938699429353561040462717489662403788725257932933103546891696689620451755923868, 251411226499736993160919691002277626375712382757960566339835641927851366525780005058482490913909149061453243976968375690890712493136287, 234376983650197875582352062335979534185204323047389329316227829199941486044559478686437697150272747666859486085480458766597777805924767, 257090000617009478299557252858148972080883166067955367028551588807446969758125652193561480968389063079006236075000564291306484310038943, 228698209532925390443733739740946271721833281475183777105811635579209142963739290623544828787669441762925080693052707747959713321556383, 251322495654154630755706203611351237150979687949675433342986811672909362133504954942950305928237278411788333261452900586246238659221917, 234288252804615513177148194575472186581372012441064856849022615222744590891343743077033776826474341381397106045895324472622525356038557, 257001269771427115894343765467222582856151514222090117288578927996697430967469060429846852942077518133251394841396194242723709966178717, 228609478687343028038491393458762757634396272581181391397626067863323399499380345110680880283316190730675179832703173010120548756330909, 251366861076945811958312947306814431763343688688373262513439845550947316726000948709126895262512480902823132284910651762429651723557278, 234332618227406694379754938270935381193739146141094288459076329970251319107451434001599824370703022256443012224000106071116277904169374, 257045635194218297096940889532266735847618243349799125024128163782002165850735826333600699165070228282690276799002058759922036062116254, 228653844110134209241107756784644993867664841593735272132143913406550456193678453099066324112523664218395483586476830983595704205810078, 251278130274001539366243321994349341308163475801184290414140531268761402349070546253437291550402799620420316266712781638760727954135196, 234243887424462421787656454067213165875853576205768180391564108782929200056818677796760900180551634887545136579057071258190963913382044, 256956904391274024504871264219801645392436987500190269667952680055623785872186965526093538493600221296377391298893083580191412802640028, 228565113307189936649047751102598945033383969946087077305612045957917185454188906797687428102927121596285128762298196614534302330362012, 251411226542375082974063553080738925145263821716636843980508988456414990939506194366507515228111012724805269192374875615804563067574431, 234376983692835965395495924414440832954755762006065606956901175728505110458285667994462721464474611330211511300886958691511628380362911, 257090000659647568112701114936610270850434605026631644669224935336010594171851841501586505282590926742358261290407064216220334884477087, 228698209575563480256877601819407570491384720433860054746484982107772767377465479931569853101871305426277105908459207672873563895994527, 251322495696792720568850065689812535920531126908351710983660158201472986547231144250975330242439142075140358476859400511160089233660061, 234288252847253602990292056653933485350923451399741134489695961751308215305069932385058801140676205044749131261301824397536375930476701, 257001269814065205707487627545683881625702953180766394929252274525261055381195249737871877256279381796603420056802694167637560540616861, 228609478729981117851635255537224056403947711539857669038299414391887023913106534418705904597518054394027205048109672935034399330769053, 251366861119583901771456809385275730532895127647049540154113192079510941139727138017151919576714344566175157500317151687343502297995422, 234332618270044784192898800349396679963290585099770566099749676498814943521177623309624848684904885919795037439406605996030128478607518, 257045635236856386910084751610728034617169682308475402664801510310565790264462015641625723479272091946042302014408558684835886636554398, 228653844152772299054251618863106292637216280552411549772817259935114080607404642407091348426725527881747508801883330908509554780248222, 251278130146087219492243804374032053282337830741329786990054225470044428267115036010663388514258864615025480156887016190837598202173724, 234243887296548101913656936446895877850027931145913676967477802984212225974863167553986997144407699882150300469231305810267834161420572, 256956904263359704630871746599484357366611342440335766243866374256906811790231455283319635457456286290982555189067318132268283050678556, 228565113179275616775048233482281657007558324886232573881525740159200211372233396554913525066783186590890292652472431166611172578400540, 251411226414460763100064035460421637119438176656782340556422682657698016857550684123733612191967077719410433082549110167881433315612959, 234376983564921645521496406794123544928930116946211103532814869929788136376330157751688818428330676324816675191061193243588498628401439, 257090000531733248238701597316292982824608959966777141245138629537293620089896331258812602246446991736963425180581298768297205132515615, 228698209447649160382878084199090282465559075374005551322398676309055793295509969688795950065727370420882269798633442224950434144033055, 251322495568878400694850548069495247894705481848497207559573852402756012465275634008201427206295207069745522367033635063236959481698589, 234288252719339283116292539033616197325097806339886631065609655952591241223114422142284898104532270039354295151476058949613246178515229, 257001269686150885833488109925366593599877308120911891505165968726544081299239739495097974220135446791208583946976928719714430788655389, 228609478602066797977635737916906768378122066480003165614213108593170049831151024175932001561374119388632368938283907487111269578807581, 251366860991669581897457291764958442507069482587195036730026886280793967057771627774378016540570409560780321390491386239420372546033950, 234332618142130464318899282729079391937464940039916062675663370700097969439222113066850945648760950914400201329580840548106998726646046, 257045635108942067036085233990410746591344037248620899240715204511848816182506505398851820443128156940647465904582793236912756884592926, 228653844024857979180252101242789004611390635492557046348730954136397106525449132164317445390581592876352672692057565460586425028286750, 251278130188725309305387666452493352051889269700006064630727571998608052680834899177095718439253419663072017033182542131596436659312668, 234243887339186191726800798525357176619579370104589954608151149512775850388583030720419327069402254930196837345526831751026672618559516, 256956904305997794444015608677945656136162781399012043884539720785470436203951318449751965382450841339029092065362844073027121507817500, 228565113221913706588192095560742955777109763844908851522199086687763835785953259721345854991777741638936829528767957107370011035539484, 251411226457098852913207897538882935888989615615458618197096029186261641271270547290165942116961632767456969958844636108640271772751903, 234376983607559735334640268872584843698481555904887381173488216458351760790050020918121148353325231372863212067356719184347337085540383, 257090000574371338051845459394754281594160398925453418885811976065857244503616194425244932171441546785009962056876824709056043589654559, 228698209490287250196021946277551581235110514332681828963072022837619417709229832855228279990721925468928806674928968165709272601171999, 251322495611516490507994410147956546664256920807173485200247198931319636878995497174633757131289762117792059243329161003995797938837533, 234288252761977372929436401112077496094649245298562908706283002481154865636834285308717228029526825087400832027771584890372084635654173, 257001269728788975646631972003827892369428747079588169145839315255107705712959602661530304145130001839255120823272454660473269245794333, 228609478644704887790779599995368067147673505438679443254886455121733674244870887342364331486368674436678905814579433427870108035946525, 251366861034307671710601153843419741276620921545871314370700232809357591471491490940810346465564964608826858266786912180179211003172894, 234332618184768554132043144807540690707016378998592340316336717228661593852941976233283275573755505962446738205876366488865837183784990, 257045635151580156849229096068872045360895476207297176881388551040412440596226368565284150368122711988694002780878319177671595341731870, 228653844067496068993395963321250303380942074451233323989404300664960730939168995330749775315576147924399209568353091401345263485425694, 251278130018172899618244286753714765256512185681475283565967919671327454185161107303287659075416756763457016131838994238953221479537052, 234243887168633782039657418826578589824202286086059173543391497185495251892909238846611267705565592030581836444183283858383457438783900, 256956904135445384756872228979167069340785697380481262819780068458189837708277526575943906018614178439414091164019296180383906328041884, 228565113051361296901048715861964368981732679826378070457439434360483237290279467847537795627941078739321828627424409214726795855763868, 251411226286546443226064517840104349093612531596927837132336376858981042775596755416357882753124969867841969057501088215997056592976287, 234376983437007325647496889173806256903104471886356600108728564131071162294376229044313088989488568473248211166013171291704121905764767, 257090000403818928364702079695975694798783314906922637821052323738576646007942402551436872807604883885394961155533276816412828409878943, 228698209319734840508878566578772994439733430314151047898312370510338819213556040981420220626885262569313805773585420273066057421396383, 251322495440964080820851030449177959868879836788642704135487546604039038383321705300825697767453099218177058341985613111352582759061917, 234288252591424963242293021413298909299272161280032127641523350153874267141160493434909168665690162187785831126428036997728869455878557, 257001269558236565959488592305049305574051663061057388081079662927827107217285810787722244781293338939640119921928906767830054066018717, 228609478474152478103636220296589480352296421420148662190126802794453075749197095468556272122532011537063904913235885535226892856170909, 251366860863755262023457774144641154481243837527340533305940580482076992975817699067002287101728301709211857365443364287535995823397278, 234332618014216144444899765108762103911639294980061559251577064901380995357268184359475216209918843062831737304532818596222622004009374, 257045634981027747162085716370093458565518392188766395816628898713131842100552576691476091004286049089079001879534771285028380161956254, 228653843896943659306252583622471716585564990432702542924644648337680132443495203456941715951739485024784208667009543508702048305650078, 251278130039491934437902631515958736297853639524048288285891339693004046223862645505507528184332893892142425516187791432222694346659996, 234243887189952816859315763588822560865543739928632178263314917207171843931610777048831136814481729159267245828532081051652930305906844, 256956904156764419576530573741411040382127151223054267539703488479866429746979064778163775127530315568099500548368093373653379195164828, 228565113072680331720707060624208340023074133668951075177362854382159829328981006049757664736857215868007238011773206407996268722886812, 251411226307865478045722862602348320134953985439500841852259796880657634814298293618577751862041106996527378441849885409266529460099231, 234376983458326360467155233936050227944445925728929604828651984152747754333077767246532958098404705601933620550361968484973594772887711, 257090000425137963184360424458219665840124768749495642540975743760253238046643940753656741916521021014080370539882074009682301277001887, 228698209341053875328536911341016965481074884156724052618235790532015411252257579183640089735801399697999215157934217466335530288519327, 251322495462283115640509375211421930910221290631215708855410966625715630422023243503045566876369236346862467726334410304622055626184861, 234288252612743998061951366175542880340613615122605132361446770175550859179862031637129037774606299316471240510776834190998342323001501, 257001269579555600779146937067293276615393116903630392801003082949503699255987348989942113890209476068325529306277703961099526933141661, 228609478495471512923294565058833451393637875262721666910050222816129667787898633670776141231448148665749314297584682728496365723293853, 251366860885074296843116118906885125522585291369913538025864000503753585014519237269222156210644438837897266749792161480805468690520222, 234332618035535179264558109871006074952980748822634563971500484923057587395969722561695085318834980191517146688881615789492094871132318, 257045635002346781981744061132337429606859846031339400536552318734808434139254114893695960113202186217764411263883568478297853029079198, 228653843918262694125910928384715687626906444275275547644568068359356724482196741659161585060655622153469618051358340701971521172773022, 251278130167406274485729321690249381010547815857433059910804151976931460642137314813371283323591850418952537860778103678423846365501724, 234243887317867156907142453763113205578237916262016949888227729491099258349885446356694891953740685686077358173122393297854082324748572, 256956904284678759624357263915701685094821327556439039164616300763793844165253734086027530266789272094909612892958405619854531214006556, 228565113200594671768533750798498984735768310002335846802275666666087243747255675357621419876116172394817350356363518654197420741728540, 251411226435779818093549552776638964847648161772885613477172609164585049232572962926441507001300063523337490786440197655467681478940959, 234376983586240700514981924110340872657140102062314376453564796436675168751352436554396713237663662128743732894952280731174746791729439, 257090000553052303232187114632510310552818945082880414165888556044180652464918610061520497055779977540890482884472386255883453295843615, 228698209468968215376363601515307610193769060490108824243148602815942825670532248491503844875060356224809327502524529712536682307361055, 251322495590197455688336065385712575622915466964600480480323778909643044840297912810909322015628192873672580070924722550823207645026589, 234288252740658338109778056349833525053307791455989903986359582459478273598136700944992792913865255843281352855367146437199494341843229, 257001269707469940826973627241583921328087293237015164425915895233431113674262018297805869029468432595135641650868016207300678951983389, 228609478623385852971121255233124096106332051596106438534963035100057082206173302978639896370707105192559426642174994974697517742135581, 251366861012988636890942809081175770235279467703298309650776812787680999432793906577085911349903395364707379094382473727006620709361950, 234332618163449519312384800045296719665674925156019335596413297206985001814244391869558840458093936718327259033471928035693246889974046, 257045635130261122029570751306628074319554022364724172161465131018735848557528784201559715252461142744574523608473880724499005047920926, 228653844046177034173737618559006332339600620608660319269480880643284138900471410967025340199914578680279730395948652948172673191614750]),
]

private theorem charts15_eq : charts15.map Prod.fst = shapes ([0, 1, 2, 3] : List (Fin 4)) := by
  decide +kernel

private theorem charts15_part0 : chartRange 4 (List.range' 0 8) charts15 = true := by
  decide +kernel

private theorem charts15_part8 : chartRange 4 (List.range' 8 8) charts15 = true := by
  decide +kernel

private theorem charts15_part16 : chartRange 4 (List.range' 16 8) charts15 = true := by
  decide +kernel

private theorem charts15_part24 : chartRange 4 (List.range' 24 8) charts15 = true := by
  decide +kernel

private theorem charts15_part32 : chartRange 4 (List.range' 32 8) charts15 = true := by
  decide +kernel

private theorem charts15_part40 : chartRange 4 (List.range' 40 8) charts15 = true := by
  decide +kernel

private theorem charts15_part48 : chartRange 4 (List.range' 48 8) charts15 = true := by
  decide +kernel

private theorem charts15_part56 : chartRange 4 (List.range' 56 8) charts15 = true := by
  decide +kernel

private theorem charts15_part64 : chartRange 4 (List.range' 64 8) charts15 = true := by
  decide +kernel

private theorem charts15_part72 : chartRange 4 (List.range' 72 8) charts15 = true := by
  decide +kernel

private theorem charts15_part80 : chartRange 4 (List.range' 80 8) charts15 = true := by
  decide +kernel

private theorem charts15_part88 : chartRange 4 (List.range' 88 8) charts15 = true := by
  decide +kernel

private theorem charts15_part96 : chartRange 4 (List.range' 96 8) charts15 = true := by
  decide +kernel

private theorem charts15_part104 : chartRange 4 (List.range' 104 8) charts15 = true := by
  decide +kernel

private theorem charts15_part112 : chartRange 4 (List.range' 112 8) charts15 = true := by
  decide +kernel

private theorem charts15_part120 : chartRange 4 (List.range' 120 8) charts15 = true := by
  decide +kernel

private theorem charts15_part128 : chartRange 4 (List.range' 128 8) charts15 = true := by
  decide +kernel

private theorem charts15_part136 : chartRange 4 (List.range' 136 8) charts15 = true := by
  decide +kernel

private theorem charts15_part144 : chartRange 4 (List.range' 144 8) charts15 = true := by
  decide +kernel

private theorem charts15_part152 : chartRange 4 (List.range' 152 8) charts15 = true := by
  decide +kernel

private theorem charts15_part160 : chartRange 4 (List.range' 160 8) charts15 = true := by
  decide +kernel

private theorem charts15_part168 : chartRange 4 (List.range' 168 8) charts15 = true := by
  decide +kernel

private theorem charts15_part176 : chartRange 4 (List.range' 176 8) charts15 = true := by
  decide +kernel

private theorem charts15_part184 : chartRange 4 (List.range' 184 8) charts15 = true := by
  decide +kernel

private theorem charts15_part192 : chartRange 4 (List.range' 192 8) charts15 = true := by
  decide +kernel

private theorem charts15_part200 : chartRange 4 (List.range' 200 8) charts15 = true := by
  decide +kernel

private theorem charts15_part208 : chartRange 4 (List.range' 208 8) charts15 = true := by
  decide +kernel

private theorem charts15_part216 : chartRange 4 (List.range' 216 8) charts15 = true := by
  decide +kernel

private theorem charts15_part224 : chartRange 4 (List.range' 224 8) charts15 = true := by
  decide +kernel

private theorem charts15_part232 : chartRange 4 (List.range' 232 8) charts15 = true := by
  decide +kernel

private theorem charts15_part240 : chartRange 4 (List.range' 240 8) charts15 = true := by
  decide +kernel

private theorem charts15_part248 : chartRange 4 (List.range' 248 8) charts15 = true := by
  decide +kernel

private theorem charts15_valid : chartRange 4 (List.range 256) charts15 = true := by
  have h0 : chartRange 4 (List.range 0) charts15 = true := by decide +kernel
  have h8 : chartRange 4 (List.range 8) charts15 = true :=
    chartRange_append 4 0 8 charts15 h0 charts15_part0
  have h16 : chartRange 4 (List.range 16) charts15 = true :=
    chartRange_append 4 8 8 charts15 h8 charts15_part8
  have h24 : chartRange 4 (List.range 24) charts15 = true :=
    chartRange_append 4 16 8 charts15 h16 charts15_part16
  have h32 : chartRange 4 (List.range 32) charts15 = true :=
    chartRange_append 4 24 8 charts15 h24 charts15_part24
  have h40 : chartRange 4 (List.range 40) charts15 = true :=
    chartRange_append 4 32 8 charts15 h32 charts15_part32
  have h48 : chartRange 4 (List.range 48) charts15 = true :=
    chartRange_append 4 40 8 charts15 h40 charts15_part40
  have h56 : chartRange 4 (List.range 56) charts15 = true :=
    chartRange_append 4 48 8 charts15 h48 charts15_part48
  have h64 : chartRange 4 (List.range 64) charts15 = true :=
    chartRange_append 4 56 8 charts15 h56 charts15_part56
  have h72 : chartRange 4 (List.range 72) charts15 = true :=
    chartRange_append 4 64 8 charts15 h64 charts15_part64
  have h80 : chartRange 4 (List.range 80) charts15 = true :=
    chartRange_append 4 72 8 charts15 h72 charts15_part72
  have h88 : chartRange 4 (List.range 88) charts15 = true :=
    chartRange_append 4 80 8 charts15 h80 charts15_part80
  have h96 : chartRange 4 (List.range 96) charts15 = true :=
    chartRange_append 4 88 8 charts15 h88 charts15_part88
  have h104 : chartRange 4 (List.range 104) charts15 = true :=
    chartRange_append 4 96 8 charts15 h96 charts15_part96
  have h112 : chartRange 4 (List.range 112) charts15 = true :=
    chartRange_append 4 104 8 charts15 h104 charts15_part104
  have h120 : chartRange 4 (List.range 120) charts15 = true :=
    chartRange_append 4 112 8 charts15 h112 charts15_part112
  have h128 : chartRange 4 (List.range 128) charts15 = true :=
    chartRange_append 4 120 8 charts15 h120 charts15_part120
  have h136 : chartRange 4 (List.range 136) charts15 = true :=
    chartRange_append 4 128 8 charts15 h128 charts15_part128
  have h144 : chartRange 4 (List.range 144) charts15 = true :=
    chartRange_append 4 136 8 charts15 h136 charts15_part136
  have h152 : chartRange 4 (List.range 152) charts15 = true :=
    chartRange_append 4 144 8 charts15 h144 charts15_part144
  have h160 : chartRange 4 (List.range 160) charts15 = true :=
    chartRange_append 4 152 8 charts15 h152 charts15_part152
  have h168 : chartRange 4 (List.range 168) charts15 = true :=
    chartRange_append 4 160 8 charts15 h160 charts15_part160
  have h176 : chartRange 4 (List.range 176) charts15 = true :=
    chartRange_append 4 168 8 charts15 h168 charts15_part168
  have h184 : chartRange 4 (List.range 184) charts15 = true :=
    chartRange_append 4 176 8 charts15 h176 charts15_part176
  have h192 : chartRange 4 (List.range 192) charts15 = true :=
    chartRange_append 4 184 8 charts15 h184 charts15_part184
  have h200 : chartRange 4 (List.range 200) charts15 = true :=
    chartRange_append 4 192 8 charts15 h192 charts15_part192
  have h208 : chartRange 4 (List.range 208) charts15 = true :=
    chartRange_append 4 200 8 charts15 h200 charts15_part200
  have h216 : chartRange 4 (List.range 216) charts15 = true :=
    chartRange_append 4 208 8 charts15 h208 charts15_part208
  have h224 : chartRange 4 (List.range 224) charts15 = true :=
    chartRange_append 4 216 8 charts15 h216 charts15_part216
  have h232 : chartRange 4 (List.range 232) charts15 = true :=
    chartRange_append 4 224 8 charts15 h224 charts15_part224
  have h240 : chartRange 4 (List.range 240) charts15 = true :=
    chartRange_append 4 232 8 charts15 h232 charts15_part232
  have h248 : chartRange 4 (List.range 248) charts15 = true :=
    chartRange_append 4 240 8 charts15 h240 charts15_part240
  have h256 : chartRange 4 (List.range 256) charts15 = true :=
    chartRange_append 4 248 8 charts15 h248 charts15_part248
  exact h256

set_option maxHeartbeats 400000 in
private theorem charts_cover (p : List (Fin 4))
    (hp : p ∈ (List.finRange 4).sublists) :
    ∃ charts : List (List ℕ × Array ℕ), charts.map Prod.fst = shapes p ∧
      charts.all (fun (s, w) => (List.range (4 ^ p.length)).all (checkChart p.length s w)) = true := by
  have order : (List.finRange 4).sublists =
    ([[], [0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3],
      [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3]] : List (List (Fin 4))) := by
    decide +kernel
  rw [order] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨charts0, charts0_eq, charts0_valid⟩
  · exact ⟨charts1, charts1_eq, charts1_valid⟩
  · exact ⟨charts2, charts2_eq, charts2_valid⟩
  · exact ⟨charts3, charts3_eq, charts3_valid⟩
  · exact ⟨charts4, charts4_eq, charts4_valid⟩
  · exact ⟨charts5, charts5_eq, charts5_valid⟩
  · exact ⟨charts6, charts6_eq, charts6_valid⟩
  · exact ⟨charts7, charts7_eq, charts7_valid⟩
  · exact ⟨charts8, charts8_eq, charts8_valid⟩
  · exact ⟨charts9, charts9_eq, charts9_valid⟩
  · exact ⟨charts10, charts10_eq, charts10_valid⟩
  · exact ⟨charts11, charts11_eq, charts11_valid⟩
  · exact ⟨charts12, charts12_eq, charts12_valid⟩
  · exact ⟨charts13, charts13_eq, charts13_valid⟩
  · exact ⟨charts14, charts14_eq, charts14_valid⟩
  · exact ⟨charts15, charts15_eq, charts15_valid⟩

private theorem every_four_ray_fixed (u : Ket F 4) (hu : u ∈ quadraticRays 4) :
    ∃ i : MIndex, O2M2.pauliLinear 256 (measurement i).cut.label.1
      (measurement i).cut.label.2 u = u := by
  obtain ⟨p, hp, s, hs, l, hl, c, hc, e⟩ := atlas_sample (by decide) u
    (O2M2.atlas_contains_quadratic_representatives u hu)
  obtain ⟨charts, heq, hcharts⟩ := charts_cover p hp
  rw [← heq] at hs
  obtain ⟨⟨coords, w⟩, hmem, rfl⟩ := List.mem_map.mp hs
  exact checkChart_sound (List.all_eq_true.mp
    (List.all_eq_true.mp hcharts _ hmem) l hl) hc e

private def admittedCuts : Finset (Cut 3) :=
  Finset.univ.image (fun i : MIndex => (measurement i).cut)

/-- The quotient keys are sorted, nonzero, and each fiber lies in a span of two vectors. -/
private theorem checked0 : checkMeasurement 0 = true := by decide +kernel
private theorem checked1 : checkMeasurement 1 = true := by decide +kernel
private theorem checked2 : checkMeasurement 2 = true := by decide +kernel
private theorem checked3 : checkMeasurement 3 = true := by decide +kernel
private theorem checked4 : checkMeasurement 4 = true := by decide +kernel
private theorem checked5 : checkMeasurement 5 = true := by decide +kernel
private theorem checked6 : checkMeasurement 6 = true := by decide +kernel
private theorem checked7 : checkMeasurement 7 = true := by decide +kernel
private theorem checked8 : checkMeasurement 8 = true := by decide +kernel
private theorem checked9 : checkMeasurement 9 = true := by decide +kernel
private theorem checked10 : checkMeasurement 10 = true := by decide +kernel
private theorem checked11 : checkMeasurement 11 = true := by decide +kernel
private theorem checked12 : checkMeasurement 12 = true := by decide +kernel
private theorem checked13 : checkMeasurement 13 = true := by decide +kernel
private theorem checked14 : checkMeasurement 14 = true := by decide +kernel
private theorem checked15 : checkMeasurement 15 = true := by decide +kernel
private theorem checked16 : checkMeasurement 16 = true := by decide +kernel
private theorem checked17 : checkMeasurement 17 = true := by decide +kernel
private theorem checked18 : checkMeasurement 18 = true := by decide +kernel
private theorem checked19 : checkMeasurement 19 = true := by decide +kernel
private theorem checked20 : checkMeasurement 20 = true := by decide +kernel
private theorem checked21 : checkMeasurement 21 = true := by decide +kernel
private theorem checked22 : checkMeasurement 22 = true := by decide +kernel
private theorem checked23 : checkMeasurement 23 = true := by decide +kernel
private theorem checked24 : checkMeasurement 24 = true := by decide +kernel
private theorem checked25 : checkMeasurement 25 = true := by decide +kernel
private theorem checked26 : checkMeasurement 26 = true := by decide +kernel
private theorem checked27 : checkMeasurement 27 = true := by decide +kernel
private theorem checked28 : checkMeasurement 28 = true := by decide +kernel
private theorem checked29 : checkMeasurement 29 = true := by decide +kernel
private theorem checked30 : checkMeasurement 30 = true := by decide +kernel
private theorem checked31 : checkMeasurement 31 = true := by decide +kernel
private theorem checked32 : checkMeasurement 32 = true := by decide +kernel
private theorem checked33 : checkMeasurement 33 = true := by decide +kernel
private theorem checked34 : checkMeasurement 34 = true := by decide +kernel
private theorem checked35 : checkMeasurement 35 = true := by decide +kernel
private theorem checked36 : checkMeasurement 36 = true := by decide +kernel
private theorem checked37 : checkMeasurement 37 = true := by decide +kernel
private theorem checked38 : checkMeasurement 38 = true := by decide +kernel
private theorem checked39 : checkMeasurement 39 = true := by decide +kernel
private theorem checked40 : checkMeasurement 40 = true := by decide +kernel
private theorem checked41 : checkMeasurement 41 = true := by decide +kernel
private theorem checked42 : checkMeasurement 42 = true := by decide +kernel
private theorem checked43 : checkMeasurement 43 = true := by decide +kernel
private theorem checked44 : checkMeasurement 44 = true := by decide +kernel
private theorem checked45 : checkMeasurement 45 = true := by decide +kernel
private theorem checked46 : checkMeasurement 46 = true := by decide +kernel
private theorem checked47 : checkMeasurement 47 = true := by decide +kernel
private theorem checked48 : checkMeasurement 48 = true := by decide +kernel
private theorem checked49 : checkMeasurement 49 = true := by decide +kernel
private theorem checked50 : checkMeasurement 50 = true := by decide +kernel
private theorem checked51 : checkMeasurement 51 = true := by decide +kernel
private theorem checked52 : checkMeasurement 52 = true := by decide +kernel
private theorem checked53 : checkMeasurement 53 = true := by decide +kernel
private theorem checked54 : checkMeasurement 54 = true := by decide +kernel
private theorem checked55 : checkMeasurement 55 = true := by decide +kernel


set_option maxHeartbeats 400000 in
private theorem checked (i : MIndex) : checkMeasurement i = true := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55

private theorem no_cover_of_measurement (i : MIndex) :
    ¬ Covered (quadraticRays 3) (secondary (measurement i)) 3 := by
  let m := measurement i
  exact no_secondary_cover m (secondaryValues m 0) (secondaryValues m 1)
    (secondaryValues_eq i 0) (secondaryValues_eq i 1) (checked i)

set_option maxHeartbeats 400000

private theorem no_remaining_cover :
    ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ admittedCuts,
      O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols4 4 := by
  classical
  intro ⟨atoms, _, hpool, hspan⟩
  have empty : atoms = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h := hpool (show u ∈ (↑atoms : Set (Ket F 4)) from hu)
    change u ∈ quadraticRays 4 ∧ _ at h
    obtain ⟨i, hi⟩ := every_four_ray_fixed u h.1
    exact h.2 (measurement i).cut (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hi
  have hzero : cols4 0 = 0 := by simpa [empty] using hspan 0
  have h0 := congrFun hzero (point (n := 4) (0 : Fin 16).val)
  rw [cols4_eval] at h0
  exact (by decide +kernel : (65282 : F) ≠ 0) h0

end O2M3

open O2M3

theorem O2M3.branch_3_certificate  :
    let cols := branchColumns (256 : F) (3 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4 := by
  dsimp only
  refine ⟨admittedCuts, ?_, no_remaining_cover⟩
  intro cut hcut
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcut
  exact ⟨(measurement_bounds i).2.2.2, no_cover_of_measurement i⟩
