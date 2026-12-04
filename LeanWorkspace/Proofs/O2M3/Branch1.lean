import LeanWorkspace.Proofs.O2M3.Defs
import LeanWorkspace.Proofs.O2M3.AnchorSpan

open O2 Matrix
open scoped BigOperators

open O2M3
open O2M2 (point)

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private abbrev Vec (n : ℕ) := Fin (2 ^ n) → F

private def sample {n : ℕ} : Ket F n →ₗ[F] Vec n :=
  LinearMap.pi fun i => LinearMap.proj (point i.val)

private theorem sample_apply {n : ℕ} (u : Ket F n) (i : Fin (2 ^ n)) :
    sample u i = u (point i.val) := rfl

private def digit (word index : ℕ) : ℕ := word / 8 ^ index % 8

private def phaseValue (exponent : ℕ) : F :=
  if exponent < 4 then (256 : F) ^ exponent else 0

private def ray {n : ℕ} (word : ℕ) : Vec n :=
  fun i => phaseValue (digit word i.val)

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

private theorem point_surj {n : ℕ} (x : Bits n) : ∃ i : Fin (2 ^ n), point i.val = x := by
  obtain ⟨i, hi⟩ := packBits x
  exact ⟨i, funext hi⟩

private theorem sample_injective {n : ℕ} : Function.Injective (sample (n := n)) := by
  intro u v he
  funext x
  obtain ⟨i, rfl⟩ := point_surj x
  exact congrFun he i

private def tuples {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | choices :: rest => choices.flatMap fun a => (tuples rest).map (a :: ·)

private theorem mem_tuples {α : Type} {size : ℕ} (choices : Fin size → List α)
    (values : Fin size → α) (valid : ∀ index, values index ∈ choices index) :
    List.ofFn values ∈ tuples (List.ofFn choices) := by
  induction size with
  | zero => simp [tuples]
  | succ size ih =>
    simp only [List.ofFn_succ, tuples, List.mem_flatMap, List.mem_map]
    exact ⟨values 0, valid 0, _, ih _ _ (fun index => valid index.succ), rfl⟩

/-- A shape gives the affine coordinates at each supported point, and 16 elsewhere. -/
private def shape {n : ℕ} (pivots : List (Fin n)) (base : Fin (2^n))
    (dirs : List (Fin (2^n))) : List ℕ :=
  List.ofFn fun x : Fin (2^n) =>
    let t : Bits pivots.length := fun j => point x.val (pivots.get j)
    if point (n := n) x.val = point base.val +
      ∑ j : Fin pivots.length, t j • point (dirs[j.val]!).val then bitIndex t else 16

private def charts (n : ℕ) : List (ℕ × List ℕ) :=
  (List.finRange n).sublists.flatMap fun pivots =>
    let points := List.finRange (2^n)
    let bases := points.filter fun base => pivots.all fun p => point base.val p == 0
    let choices := List.ofFn fun j : Fin pivots.length =>
      points.filter fun word => (List.finRange pivots.length).all fun k =>
        point word.val (pivots.get k) == if j = k then 1 else 0
    bases.flatMap fun base =>
      (tuples choices).map fun dirs => (pivots.length, shape pivots base dirs)

private theorem active_decode {d : ℕ} (hd : d ≤ 4) (x : Bits d) :
    bitIndex x < 16 ∧ point (bitIndex x) = x := by
  interval_cases d <;> revert x <;> decide +kernel

private def bitDigit (mask pos : ℕ) : ℕ := if mask.testBit pos then 1 else 0

private def phaseExponent (dim linear cross mask : ℕ) : ℕ :=
  ((∑ pos : Fin dim, linear / 4 ^ pos.val % 4 * bitDigit mask pos.val) +
    2 * ∑ right : Fin dim, ∑ left : Fin dim,
      if left < right then bitDigit cross (right.val * (right.val - 1) / 2 + left.val) *
        bitDigit mask left.val * bitDigit mask right.val else 0) % 4

private theorem point_val {dim : ℕ} (mask : ℕ) (pos : Fin dim) :
    (point mask pos).val = bitDigit mask pos.val := by
  simp only [point, bitDigit]
  split <;> rfl

private theorem phaseExponent_eq (dim linear cross mask : ℕ) :
    phaseExponent dim linear cross mask =
      (quadraticPhase (fun pos : Fin dim => (linear / 4 ^ pos.val % 4 : ℕ))
        (fun left right => if cross.testBit (right.val * (right.val - 1) / 2 + left.val)
          then 1 else 0) (point mask)).val := by
  have quad (left right : Fin dim) :
      (if cross.testBit (right.val * (right.val - 1) / 2 + left.val) then
        (1 : ZMod 2) else 0).val =
        bitDigit cross (right.val * (right.val - 1) / 2 + left.val) := by
    unfold bitDigit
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
    linear / 4 ^ pos % 4 * bitDigit mask pos := by
  cases h : mask.testBit pos <;> simp [linearTerm, bitDigit, h]

private theorem crossTerm_eq (cross mask left right pos : ℕ) : crossTerm cross mask left right pos =
    bitDigit cross pos * bitDigit mask left * bitDigit mask right := by
  cases hleft : mask.testBit left <;> cases hright : mask.testBit right <;>
    cases hcross : cross.testBit pos <;> simp [crossTerm, bitDigit, hleft, hright, hcross]

set_option maxRecDepth 3000 in
private theorem fastPhase_eq (dim linear cross mask : ℕ) (dimBound : dim ≤ 4) :
    fastPhase dim linear cross mask = phaseExponent dim linear cross mask := by
  interval_cases dim <;>
    simp only [fastPhase, phaseExponent, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.lt_def, Fin.val_succ, Fin.val_zero, linearTerm_eq, crossTerm_eq] <;>
    norm_num <;> ac_rfl

private def encode (ds : List ℕ) : ℕ := ds.foldr (fun d rest => d + 8 * rest) 0

private theorem digit_encode (ds : List ℕ) (h : ∀ d ∈ ds, d < 8)
    (i : ℕ) (hi : i < ds.length) :
    digit (encode ds) i = ds[i] := by
  have he (ls : List ℕ) : encode ls = Nat.ofDigits 8 ls := by
    induction ls with
    | nil => rfl
    | cons a l ih => rw [encode, List.foldr_cons, ← encode, ih,
        Nat.ofDigits_cons]
  rw [digit, he]
  change Nat.ofDigits 8 ds / 8 ^ i % 8 = _
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) _ h,
    Nat.ofDigits_mod_eq_head!, List.drop_eq_getElem_cons hi]
  exact Nat.mod_eq_of_lt (h _ (List.getElem_mem hi))

private def chartWord (d : ℕ) (coords : List ℕ) (linear cross : ℕ) : ℕ :=
  encode (coords.map fun x => if x < 16 then fastPhase d linear cross x else 4)

private def chartWords (chart : ℕ × List ℕ) : List ℕ :=
  (List.range (2 ^ (chart.1 * (chart.1-1) / 2))).flatMap fun cross =>
    (List.range (4 ^ chart.1)).map fun linear => chartWord chart.1 chart.2 linear cross

private theorem atlas_words {n : ℕ} (hn : n ≤ 4) {u : Ket F n}
    (hu : u ∈ quadraticRays n) :
    ∃ chart ∈ charts n, ∃ word ∈ chartWords chart, sample u = ray word := by
  obtain ⟨d, pivot, base, dirs, phase, quad, hd, hmono, hbase, hdirs, rfl⟩ := hu
  obtain ⟨p, plen, hp, hpivot⟩ := pivotSublist pivot hmono
  subst d
  have hget : pivot = p.get := hpivot
  rw [hget] at hbase hdirs ⊢
  obtain ⟨baseCode, hb⟩ := point_surj base
  choose dirCode hdir using fun j => point_surj (dirs j)
  obtain ⟨linear, hlin⟩ := packDigits (by decide : 1 < 4)
    (fun j => (phase j).val) (fun j => ZMod.val_lt (phase j))
  obtain ⟨cross, hcross⟩ := packQuad (hd.trans hn) quad
  let coords := shape p baseCode (List.ofFn dirCode)
  have hchart : (p.length, coords) ∈ charts n := by
    apply List.mem_flatMap.mpr
    refine ⟨p, hp, List.mem_flatMap.mpr ⟨baseCode, ?_, ?_⟩⟩
    · refine List.mem_filter.mpr ⟨List.mem_finRange _, List.all_eq_true.mpr ?_⟩
      intro j hj
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hj
      simpa only [hb, beq_iff_eq] using hbase i
    · apply List.mem_map.mpr
      refine ⟨List.ofFn dirCode, mem_tuples _ _ ?_, rfl⟩
      intro j
      refine List.mem_filter.mpr ⟨List.mem_finRange _, List.all_eq_true.mpr ?_⟩
      intro k _
      simpa only [hdir j, beq_iff_eq] using hdirs j k
  refine ⟨_, hchart, chartWord p.length coords linear.val cross.val, ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨cross.val, List.mem_range.mpr cross.isLt,
      List.mem_map.mpr ⟨linear.val, List.mem_range.mpr linear.isLt, rfl⟩⟩
  · funext i
    have hcoords : coords.length = 2^n := by simp [coords, shape]
    have hi : i.val < coords.length := by rw [hcoords]; exact i.isLt
    rw [sample_apply, ray, chartWord, digit_encode _ (by
      simp only [List.mem_map]
      rintro _ ⟨x, _, rfl⟩
      split
      · exact (Nat.mod_lt _ (by decide : 0 < 4)).trans (by decide)
      · decide) _ (by simpa using hi)]
    rw [List.getElem_map]
    have hshape :
        coords[i.val] = if point (n := n) i.val = base +
          ∑ j : Fin p.length, point i.val (p.get j) • dirs j
        then bitIndex (fun j : Fin p.length => point i.val (p.get j)) else 16 := by
      dsimp only [coords, shape]
      simp only [List.getElem_ofFn, hb]
      congr 3
      apply Finset.sum_congr rfl
      intro j _
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_ofFn,
        dite_eq_left j.isLt, Option.getD_some, hdir j]
    rw [hshape, quadraticKet]
    dsimp only
    let t : Bits p.length := fun j => point i.val (p.get j)
    have hdecode := active_decode (hd.trans hn) t
    split
    · rw [ite_eq_left hdecode.1]
      have he : fastPhase p.length linear.val cross.val (bitIndex t) =
          (quadraticPhase phase quad t).val := by
        rw [fastPhase_eq _ _ _ _ (hd.trans hn), phaseExponent_eq, hdecode.2]
        congr 1
        unfold quadraticPhase
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          dsimp only
          rw [hlin, ZMod.natCast_zmod_val]
        · congr 2
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          dsimp only
          by_cases hjk : j < k
          · simp only [ite_eq_left hjk]
            unfold crossIndex at hcross
            rw [hcross j k hjk]
          · simp only [ite_eq_right hjk]
      change _ = phaseValue (fastPhase p.length linear.val cross.val (bitIndex t))
      rw [he, phaseValue, ite_eq_left (ZMod.val_lt _)]
    · simp [phaseValue]

private def amp (code : ℕ) : ℕ :=
  if code = 0 then 1 else if code = 1 then 256 else if code = 2 then 65536
    else if code = 3 then 65281 else 0

private theorem cast_amp (code : ℕ) : (amp code : F) = phaseValue code := by
  by_cases h : code < 4
  · interval_cases code <;> decide
  · have h0 : code ≠ 0 := by omega
    have h1 : code ≠ 1 := by omega
    have h2 : code ≠ 2 := by omega
    have h3 : code ≠ 3 := by omega
    simp [amp, phaseValue, h, h0, h1, h2, h3]

private def coeff (word pos : ℕ) : ℕ := (word >>> (17 * pos)) &&& 131071

private def form {n : ℕ} (w : ℕ) : Vec n →ₗ[F] F where
  toFun v := ∑ j : Fin (2^n), (coeff w j.val : F) * v j
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by simp [mul_left_comm (coeff w _ : F), Finset.mul_sum]

private def dot (n w u : ℕ) : F :=
  (((List.range (2^n)).map fun j => coeff w j * amp (digit u j)).sum : ℕ)

private theorem dot_eq (n w u : ℕ) : dot n w u = form w (ray (n := n) u) := by
  unfold dot
  have hr : List.range (2^n) = List.ofFn (fun j : Fin (2^n) => j.val) := by
    apply List.ext_getElem <;> simp
  rw [hr, List.map_ofFn, List.sum_ofFn]
  simp [Nat.cast_sum, Nat.cast_mul, cast_amp, form, ray]

private def normalizeDigits (n word : ℕ) : ℕ :=
  let idx := List.range (2^n)
  let lead := ((idx.find? (fun j => digit word j < 4)).map (digit word)).getD 0
  encode (idx.map fun j =>
    let x := digit word j
    if x < 4 then (x + 4 - lead) % 4 else 4)

private theorem normalized_ray {n : ℕ} (word : ℕ) :
    ∃ a : F, a ≠ 0 ∧ ray (n := n) word = a • ray (normalizeDigits n word) := by
  let lead := (((List.range (2^n)).find? (fun j => digit word j < 4)).map (digit word)).getD 0
  have hlead : lead < 4 := by
    cases he : (List.range (2^n)).find? (fun j => digit word j < 4) with
    | none => simp [lead, he]
    | some i =>
      have hh := List.find?_some he
      simpa [lead, he] using hh
  refine ⟨(256 : F)^lead, pow_ne_zero _ (by decide), ?_⟩
  funext j
  have hb : j.val < ((List.range (2^n)).map fun i =>
      if digit word i < 4 then (digit word i + 4 - lead) % 4 else 4).length := by simp
  rw [Pi.smul_apply, smul_eq_mul]
  change phaseValue (digit word j.val) = _ * phaseValue (digit (normalizeDigits n word) j.val)
  unfold normalizeDigits
  rw [digit_encode _ (by
    simp only [List.mem_map]
    rintro _ ⟨i, _, rfl⟩
    split <;> omega) _ hb, List.getElem_map, List.getElem_range]
  generalize hd : digit word j.val = d
  by_cases h : d < 4
  · rw [ite_eq_left h]
    revert hlead h
    suffices ∀ (l d : Fin 4), phaseValue d.val =
        (256 : F)^l.val * phaseValue ((d.val + 4 - l.val)%4) by
      exact fun hl hd => this ⟨lead, hl⟩ ⟨d, hd⟩
    decide +kernel
  · simp [phaseValue, h]

private def atlasNormalized (n : ℕ) : List ℕ :=
  ((charts n).flatMap chartWords).map (normalizeDigits n)

private def coversVec {n : ℕ} (words : List ℕ) (cols : Fin 2 → Vec n) (k : ℕ) : Prop :=
  ∃ atoms : Finset (Vec n), atoms.card ≤ k ∧
    (↑atoms : Set (Vec n)) ⊆ {v | ∃ word ∈ words, ∃ a : F, a ≠ 0 ∧ v = a • ray word} ∧
    ∀ b, cols b ∈ Submodule.span F (↑atoms : Set (Vec n))

private theorem transfer_cover {n k : ℕ} (pool : Set (Ket F n)) (words : List ℕ)
    (col : Fin 2 → Ket F n)
    (h : ∀ u ∈ pool, ∃ word ∈ words, ∃ a : F, a ≠ 0 ∧ sample u = a • ray word)
    (hc : Covered pool col k) : coversVec words (sample ∘ col) k := by
  classical
  obtain ⟨atoms, hcard, hpool, hspan⟩ := hc
  let emb : Ket F n ↪ Vec n := ⟨sample, sample_injective⟩
  refine ⟨atoms.map emb, by simpa using hcard, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact h u (hpool hu)
  · intro b
    have hm : sample (col b) ∈ (Submodule.span F (↑atoms : Set (Ket F n))).map sample :=
      Submodule.mem_map.mpr ⟨col b, hspan b, rfl⟩
    rw [Submodule.map_span] at hm
    rw [Finset.coe_map]
    exact hm

private def raySpan {n : ℕ} (words : List ℕ) : Submodule F (Vec n) :=
  Submodule.span F (ray '' {u | u ∈ words})

private theorem ray_mem_span {n : ℕ} {word : ℕ} {words : List ℕ} (hw : word ∈ words) :
    ray (n := n) word ∈ raySpan words := Submodule.subset_span ⟨word, hw, rfl⟩

private theorem raySpan_rank {n : ℕ} (words : List ℕ) :
    Module.finrank F (raySpan (n := n) words) ≤ words.length := by
  classical
  have he : raySpan (n := n) words = Submodule.span F
      (↑(words.toFinset.image (ray (n := n))) : Set (Vec n)) := by
    simp [raySpan]
  rw [he]
  exact (finrank_span_finset_le_card (R := F) _).trans <|
    Finset.card_image_le.trans (List.toFinset_card_le words)

private theorem independent {n : ℕ} (cols : Fin 2 → Vec n) (i j : Fin (2^n))
    (h : cols 0 i * cols 1 j ≠ cols 0 j * cols 1 i) :
    LinearIndependent F cols := by
  rw [Fintype.linearIndependent_iff]
  intro a hzero
  rw [Fin.sum_univ_two] at hzero
  have hi := congrFun hzero i
  have hj := congrFun hzero j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi hj
  have hd := sub_ne_zero.mpr h
  have ha : a 0 = 0 := by
    apply (mul_eq_zero.mp (show (cols 0 i * cols 1 j - cols 0 j * cols 1 i) * a 0 = 0
      from ?_)).resolve_left hd
    linear_combination cols 1 j * hi - cols 1 i * hj
  have hb : a 1 = 0 := by
    apply (mul_eq_zero.mp (show (cols 0 i * cols 1 j - cols 0 j * cols 1 i) * a 1 = 0
      from ?_)).resolve_left hd
    linear_combination cols 0 i * hj - cols 0 j * hi
  exact Fin.forall_fin_two.mpr ⟨ha, hb⟩

private abbrev Bucket := ℕ × List ℕ

private def read (word width pos : ℕ) : ℕ :=
  (word >>> (width * pos)) % 2 ^ width

private structure WordTable_B1 where
  size : ℕ
  packed : Array ℕ
  deriving Inhabited

private def WordTable_B1.get (table : WordTable_B1) (index : ℕ) : ℕ :=
  read table.packed[index / 32]! 48 (index % 32)

private def WordTable_B1.toList (table : WordTable_B1) : List ℕ :=
  (List.range table.size).map table.get

private structure Pencil_B1 where
  first : ℕ
  second : ℕ
  exceptions : List (ℕ × ℕ)
  entries : Array ℕ
  deriving Inhabited

private def packedEntries (cert : Pencil_B1) (count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun j =>
    let entry := read cert.entries[j / 32]! 28 (j % 32)
    ((entry >>> 11) % 65537, entry &&& 2047)

/-- The packed entries list the ray indices in order of their projected slopes. -/
private def buckets (cert : Pencil_B1) (count : ℕ) : List Bucket :=
  ((packedEntries cert count).splitBy fun a b => a.1 == b.1).map fun run =>
    ((run.head?.map Prod.fst).getD 0, run.map Prod.snd)

private def mask : List ℕ → ℕ
  | [] => 0
  | j :: rest => (1 <<< j) ||| mask rest

private theorem mask_mem (indices : List ℕ) (j : ℕ) :
    (mask indices).testBit j = true ↔ j ∈ indices := by
  induction indices with
  | nil => simp [mask]
  | cons i rest ih =>
    have hb : (1 <<< i : ℕ).testBit j = true ↔ j = i := by
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, List.mem_cons, hb, ih]

private def keysAscending : List Bucket → Bool
  | first :: second :: rest => decide (first.1 < second.1) && keysAscending (second :: rest)
  | _ => true

private theorem keys_pairwise {rows : List Bucket} (h : keysAscending rows = true) :
    rows.Pairwise (fun left right => left.1 < right.1) := by
  induction rows with
  | nil => exact .nil
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons second tail =>
      obtain ⟨hlt, htail⟩ := Bool.and_eq_true_iff.mp h
      have hpair := ih htail
      refine List.pairwise_cons.mpr ⟨?_, hpair⟩
      intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hm
      · exact of_decide_eq_true hlt
      · exact (of_decide_eq_true hlt : first.1 < second.1).trans ((List.pairwise_cons.mp hpair).1 _ hm)

private theorem bucket_unique {rows : List Bucket} (h : rows.Pairwise (fun left right => left.1 < right.1))
    {left right : Bucket} (hl : left ∈ rows) (hr : right ∈ rows) (heq : left.1 = right.1) : left = right := by
  induction rows with
  | nil => simp at hl
  | cons head tail ih =>
    obtain ⟨hall, htail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hl with hleft | hl
    · subst left
      rcases List.mem_cons.mp hr with hright | hr
      · exact hright.symm
      · exact ((hall _ hr).ne heq).elim
    · rcases List.mem_cons.mp hr with hright | hr
      · subst right
        exact ((hall _ hl).ne heq.symm).elim
      · exact ih htail hl hr

private theorem bucket_member (p : Pencil_B1) (count j : ℕ)
    (hc : mask ((buckets p count).flatMap Prod.snd) = 2 ^ count - 1) (hj : j < count) :
    ∃ row ∈ buckets p count, j ∈ row.2 := by
  apply List.mem_flatMap.mp
  apply (mask_mem _ _).mp
  rw [hc, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

/-- A large slope class carries a separating linear form for its rays and the anchor. -/
private def witnessCheck {n : ℕ} (cols : Fin 2 → Vec n) (extra : List ℕ)
    (w : ℕ) (row : Bucket) : Bool :=
  decide (form w (cols 0) ≠ 0 ∨ form w (cols 1) ≠ 0) &&
    (extra ++ row.2).all (fun u => dot n w u == 0)

private def lineCheck (n : ℕ) (p : Pencil_B1) (words : WordTable_B1) (row : Bucket) (i : ℕ) : Bool :=
  let u := words.get i
  let a := dot n p.first u
  decide (i < words.size) && (a != 0) &&
    (dot n p.second u == (row.1 : F) * a)

private def pencilCheck {n : ℕ} (cols : Fin 2 → Vec n) (p : Pencil_B1)
    (extra : List ℕ) (words : WordTable_B1) : Bool :=
  let f := p.first
  let g := p.second
  let rows := buckets p words.size
  (decide (form f (cols 0) = 0 ∧ form f (cols 1) = 0 ∧
    form g (cols 0) = 0 ∧ form g (cols 1) = 0) &&
    extra.all (fun u => dot n f u == 0 && dot n g u == 0)) &&
  (decide (mask (rows.flatMap Prod.snd) = 2 ^ words.size - 1) && keysAscending rows) &&
  rows.all fun row =>
    (row.2.all (lineCheck n p words row)) &&
    (decide (row.2.length ≤ 2) ||
      p.exceptions.any fun ex => ex.1 == row.1 &&
        witnessCheck cols extra ex.2 (row.1, row.2.map fun i => words.get i))

private theorem pencil_sound {n : ℕ} (cols : Fin 2 → Vec n) (p : Pencil_B1)
    (extra : List ℕ) (words : WordTable_B1) (hc : pencilCheck cols p extra words = true)
    (atoms : Finset (Vec n)) (hspan : ∀ b, cols b ∈ Submodule.span F (↑atoms : Set (Vec n)))
    (hpool : ∀ v ∈ atoms, ∃ w ∈ extra ++ words.toList, ∃ a : F, a ≠ 0 ∧ v = a • ray w)
    (hbig : extra.length + 2 < Module.finrank F
      (Submodule.span F (↑atoms : Set (Vec n))))
    (anchors : Fin 2 → Option (Vec n))
    (hgen : Submodule.span F (↑atoms : Set (Vec n)) ≤
      Submodule.span F (Set.range cols ∪ {v | ∃ j, anchors j = some v}))
    (href : ∃ v, anchors 0 = some v ∧ form p.first v ≠ (0 : F))
    (hother : ∀ v, anchors 1 = some v → form p.first v = (0 : F) ∧ form p.second v = (0 : F)) :
    False := by
  classical
  let f : Vec n →ₗ[F] F := form p.first
  let g : Vec n →ₗ[F] F := form p.second
  let rows := buckets p words.size
  unfold pencilCheck at hc
  have hparts := (Bool.and_eq_true_iff.mp hc).1
  have hcheck := (Bool.and_eq_true_iff.mp hc).2
  have hcols := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hparts).1).1
  have ⟨hmask, horder⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hparts).2
  obtain ⟨hf0, hf1, hg0, hg1⟩ := of_decide_eq_true hcols
  obtain ⟨v, hv, hvf⟩ := href
  let slope := g v / f v
  let L := g - slope • f
  have hL : Submodule.span F (↑atoms : Set (Vec n)) ≤ L.ker := by
    apply hgen.trans
    apply Submodule.span_le.mpr
    rintro u (⟨j, rfl⟩ | ⟨j, hj⟩)
    · fin_cases j
      · change g (cols 0) - slope * f (cols 0) = 0
        rw [show g (cols 0) = 0 from hg0, show f (cols 0) = 0 from hf0, mul_zero, sub_zero]
      · change g (cols 1) - slope * f (cols 1) = 0
        rw [show g (cols 1) = 0 from hg1, show f (cols 1) = 0 from hf1, mul_zero, sub_zero]
    · fin_cases j
      · have e : u = v := Option.some.inj (hj.symm.trans hv)
        subst u
        change g v - (g v / f v) * f v = 0
        rw [div_mul_cancel₀ _ hvf, sub_self]
      · obtain ⟨hf, hg⟩ := hother u hj
        change g u - slope * f u = 0
        rw [show g u = 0 from hg, show f u = 0 from hf, mul_zero, sub_zero]
  have place (u : Vec n) (hu : u ∈ atoms) :
      (∃ w ∈ extra, ∃ a : F, u = a • ray w) ∨
        ∃ row ∈ rows, row.1 = slope.val ∧ ∃ i ∈ row.2, ∃ a : F, u = a • ray (words.get i) := by
    obtain ⟨w, hw, a, ha, rfl⟩ := hpool u hu
    rcases List.mem_append.mp hw with hw | hw
    · exact Or.inl ⟨w, hw, a, rfl⟩
    · obtain ⟨i, hi, he'⟩ := List.mem_map.mp hw
      have hi := List.mem_range.mp hi
      obtain ⟨row, hr, hir⟩ := bucket_member p _ i (of_decide_eq_true hmask) hi
      have hrow := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcheck _ hr)).1
      have hc := List.all_eq_true.mp hrow _ hir
      unfold lineCheck at hc
      obtain ⟨hl, hk⟩ := Bool.and_eq_true_iff.mp hc
      have hne : f (ray w) ≠ 0 := by
        rw [← dot_eq n, ← he']
        exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp hl).2
      have hx := beq_iff_eq.mp hk
      rw [he', dot_eq, dot_eq] at hx
      have hz := LinearMap.mem_ker.mp (hL (Submodule.subset_span hu))
      rw [map_smul, smul_eq_mul, mul_eq_zero] at hz
      have hz' : g (ray w) - slope * f (ray w) = 0 := hz.resolve_left ha
      have hs : g (ray w) = slope * f (ray w) := sub_eq_zero.mp hz'
      have heq : (row.1 : F) = slope := mul_right_cancel₀ hne (hx.symm.trans hs)
      have hlt : row.1 < 65537 := by
        obtain ⟨r, hrun, rfl⟩ := List.mem_map.mp hr
        have hn := List.ne_nil_of_mem_splitBy hrun
        cases r with
        | nil => contradiction
        | cons head rest =>
          have hm : head ∈ packedEntries p words.size := by
            rw [← List.flatten_splitBy (fun a b : ℕ × ℕ => a.1 == b.1) (packedEntries p words.size)]
            exact List.mem_flatten.mpr ⟨_, hrun, by simp⟩
          obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
          rw [← hj]
          exact Nat.mod_lt _ (by decide)
      have hkey : row.1 = slope.val := by
        have hh := congrArg ZMod.val heq
        simpa only [ZMod.val_natCast_of_lt hlt] using hh
      exact Or.inr ⟨row, hr, hkey, i, hir, a, by rw [he']⟩
  have cannot_fit (ws : List ℕ) (hlen : ws.length ≤ extra.length + 2)
      (hs : ∀ u ∈ atoms, u ∈ raySpan ws) : False := by
    have hle : Submodule.span F (↑atoms : Set (Vec n)) ≤ raySpan ws := Submodule.span_le.mpr hs
    exact (not_lt_of_ge (((Submodule.finrank_mono hle).trans (raySpan_rank ws)).trans hlen)) hbig
  by_cases he : ∃ row ∈ rows, row.1 = slope.val
  · obtain ⟨row, hr, hkey⟩ := he
    have hrays : ∀ u ∈ atoms, ∃ w ∈ extra ++ row.2.map (fun i => words.get i), ∃ a : F, u = a • ray w := by
      intro u hu
      rcases place u hu with ⟨w, hw, a, h⟩ | ⟨other, ho, hk, w, hw, a, h⟩
      · exact ⟨w, List.mem_append_left _ hw, a, h⟩
      · have eq := bucket_unique (keys_pairwise horder) ho hr (hk.trans hkey.symm)
        subst other
        exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hw), a, h⟩
    rcases Bool.or_eq_true_iff.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcheck _ hr)).2) with hshort | hexc
    · apply cannot_fit (extra ++ row.2.map (fun i => words.get i)) (by simpa using of_decide_eq_true hshort)
      intro u hu
      obtain ⟨w, hw, a, rfl⟩ := hrays u hu
      exact (raySpan _).smul_mem a (ray_mem_span hw)
    · obtain ⟨ex, _, hx⟩ := List.any_eq_true.mp hexc
      obtain ⟨hn, hk⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx).2
      let T : Vec n →ₗ[F] F := form ex.2
      have hle : Submodule.span F (↑atoms : Set (Vec n)) ≤ T.ker := by
        apply Submodule.span_le.mpr
        intro u hu
        obtain ⟨w, hw, a, rfl⟩ := hrays u hu
        have hzero := beq_iff_eq.mp (List.all_eq_true.mp hk _ hw)
        rw [dot_eq] at hzero
        exact T.ker.smul_mem _ hzero
      exact (of_decide_eq_true hn).elim
        (fun h => h (hle (hspan 0))) (fun h => h (hle (hspan 1)))
  · apply cannot_fit extra (by omega)
    intro u hu
    rcases place u hu with ⟨w, hw, a, rfl⟩ | ⟨row, hr, hk, _⟩
    · exact (raySpan _).smul_mem a (ray_mem_span hw)
    · exact (he ⟨row, hr, hk⟩).elim

private structure RepData_B1 where
  firstRow : ℕ
  secondRow : ℕ
  even : ℕ
  odd : ℕ
  pencil : Pencil_B1
  deriving Inhabited

private structure CutData_B1 where
  rep : ℕ
  path : List (Fin 5)
  even : ℕ
  odd : ℕ
  coefficients : ℕ
  deriving Inhabited

private def decodeCut (code : ℕ) : Cut 3 :=
  ⟨((point (read code 4 0), point (read code 4 1)), ((read code 2 4 : ℕ) : ZMod 4)),
   ⟨(code >>> 10) % 4, Nat.mod_lt _ (by decide)⟩,
   point (code >>> 12), (code >>> 15 : ℕ)⟩

private def decodedCols {n : ℕ} (even odd : ℕ) (b : Fin 2) : Vec n :=
  fun i => coeff (if b = 0 then even else odd) i.val

private def repCols (d : RepData_B1) : Fin 2 → Vec 3 :=
  decodedCols d.even d.odd
private def atlasThree : WordTable_B1 := ⟨1080, #[0x1b2d000000001b2400000000196d00000000196400000000192c000000001925000000001248000000001241000000001209000000001200000000001092400000001049000000001040000000001008000000001001000000000b6d000000000b64000000000b2c000000000b2500000000096c00000000096500000000092d0000000009240000000002490000000002400000000002080000000002010000000000924000000000480000000000410000000000090000000000000, 0x5368800000005361800000005329800000005320800000005169800000005160800000005128800000005121800000004a4d800000004a44800000004a0c800000004a0580000000489240000000484c80000000484580000000480d800000004804800000004369800000004360800000004328800000004321800000004168800000004161800000004129800000004120800000002492400000002491000000002490000000002442400000002402400000001b6c000000001b650, 0x9009000000009000000000008b6c000000008b65000000008b2d000000008b2400000000896d00000000896400000000892c000000008925000000008248000000008241000000008209000000008200000000008092400000008049000000008040000000008008000000008001000000006491800000006490800000006462400000006422400000005a4c800000005a45800000005a0d800000005a0480000000589240000000584d80000000584480000000580c8000000058058, 0xc89240000000c84d80000000c84480000000c80c80000000c80580000000c36880000000c36180000000c32980000000c32080000000c16980000000c16080000000c12880000000c12180000000a49100000000a49000000000a44240000000a402400000009b6d000000009b64000000009b2c000000009b2500000000996c00000000996500000000992d0000000099240000000092490000000092400000000092080000000092010000000090924000000090480000000090410, 0x10c70400000010c3040000001049240000001048a00000001048200000001045040000001041040000000e49180000000e49080000000e46240000000e42240000000da4d80000000da4480000000da0c80000000da0580000000d89240000000d84c80000000d84580000000d80d80000000d80480000000d36980000000d36080000000d32880000000d32180000000d16880000000d16180000000d12980000000d12080000000ca4c80000000ca4580000000ca0d80000000ca048, 0x1249240000001249200000001249040000001248240000001241240000001238c40000001238440000001237200000001233200000001228840000001228040000001225200000001221200000001218c400000012184400000012172000000012132000000012092400000012088400000012080400000012052000000012012000000011c8e000000011c86000000011c70400000011c3040000001148a000000011482000000011450400000011410400000010c8e000000010c860, 0x21a29800000021a2080000002189240000002186980000002186080000002182880000002182180000002134c80000002134580000002130d80000002130480000002114d80000002114480000002110c800000021105800000020a69800000020a60800000020a28800000020a2180000002089240000002086880000002086180000002082980000002082080000002034d80000002034480000002030c80000002030580000002014c80000002014580000002010d8000000201048, 0x2526500000002522d00000002522400000002509240000002506d00000002506400000002502c000000025025000000024b49000000024b40000000024b08000000024b0100000002494800000002494100000002490900000002490000000002426d00000002426400000002422c00000002422500000002409240000002406c00000002406500000002402d000000024024000000022492400000022491800000022490800000022462400000022422400000021a68800000021a618, 0x2910d800000029104800000028a68800000028a61800000028a29800000028a2080000002889240000002886980000002886080000002882880000002882180000002834c80000002834580000002830d80000002830480000002814d80000002814480000002810c800000028105800000026491000000026490000000026442400000026402400000025b48000000025b41000000025b09000000025b0000000002594900000002594000000002590800000002590100000002526c0, 0x2c94900000002c94000000002c90800000002c90100000002c26c00000002c26500000002c22d00000002c22400000002c09240000002c06d00000002c06400000002c02c00000002c02500000002a49180000002a49080000002a46240000002a422400000029a69800000029a60800000029a28800000029a2180000002989240000002986880000002986180000002982980000002982080000002934d80000002934480000002930c80000002930580000002914c8000000291458, 0x30c50400000030c1040000003049240000003048e00000003048600000003047040000003043040000002e49100000002e49000000002e44240000002e40240000002db4900000002db4000000002db0800000002db0100000002d94800000002d94100000002d90900000002d90000000002d26d00000002d26400000002d22c00000002d22500000002d09240000002d06c00000002d06500000002d02d00000002d02400000002cb4800000002cb4100000002cb0900000002cb000, 0x4000100000003249200000003249040000003248240000003241240000003238840000003238040000003235200000003231200000003228c40000003228440000003227200000003223200000003218840000003218040000003215200000003211200000003209240000003208c400000032084400000032072000000032032000000031c8a000000031c82000000031c50400000031c1040000003148e000000031486000000031470400000031430400000030c8a000000030c820, 0x41b64000000041b2c000000041b2500000004196c00000004196500000004192d000000041924000000041249000000041240000000041208000000041201000000041092400000041048000000041041000000041009000000041000000000040b6c000000040b65000000040b2d000000040b2400000004096d00000004096400000004092c0000000409250000000402480000000402410000000402090000000402000000000400924000000400490000000400400000000400080, 0x45804800000045369800000045360800000045328800000045321800000045168800000045161800000045129800000045120800000044a4c800000044a45800000044a0d800000044a0480000004489240000004484d80000004484480000004480c800000044805800000044368800000044361800000044329800000044320800000044169800000044160800000044128800000044121800000042492400000042491000000042490000000042442400000042402400000041b6d0, 0x49040000000049008000000049001000000048b6d000000048b64000000048b2c000000048b2500000004896c00000004896500000004892d000000048924000000048249000000048240000000048208000000048201000000048092400000048048000000048041000000048009000000048000000000046491800000046490800000046462400000046422400000045a4d800000045a44800000045a0c800000045a0580000004589240000004584c80000004584580000004580d8, 0x4ca0580000004c89240000004c84c80000004c84580000004c80d80000004c80480000004c36980000004c36080000004c32880000004c32180000004c16880000004c16180000004c12980000004c12080000004a49100000004a49000000004a44240000004a402400000049b6c000000049b65000000049b2d000000049b2400000004996d00000004996400000004992c0000000499250000000492480000000492410000000492090000000492000000000490924000000490490, 0x50c86000000050c70400000050c3040000005049240000005048a00000005048200000005045040000005041040000004e49180000004e49080000004e46240000004e42240000004da4c80000004da4580000004da0d80000004da0480000004d89240000004d84d80000004d84480000004d80c80000004d80580000004d36880000004d36180000004d32980000004d32080000004d16980000004d16080000004d12880000004d12180000004ca4d80000004ca4480000004ca0c8, 0x6010c80000006010580000005249200000005249040000005248240000005241240000005238c40000005238440000005237200000005233200000005228840000005228040000005225200000005221200000005218c400000052184400000052172000000052132000000052092400000052088400000052080400000052052000000052012000000051c8e000000051c86000000051c70400000051c3040000005148a000000051482000000051450400000051410400000050c8e0, 0x61a69800000061a60800000061a28800000061a2180000006189240000006186880000006186180000006182980000006182080000006134d80000006134480000006130c80000006130580000006114c80000006114580000006110d800000061104800000060a68800000060a61800000060a29800000060a2080000006089240000006086980000006086080000006082880000006082180000006034c80000006034580000006030d80000006030480000006014d8000000601448, 0x6590000000006526d00000006526400000006522c00000006522500000006509240000006506c00000006506500000006502d000000065024000000064b48000000064b41000000064b09000000064b0000000006494900000006494000000006490800000006490100000006426c00000006426500000006422d00000006422400000006409240000006406d00000006406400000006402c0000000640250000000624924000000624918000000624908000000624624000000624224, 0x6914d80000006914480000006910c800000069105800000068a69800000068a60800000068a28800000068a2180000006889240000006886880000006886180000006882980000006882080000006834d80000006834480000006830c80000006830580000006814c80000006814580000006810d800000068104800000066491000000066490000000066442400000066402400000065b49000000065b40000000065b08000000065b010000000659480000000659410000000659090, 0x6cb0800000006cb0100000006c94800000006c94100000006c90900000006c90000000006c26d00000006c26400000006c22c00000006c22500000006c09240000006c06c00000006c06500000006c02d00000006c02400000006a49180000006a49080000006a46240000006a422400000069a68800000069a61800000069a29800000069a2080000006989240000006986980000006986080000006982880000006982180000006934c80000006934580000006930d8000000693048, 0x70c8a000000070c82000000070c50400000070c1040000007049240000007048e00000007048600000007047040000007043040000006e49100000006e49000000006e44240000006e40240000006db4800000006db4100000006db0900000006db0000000006d94900000006d94000000006d90800000006d90100000006d26c00000006d26500000006d22d00000006d22400000006d09240000006d06d00000006d06400000006d02c00000006d02500000006cb4900000006cb400, 0x8048040000008045200000008041200000007249200000007249040000007248240000007241240000007238840000007238040000007235200000007231200000007228c40000007228440000007227200000007223200000007218840000007218040000007215200000007211200000007209240000007208c400000072084400000072072000000072032000000071c8a000000071c82000000071c50400000071c1040000007148e0000000714860000000714704000000714304, 0x8241240000008238e00000008238600000008237040000008233040000008228a00000008228200000008225040000008221040000008218e00000008218600000008217040000008213040000008209240000008208a000000082082000000082050400000082010400000081c8c400000081c84400000081c72000000081c32000000081488400000081480400000081452000000081412000000080c8c400000080c84400000080c72000000080c320000000804924000000804884, 0x8627040000008623040000008618a00000008618200000008615040000008611040000008609240000008608e000000086086000000086070400000086030400000085c88400000085c80400000085c52000000085c1200000008548c400000085484400000085472000000085432000000084c88400000084c80400000084c52000000084c1200000008449240000008448c4000000844844000000844720000000844320000000824924000000824920000000824904000000824824, 0x8a09240000008a08a00000008a08200000008a05040000008a010400000089c8c400000089c84400000089c72000000089c32000000089488400000089480400000089452000000089412000000088c8c400000088c84400000088c72000000088c3200000008849240000008848840000008848040000008845200000008841200000008649200000008649040000008648240000008641240000008638a00000008638200000008635040000008631040000008628e0000000862860, 0x8dc8040000008dc5200000008dc1200000008d48c40000008d48440000008d47200000008d43200000008cc8840000008cc8040000008cc5200000008cc1200000008c49240000008c48c40000008c48440000008c47200000008c43200000008a49200000008a49040000008a48240000008a41240000008a38e00000008a38600000008a37040000008a33040000008a28a00000008a28200000008a25040000008a21040000008a18e00000008a18600000008a17040000008a1304, 0x9020240000009019180000009019080000009016240000009012240000009009240000009009100000009009000000009004240000009000240000008e49200000008e49040000008e48240000008e41240000008e38a00000008e38200000008e35040000008e31040000008e28e00000008e28600000008e27040000008e23040000008e18a00000008e18200000008e15040000008e11040000008e09240000008e08e00000008e08600000008e07040000008e03040000008dc884, 0x90c90400000090c82400000090c12400000090b91000000090b90000000090b42400000090b02400000090a91800000090a90800000090a62400000090a224000000909910000000909900000000909424000000909024000000908924000000908918000000908908000000908624000000908224000000904924000000904920000000904904000000904824000000904124000000903918000000903908000000903624000000903224000000902910000000902900000000902424, 0x91a22400000091991000000091990000000091942400000091902400000091892400000091891800000091890800000091862400000091822400000091492000000091490400000091482400000091412400000091391800000091390800000091362400000091322400000091291000000091290000000091242400000091202400000091191800000091190800000091162400000091122400000091092400000091091000000091090000000091042400000091002400000090c920, 0x92404800000092402400000092401000000092400000000092392000000092390400000092382400000092312400000092292000000092290400000092282400000092212400000092192000000092190400000092182400000092112400000092092400000092092000000092090400000092082400000092012400000091c92000000091c90400000091c82400000091c12400000091b91000000091b90000000091b42400000091b02400000091a91800000091a90800000091a624, 0x9246180000009246080000009245200000009245040000009244d80000009244c80000009244900000009244800000009244580000009244480000009244240000009244100000009244000000009243200000009243040000009242d00000009242c00000009242980000009242880000009242500000009242400000009242240000009242180000009242080000009241240000009241200000009241040000009240d80000009240c8000000924090000000924080000000924058, 0x9249200000009249180000009249100000009249080000009249040000009249000000009248e00000009248c40000009248a00000009248840000009248600000009248440000009248240000009248200000009248040000009247200000009247040000009246d00000009246c0000000924698000000924688000000924650000000924640000000924624]⟩

private def survivorWords : WordTable_B1 := ⟨32, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩

private def survivorOthers : Array WordTable_B1 := #[
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c9249248249149249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492491482492492490c8249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c8249249249148249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491c82492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492492012492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492112492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492212492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492312492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩,
  ⟨31, #[0x92492212492492492112492492492012492492491c82492492491482492492490c8249249249048249249248e49049249248a490492492486490492492482490492492472492092492452492092492432492092492412492092492392492412492292492412492192492412492092492412491c92492482491492492482490c9249248249049249248248e49249249048a4924924904864924924904824924924904724924924920524924924920324924924920124924924920]⟩
]

private def repPencil0 : Pencil_B1 := ⟨0x46cd93e997a1894f14ea1267fd0cee1fb9, 0x601ba654c04ac935c70640bc8160483867, [(6610, 0x100000000400000000), (63738, 0x20001)], #[0x3bab6f03b1a1903b088c0394840039313b03849b2035041d0331810031b25702e52a502e32e102d6af101e832c01e61e601b18e601a4b9501978b30186bbb01583490157a880154094012f8d1011f0e200f229600c8be200c824b00c7ab800aba390055c1b004835f0041a6c00120a1, 0x73d09b071a90a0706b38070627e06bb21f067426e066c1e1065fa21062fb1e06232850611ac1060dab50605ba105d73410569224054f351054882a04e207a04d0bf9048e22d047233104664320448ac604479c404450ea043bb9104382810426b1f040142503beba203bbb1b03bba3e, 0xb328270b04a930ae188a0ae006f0acd17d0ab51250aa7b4d0a63be00a448620a438e30a158da09812f5095ea90095ea4809579ec091c370091aa4709081d208e82c308db24408c198d087a2ed086925b08589f8084f13f080f31c0805be808059a607d426a078e86b076817b074833e, 0xf55a9b0f539050f1a2400f1a0be0f0e1da0e99b270e6a2000e2f0570df1bca0dc801f0dbd87c0d8ba0f0d37a9e0d282a90ce986a0ce93570ce93480ce91d60c8f0080c72b750c651040c4fa980c4f8c90c4c9390c423990c412430c12a2f0c0d24a0bddbdb0baf3890b5ca650b523ce, 0x1336386132a2e313112c012fe29912dc0d412bb37b12a19731278b28126f930121487b11f295e11c7b2511841ea117f016117a0b51175b8210c8b3b1088ad6106907f1041343103496e1002aac0fee0e70fdb0720fdaa2c0fd2c0d0fce3230fbba120fae0740f961400f761100f72b2b, 0x170797f16fa40116e9a7016e98f116c735016a809316840a6165b43016341f2163408816221a3161f9e815da3e315d8b7815ba29715928d3155e101154506415262b314d12cb14ac1591494a031479ad9143eb13143b25614350a713f623c13ee2541379b661376826136430d135884e, 0x1c0b0631beeac41be31371bd21711bc9bd71bb6af91bb11671b7d0781b2c10c1b1e0591b131831ace4091a912021a588b21a452b21a3db741a3a9dd1a2da051a2cbf119c62d1198f09d194f17c190928e18fa2d218d3acf18590c7182133c180aac718063dd17e718a17a839e177f8d7, 0x1f530eb1f3d35e1f32c101f0fb9f1ef63111eedafa1ec524c1e9e8f41e8cbb81e1ea611e1a9491e128061df2c131dcdc171dc1ad71d5e2b01d381471d310841d2e8711d170661d094021ce8c211cd6bf81cd69b41cacaad1c9104d1c77a9d1c691a11c2b1771c24c2d1c16a841c11ade, 0x22313cb22311cb21e23f221d40c321ceac521c916b21c412a21760b1217330a2172bab21582e2214d9e5212d04320ea1de20e89b020e239320c040420be42b20b09e2208723f2078326207690d2067042202690f2010b8f2004a301fd5c2e1fc02951f910451f78aef1f591991f5906c, 0x257d0e02525039251f8192515a5d250a2e024f331224bcaa42490ba9247e083246787024639172459207241cabd241b3a6240dad024039e723f78ad23d034023ce9cf23ccaca23aeb9a23ac95623998ed23942f0237b204235335923471ce2343a9422d583422c820d22c808d226711e, 0x298baec2959bfe2939ba82939944293040f291911229043e9289d98028938ff2870bbc285d814284dad8283580b2830bd2281f12f280443627c939727c392b277590b276f12926e3b7d26ac038265e3af265d227264399c2640119262c316261a01325e63c925c336025c32ea259f2f2, 0x2cd40f22c8b9c12c878922c75b6e2c758d92c11b0f2bea0732bc622b2b982552b928a32b750692b7128d2b4e3ed2b423b72b3f9ad2b0c95a2af23042aeeb6a2ad09142aca0aa2ab101b2a7e1942a742832a6f2062a62a172a2ab762a222b62a1babb29d61d029b41ac29adb6329988fb, 0x303a3d0302c067301dbcd300b8cc30063cc2fe33342faeadf2fa8b182fa3c072f96b0b2f8819b2f6ea5c2f22b612f181d92f0faf32efe83f2e8dc262e889422e6e9902e6493d2e5fbf42e5f94d2e51b3a2e478802e2c8ac2e250f82db98f32da11812da105e2d8e89c2d510f52d1bbb5, 0x34a4b6d347e174342e9af34113c433bf88233700b73367a89332c8a432ed12032e0b69327f3fa32701cd326a19632222523210b94321098931e19d831db1ae31b743531a984a31a2850319b2a8314b33930fd08b30db29130d202030ceb2a30b4128309309e3063c0a30563b43042972, 0x3827aff381c805380e0df37fc2db37bb384378e2c2376707e37603df37528183732954371521c36f49fc36e49a936e496436c52cd36771ef3671a2936229c635e68a235b4bef359ca0b358d05b358819d35863bd357d41f357613c35759f3350d86e350aa8a34e7a3a34cc90234bec1a, 0x3ca8c153c9b2a03c5a3103c503093c2c1983bd9a1a3b871f73b7cb443b1394c3b062453af13023adc2e93aacbc63a873d63a871573a7d9ba39c98d839c942f39bd28739b1bea39a4a0c3968825395ebfc392111a390d85238e1c0e38b018b386eb4a38600de3858a2a383a38338349b6, 0x40f0abf40e221340de3c840de0ef40c0ad44098090408eb65408ea20407109640030a03fb12763f213eb3f211533ede2dc3eb2c293ea41003e9e8fe3e7316c3e6aa9f3e6a8c13e659f13e531273e0393e3ddcad33dd49fa3d3cbfd3d18aa13d18a3d3d003563cb9bd33cb99343cb6122, 0x45bf8c845aaa7f458942445603904559a41454f3474548b5444bc264441541943ca1c843c38c443bf01243a8b8043621e0433212442fca3442c3b6b42a68d2426abe4423842c4233a6d421e9aa41f9bb941df1d441db98f41da03e41d5162418d83b417f416417538e416e15b410f99a, 0x4922132491e13848fc3e748c116f488a07d483b18848309a5481809947fd15047bd352479c02847999c047779f5477008e476437c475aa9a475427b4745844472ea424714405470e30c46d037746aeb0046ac01d469f0f64697118468f1654675411465e85a46041df45ed0c245c0158, 0x4cbf8e44cb74184cb0a4f4ca486d4c739f44c49a924c471ee4c462824bec9ed4bddbac4b8a2324b73a6f4b4b0534b479604b3d0074b2cc1e4b041154aeb05c4ac6aee4abd9854a7f2314a35a1d4a24a744a0594849f43f549f32c949ed82d49e3a3549dc00a49a7982498ca6749810ba, 0x51928225141bc750f19fe50cd9c350be27c50be0e850bdbc350aa88750a5032500b3cf4fff2fc4fff0014ff71dc4fe32e44fd99794fd138b4fb08854f933624f6f1b54f6b2e54f6312d4eeba374ee726b4e2982f4e0393a4dfb04b4df1aaf4d8698c4d7b1e94d7898e4cdea7a4ccba15, 0x55aa06055618bb551d84854f715254e69b354cdbb054bdaa2549389f548ebb15456a78543223b543036c5421233541cc33541b16d54028d053e180353b63da538ea73535e0e5533791153332235310bad52d602152c88bf52a99ff52a69e352578f0520a9ab51c9b3251c081a5195abc, 0x597c8b05955b36588bb5858703ff5844aae583f3a358238fc58228ca581f38857f883c57f70f957f022657cc00457b789157a5a51576c3dc57630315759420571c34257181c556fe32956fe02356cd2cc56719bd565e3195655146564519356173ba560eafb560b80956023aa55cab30, 0x5cd10fd5cce3015cabb8c5c4caaa5c1b8305be1a105bd81915bc7b465bc53085bb70d55baa8475b8e2505b6331d5b613d15b51c0b5b361955b14a795b0432d5ad5bf65ad10fa5ad02715ac52f85aa31f95a88aa35a7abb25a3b0375a2e2775a1181e59e01bc59c4c2259963685984a0a, 0x60ebb3f60b10bd60a392c60a114a6079275605232160521266046396602196960198615ff895c5fad82c5fab3645f89b075f7ab035f4b85f5f439515f4382e5f30a1e5f1f00d5ecaba55e4e3065e3e0465e1b8795deb9435de7b055de1b5c5da61eb5d642225d640985d4b33d5cd3184, 0x64e028b64d18a564bd42a64a989564a441264740896467868643194f6424161640f9b963e032063d0975637c178632704162f91a762d2192629ba46629a0b8628f0496256249624100c62240a862239fd62110c061c595d61a6855617aaeb61281a0611b1e4611421160ff03560f4371, 0x681db7e67f02b167dd3b367ae32f678a8e9678a39d6764262672d80e67291c967000cb66f92ba66ee80f66e49a266d9aa6668fbe5665d0ec66291be660dbd4660004f65e3b4b65d311c65d096365991d36567875655b25e65560ee655129c654637f654616a651339b64e9bbe64e99b8, 0x6bb90ce6b6abd96b5f9086b5635a6b320cf6b014236acba096acb4086aae9666a733b669fd1b769d0a1869c1b4569ba19e696c431693f2fd692e0ae69240db691b0006911a0e68f9a8f68f70d668f6b7368db0bc68bf30e68bc04c68a8a6368a0a536884986687b38a68772fe686a387, 0x70541c26fd13ee6fc82e86fa41d76f9938d6f668c56f2a01c6f0d4006ee7a256eb5b4e6eb0bc16ead35d6ea92586e8d2b46e7f9096e6f9a86e2abe66e078366dfebc26dfe3de6d7fba46d059706ca43c06c892386c751076c74ac86c4b9316c3499f6c2717a6be5bfb6bd109a6bc5141, 0x73ec28073b934c739d8e17396b557396a2e738e03373799c773542e67340b14733b3f0733b1b1732725a730eb3772d705672b902472a9ada72a78cd72a717e72a70657261a7d7257b7a724fb2471b6b6771b29db7153017712f0ab70f9c2770f983a70da8b47091abe708aba07087266, 0x76bebc576bba1b76b121676ad81576a5bd8768aace7655b1a764519775f435b75e121475da11f75b7aa775ae88f759b83d75908587583c03756f8117569b33755e3ec7534ad5752290e751514b750e91674df43474d312174c9a72745013374470977440b22742034f73fda8c73ee2f6, 0x7a8632e7a771767a750517a5cc147a420817a380b979e10dc79dbb1779cbaab7973c0679423ae790737978dda6078b5bf378ae2f778a739c7870b927846955783e428783712e77e0ab977d9a0177cd353777c9357750bf777348767733bbf772ba5f7714bd576fd22876e680276d5437, 0x7dd81fb7dbb3e17da391b7da2c0c7d959037d569cc7d4a9f07d20a4e7d0c3357ccc1237cc41ca7ca38af7c9f02b7c840297c810dd7c7d2867c7d1a47c7d1367c549457c4b8777c4b1bb7c2bb817c2b9687bf9a367bc72687bbdb727b0e3987b04a4d7b049d57aec94e7adf0a97ac3113, 0x7ff88b67ff811d7ff53a77fe92597fc795f7fb6ae77faab857f91add7f711877f692b77f541f67f530c67f148867f081bf7ef8a087eeb1d17ecd0f77eab41c7eaa85d7e8d8547e703157e5f9067e39af47e30269]⟩

private def repPencil1 : Pencil_B1 := ⟨0xacd168d92afe766278a39370c69b63754, 0x3fe38f474d6629133121816d48e6cc016d, [(535, 0x1), (779, 0x100000000000000001), (4300, 0x1), (5887, 0x100000000000000000), (6812, 0x100000000000000000), (7960, 0x10000000000000ff01), (10418, 0x100000000000010000), (11805, 0x100000000000000100), (20491, 0x1), (21829, 0x100000000000000001), (25211, 0x10000000000000ff01), (27280, 0x100000000000000000), (27303, 0x10000000000000ff01), (31613, 0x1), (36354, 0x100000000000000100), (41620, 0x100000000000000000), (42066, 0x100000000000000001), (51597, 0x100000000000010000), (53892, 0x10000000000000ff01), (54812, 0x100000000000010000), (55317, 0x100000000000010000), (55611, 0x100000000000000001), (57076, 0x100000000000000100), (62709, 0x17f80800020000ff01), (63257, 0x100000000000000100)], #[0x468af40447ac9042c11f0429352039387e035db7903351c1032b25a031e03602a5bb9029c3be026c8c4021933002003f801f883401b1024019f0ea0185b6d0185ac70185a7c0150028012b2e1010bbab010b8dd010b8cc01002ae00f20bc00cc39200bbba400b0324001c2bf00013a8, 0x75f01f0744ab0072821a071d8e906de14a06cc9a706cb11a06c3b62069795706979460694242067ca8b066a22506109f70600bff05e9b7405c5a9b05c3bda05bba3b057a03f056e061056d9af0555a200520b2d04f72d404e58e004d3c2804c1bcd04b48c7049d991049c9ae049c0b9, 0xab22550aa941e0a54be60a409390a0720609fbb5009fb35f09d38ac09d235c0984bba09790cb095308c0952b2f09200cf091801908ed83d08d391e08a81ff08670630866323086613708660eb081989107f1a7807ea0c007b880d07a8265079f18007960510782ada077bb36076d29c, 0xf8c2700f8c17b0f8c0f00f1d9050ecfa170eb5bd10e74a890e6981c0e5f3250e4ba180dc4b280db8a630d97bf50d6cbd80d4e4130d4e4070d4e3fc0d379980cbfbd60cb80750cadb4e0ca017a0c619d40c550380bbc3310b8241a0b7fc330b7fc090b7fc080b7c0ad0b5a1ce0aee83e, 0x13f384413e088e13b638713a33e113902cb138898413863f4137b20112db2b712d0bdf12d0a6d12c9b9b12c4bc712ab3b212989da11ff00311d381d11cc34111b8a3f10b636610b62e0108a18c10869cf1081a4f10800a4106d199105907a10440291032335101897d0fe90a90fd2930, 0x15d999515d826915b48a015a73a215a421e15a092e1590936158d90b15528fe1546ac41541a5f152e14d15213a6151b8f614d13ec14d121b14c63ca14b104a149913814911ed148d02314790e31459320145913414590e7144bc261445321144220c140b2231406af01405b5913f6c10, 0x19388b0191ca97191313d18db1fc18c904f18bab8218a9afe18a8268189d94f1892a8a1859b60183cad917ca9d617ab4241757aa5172b10a170eaf9170eacf170e95316c206716a7a0e1696b06169684716942d31688a6c16561281647adf163c31d1638aec1631a9f15f39c615e627e, 0x1d10ab91cf907b1cce4031ccb8df1cb33751ca81541c9f2581c409151c323531c2314c1c1624a1be10c91bd10541bbfb831bb107d1ba1adb1b3a0321b1a9931b148971ae58de1ad8b861aa393f1a918da1a888ca1a1203a19de34019cbbc919c902119c2ad819b114e196122c19592f6, 0x21c696921ab8a1219d05e218daf3214f367213a3572107ab52106ac62097207208e286205d3bb2030ad7201e96c200d99b1fe993e1fcd85c1f9a1211f71ae41f0c02b1ef80ee1ef12ac1ebb8201eb216b1eab9df1ea69261e9ba521e033f61ddd1a51ddc0a51d6aa4c1d652611d47405, 0x24f284d24e416f24df27424cac0c24a7334248d32b248d22e248529d24623de244e0f8243f17324391422435022240142a240141123de82f23d9bb023a1be7239ca49237a19c2316bd2230b1ca22c586622ba30e22b225b2299b1f22913a5228c9ec22682c02262a5e22418be21f3224, 0x284bb01284b96e2805bef28059b2280589027fc98727e336c27cf26a27b806a27a2a4e2799302279841b2793a4827809c3270d12426de91126af013269a0ae267e24d265124526480f4263a99a25e68ec25e397625dd9f325d289625b722d257b1a425661772542b9d250434b24f2a47, 0x2cb11652c8db152c5b1312c57b182bf19a82be51e52bc404c2bc2ab22ba6b2c2b989fe2b18a1f2af9b462ad5b952ab91182aa2bf72aa29b42aa28932a9c9ea2a6995b2a4f10d2a459352a0a37e2a049e929c809b2942053292d2e92929825291f9f828858f9287eb81287084628692f7, 0x313d8c1313a9a230c389430b933730b68ce30333c22f602142f3fbf02f2eb852f2a3cc2f2a2ad2efc0552eda0d62ea303c2e8d3b52e353e52e350952e28b652e2792a2e082962dfa1742df09e72de30082dcc2292d862882d54bf12d4da602d4c3ad2d278aa2d242c82d1a0f72d01010, 0x345288b340196333cdbea33c238b33bc8d53391204338c2bb3374a9533561a9331f887331d120331243533122e232f6c0e32f0a8232d412932b597832a3907326e376326505f32613e3325909e320c03731e4b3b31dab3331a8bfa3185a40315f81a3155be03141aef313dbf3313da9e, 0x383fb7a381806837881b63785aa63783351373dbac36dca5936d411936a9827361da0235b2b7f35b28b73582971357e14935729093568aba3553bbf35539b735539a6354bb43354842b354840f354840b353c91c3512a8735059c534fd07834f83d034cb4213487b3e347242c3457aab, 0x3b850503b6c8b23b4f0313b3013c3b28b9a3b288e63afec273ad5a6b3aab2be3aa83493a882733a70a223a5a38a3a4599e3a158b639f00f139cf1b939ba81b399233f3991958398830c396e3a13968371392833a390c31a38fc17938ec26438e215638df3a338b61bb3861a0f384db22, 0x401582d3feb28d3fcc1d73fc880f3f459603f1b9553ea61fa3e292a83e1c9ad3e0caaf3dbe9833dbe8bf3dbe8043d7191b3d691e63d623d53d498113d430843d1fbbc3d02a2a3cef8a73cc72833cbd9083cb09723ca99fd3c94b843c63bcf3c232463c1890f3c1011d3bde34d3bb8b17, 0x42d8a43427bb9e422280a421f1d0420b89d420a9aa41e83d941e5a0b41d8b2741aa1f441a73384194147418dad5417c99441790c241720b54159b73413c87f412f872410625d40ee92240e092f40b096140acb294098277408731b4075a574052a16404eafc40382c5401a96440161d9, 0x47013fb47012a147010c646ed40046dd8144695279469141d468292b4650a004620c2f460ca3146048ba45e4a9245d243445ceb8845972ce4575b3d44e5a9044c9bc044af1cb449e886448e300447b9d34426aed44240db441830f43e504143e205643d6b6143b6275435d2c1431e2e8, 0x4afe12d4ab68ef4aa429a4a9d8394a62a944a1187c49e829149c441c49a20fb498218249093e248e727148d2a3448b280548af1f14894c20488d4144853aa74851904484c8e84819833480f15e47ed03547e687147da9c447d985b47d29c94788b8947408074727a3d47213e44708a19, 0x4f5b9f94f55a724f509bd4f379d24f3141f4f19a934eba3a74de62514d9a34c4d5eb084d48bc84d4027b4d18a214d0b3564ccd9454cad3f94c8ea394c791324c440304c1732e4bfd8c54bf92264bd706d4bb72ea4ba22cd4b658ab4b58b124b5895d4b571ba4b452304b31bb64b091e1, 0x532b852530bb1652d606952ca2c352952f2528295c5260a15522923a52291e25229065520220a51f4af551d4a1c51cba8451c684051c0bdc51713b4515224b514a437514a416514a404510b91250c91ac50c781250b29b5508799d504a14850488065041ae74ffbb974f882fa4f7eb8e, 0x56d1c0156cc152569f1de5696a3756968a8568fb09568b30356650995648bf255f909a55e93aa55e289c55d0b9c55b99e8554c3fd55253b154fcb9654e627f54e087054a9818549c2ca5480a3c5461b8d544d060544006f54079b1538a3d3537a82a5361b19535932653533105353159, 0x5b62a275b558b15b460795b128485b023ae5ac89705aa9c365a9836f5a8f9a15a464155a0a2cc59e041959df9db59d397559b034259a68cd59948af595ba76595abed594e3fe5934996590002e587709f58679be58629cd580e9e357cc20957c2925575db9f572fb1157149b356d69a0, 0x5f2340d5ee58765edbb7c5ecd17e5ea53a05ea02815e9f9fb5e901bc5e8f2ee5e7e0b35e481975e272995e0c2b45e089ee5dd6b445dcc9e45dbea125da68095d4530a5d3c0175d2a1685d138f35ca8b635ca484b5c9b1145c803cb5c5a0495c2b9515c1ea3e5bff1c25bfc1c75b9b2bd, 0x640918e63df1dc637335b6372406632f950632d192632397c630319f62ceb1e62938f2623d1bf620f3af61af38c61741e0615680e614b08a61272386101a8c60d9b6a60c3b1360973b360971c8605a0d1601d1885fe38f55f5e4295f5e4125f5780b5f553995f38b1c5f389275f24236, 0x66fba1366f734a66ea35d66ddb6b66bb3076692bce667d880666cad66658b7b6651a106636a85661b16265f284e65ec84265e737d65e491765d58b865c32a065b235865ab2fb655302c654d85d654ca8e64c698164c68bb64c6800649a0816493364646914b643f144643342d64292e3, 0x6a2b8456a1a0d26a14b146a1290669e71f569b6b4569b42d069933686988b556988af16971002696cb4f694234769421d56942189693117f69240e468b2bc568ad064689d235688b8d86870253685a3c4684faa4683c0e16816ae667f20fa67d709867ca1cc677b8fc6763990672caaa, 0x6d5ea8f6d270626ced8746ce39f06ca0b776ca01036c9dbd46c9daa96c9da986c4ea676c0aba96c0a8d96c0a8c86c092086bb2c316b659136b400926b142bc6b0fa2f6b0e3ee6b0e1b06b0e08d6ae2a036ad49416aba0586a92b986a928e26a8e2b16a82af86a7e86e6a4ab0d6a2d10c, 0x7160b91713a101711c0a3710e37870d10c3707e3db7075b6e706cc32706cc0a7046b04703696d70269a36fd01f26f7a3e96f7a0886f7a0776f4b8166f48bb86ef31436ee30a26ec3b946eaf1dd6ea8b0b6e878836e78a6f6e543056e422116e2f0016e1610e6e0aa506e091c06d940b4, 0x767d418766993a764c2b675b5bdd75b0ad175a1b5e759f8157564a3375608d7755c2a274dab2a74bc3c1744daa3743913b7426b48741998b73eea6e73b826273b2a417329a327325280730933972d111072a2bc37263966725d18f7250873724027a72302b8720a15a7204c3071912e5, 0x7a4c3e87a3838f79e8b6979d122b79a6ac279558fd79269d1791f9b878f53c678939167884885788106b785bb80785218d784aa447844b72783c3eb780898a77fd39077fd0a677f033277ad2dc77a63d77789aeb7735bb7771d82677119f6770788f76e785a76e542276bf16776840d4, 0x7d5f9d87d559337d4a83b7d288897d27add7ce9ab37ca39eb7ca38d07c97a7d7c869867c4aa547b8e2057b8cb937b8c86c7b8c81e7b661007b54c237b410d37b398dc7af6c257af24027af180c7ac4b5a7a971857a93aff7a9396a7a7ab3c7a7aa5c7a7aa1d7a71afd7a65c177a590ff, 0x7ff28597fcf0ed7f791ab7f6fad27f548bd7f4742e7f37a667f159ef7f1092c7f048827ef73bd7ee79407edeade7ed22567ea38437e9f8577e792287e4d3547e42a0d7e391237e1295f7d90b707d708e57d67902]⟩

private def repPencil2 : Pencil_B1 := ⟨0x61b9b838424b02c5f7de5962d0064cd98d, 0x6ddb159742e504e3d7acd36fe1d180b056, [(2545, 0x400010000), (4424, 0x400000100), (6510, 0x400000100), (12151, 0x400000100), (45214, 0x400000100), (50771, 0x400010000), (53117, 0x400000100), (54994, 0x1), (58148, 0x400010000), (59786, 0x400010000)], #[0x45110c044a30403f21c603e92c503b6a0f0375080035f3200333834032697d030da2502bb2e302b686502ad0ff020f0ba01fe1c901fb90d01f832401f6b4601e7aa201ad0b6019e052015dc240123173011d82101183fb00e4a4e00db34700a4ad0004e1fd002ba7b0023114002086b, 0x83c9eb080101a07ea8c907e6b1607cfa0d07b0879078011b077582f072daf2071626906baa2a06ab99a0691b1b062240d0601ab105e328705d1a6205cc2bd05ba41405af3d805ab810059589105432ea053296d04f8c2a04f89aa04f888604f822c04f281504c886c04bb2430486118, 0xbbe3220bad94f0babc290b95b440b7587c0b5c8590b3a8a10b2a0d90b22b990afbbff0af61500ad48fd0ab5b3a0a7dac60a4992a0a3005b0a2a8350a2738209fe85e09e280e09ce11309b39d9096693d093802808f196108d03e908a442708a41b108a41af08a1b77088d04f0861ad3, 0xfa21ec0f7dc120f6707b0f431d20f2f3540f2d18a0f1e8430ef3a310e9aa560e6b9860e3715c0e2e1b60de1b630dae06e0d5fbe00d1728c0ceca740cd90ae0ccd2980cbc8ef0cbb3880cb73390cb71d80cb718f0c83a140c7897c0c68ad10c28b830c119dc0c001400bfb0fa0bf20d1, 0x153a0fc149abdf145d9211451ada144aae213f90a613ae87f1376add1334ae4131322213001dd12c4ad512c012e12971cd128ba96127703f125416f123928f12179a8116aa3d115cb5c11498251109bdc10e5ace10c180810beaab10a742d109fc10105da05104935210174150fb62e9, 0x18a0220188b06d18734351861332184f3c91819241181819c17fda9e17bbaca17bb9ed17bb9d017b03bd17908c8173e9361731b7b171d0a016f01df16d3b5d16c6bcc16b09cf16602e7165e19b165a0db16353681623aa7161d257160e1b415a881f15a520e15979851585a7d155396c, 0x1c333c11c2e34f1c278901bc09881bbdb6b1b9d23c1b80b091b671831b3f0f71b1f31a1b1a1011aff3a71ae925a1adf0191a3ea351a110121a0cbbe19e404719dd3a619c9b4819b8a2d19b7a9a199ebe61978a2f1944aad193b2f4191d1ba190112818f72b318cc89f18ba35518a0336, 0x20eca1f20e3b9f20d43da20ca9be208028e207e31020680f520668ce1fef3901fd1b231fba1c31f943bf1f8f8051f8cb341f8c3ae1f6d2a01f693a31f52bb31f383531f140611ebca6d1ea8a391ea7b431e301261e2f3f11dac3a11d513021d3b1b01d2a1711cba1f81cb4a4a1c9d999, 0x24de82224d8b6024cb24c24c42d724a5bd32493318248a33024593412434a2823a525c238c0a82334a892332088233108f22e2b9522dfb7d22de92522dd30022c0b3d22b50a7227baa12236b2a22032a621f836121e809721b989d217c3ac21760bc2169a402139be321153b22100391, 0x27d129c27a39e5279bbf6279a21527948552782137277809827644362761a52274a0d426c3b4526ada3026a408e268f41a267630d26673282664402263c875262d00a261e0e8261909925f239a25de8ee25c81a325b8244258d00d2556c2c255409e2541307252a3b624ebb2124ea2b8, 0x2bce9902bc50b82bbd17b2bb3a702b8ca9b2b6e33e2b6702c2b4ba342b4a0b42b452f02ae63862ae2b6e2aa03892a88bd72a478b329e307329c589c2988b5b296b8d329644192952a4528bd3662892807288b8f6286a074286190428392ec2821223281f9082817c222812a582807a0b, 0x2ec00f32eb02422ead9d42e9d3ba2e712112e630492e482542e2d2612e254032dfa32f2df4b9d2dd4ae52dab2032da23a52d818842d6fac92d562ef2d440f12d053f52cdabe42cd40132cd20422cd1ade2cb5c342c7d1de2c3dacd2c2ebc02c1ab6d2c0e3312bf8a9f2bf5bc62bf3920, 0x32773bb324e1ad323c96b31e610e31dc12d31da14931d10bf315a292315992b314a40a31453f0313928230fabb930ec8c430da9d730b59a430b3c1b30a39cc305f83b305c40630471393018a1a2ffaa662feabc52fba9782fa78c32f8f3872f6b9032f63a6e2f3530a2f268312eea1ca, 0x35c09ea35a021035941e4358d82e3589b2b3571265354fa3f3540b7a34ca27334b881134b190034b119e34a52c3347a1073478992343724d341d91633edbf733c02fa33a7b793382b2c337434c3336af5331d0ca3312bd532f0b1e32e130132ddaf132ca2a832c606f32b507832ab110, 0x3ab1c083a4a28a3a393cb3a262e639fa2d439e818e39943fa396d8e438f582638f428438f02aa38eec1c38a99303888c23387f288386938c37c7155377914537368a5372199437180d6371614136ae82936a8af636a187136a08c6369f26a364fc1336471f43643c0b362b14b35edae1, 0x40171c040041093fe80013fba8f83f662ba3f541383eb6bf43e664333e3d3d03df935a3df38943dc79b73db185a3d821643d6b3713d3388d3cbe25f3c9bb143c740003c729fa3c57abf3c559473c2d3513c0dbcf3c011113ba53cd3b80aee3b7d0f23b522af3b2ba673aef04e3ab5acc, 0x44e601c44d73ad44a0876448c23b44872fd4482278444cabe440b407440a063439da46437f27e433dab4433031c4313b35430736a43051e342fe2d242e5ac742dec2842aa34d42721c442619fb42618dc42458e7420c08141d899f41c139e41798c14117b5e40de2994078350401e0ed, 0x483839848060d0480540947fd2a447d617747cf83347af17047aca904768206475c90b47502d84726b08470cad646f8bf946ae9bb469c2e84691069467f963467d08a46630924647af84645b384645a1e460ba8145f53ee45e434945ad3054587a8545801bc4569a08455a0ab454e94e, 0x4b851764b4a9594b409d34b113124afd94c4afb15b4aceb154a7ab764a738324a5d9574a568e24a4e37f4a2f9d64a0608c49fdb6949ec31949ec16649e484c49a7bc749999e8498009a494f2b04942a55491b9b848f382348ea0a448a9afb489b30c486a264486812348601564851358, 0x4f4aacf4f450514ef0a134eefc304eeb8834ee01c54edd4324ed93fe4ed6a534e962014e8239b4e6e92f4e6733b4e4f9314e458184e33baf4e193ed4e0d1294da534b4d8839c4d7715e4d75aa34d7011f4d4fa0a4d0a03e4ce28f44c8111e4c62c2e4c142c24c118f94bfab724b9506a, 0x528b1e652663e1526083752308bd520b23e520720951c313b51b63e251acb9451a022e51858b2518381e516604b514041d5112954510043750bf28650bb3f250b3838506d062506aa60500f295500caeb50071fe4fd196a4fc697e4fb29794f962044f839c24f838b04f5c2bc4f4c91c, 0x562980655fa14255e7a4b55e5b8a55bf0d7556ea18555b1ae5519aed5503b8f54d8b1d549e4205472bec5471263545a8b5544fa6c543c9805414b5753fe8e353e79a553cb37c53b018253a924853a016e53690e5535d9f55335bb8532dc0c52ed3ea52d195252ccb2552c1a3752bd00c, 0x59bfa24599b934596f95f5957b705935a4f591a9ce59148c058f703958d417f58c23fc58c229758b308758940a2585f18b584f431584f29d584f0c758331e157f3303578bbfd57491b3572530b571e1f356fc86656df02456c30bb56a9ae0568695156683a0565b1db565904a564c9fc, 0x5cee2685c8e8ac5c623c85c5d8d55c591ee5c2fb8e5c2f13c5c238b15c104165bfca5e5bc88705bc3a595ba099d5b993d65b978965b532b75b509065b2f0fe5b2b9ff5aa2a385a8bb135a7514a5a708eb5a313f35a209f95a1c99659f6b3c59ef33759e62fc59cf1ef59c912c59c6c11, 0x613f9f2611132e60e3a5b60d60b760d209360be00360909bf608f329607b158606f34e6062ab960299985fd80aa5fc533f5fbdb645fb64255fb61b25fa111d5f8bb8d5efb1975ef490f5ed4adf5ed22175eaba215e7d84d5e35a495e142515dd80675dc4a505da62025d3ca7a5d2a8b9, 0x647628064350dd64218a96415a0063dcb6563ab0ad638113e6374877636d226636731163383b763348cf6329a1c63299846329816631ac186308ab262f2342628eb0e627e2196268afe62669e7625f97a623cb26623b8f0621d03c620e0e661f63dd61e92f361d8ac861acb746179846, 0x685940f681a2726809c2167e740e67db9e067d811a67d02c467bea7967be95d67be8ea67680366764804674c13f673ebe8673a9bd671408b67103e767081cb66f88cd66f09ab66dd1b566949916635143660abdb65d40e165a39c16593ba46552c1f650521264e6a2b64da81764c820c, 0x6beb1466be1b926be09246bbbb856b9510a6b7f0686b693f86b693d26b693b06b4d03a6b0207d6ace3786acc9a06ac62946aa19f16a9f8cc6a953066a14b0f6a131896a04b9769f502769e409b698a1936987b8b695e83d69069d168d385f68bc38068ab32d689895a68970536882889, 0x702113a70192bb70143c46fcfaa96fa00856f98beb6f929156f753276f7500f6f6d23a6f3ab816e739226e643a96e3ba756e1cab66de5bef6db2a936d9d21d6d8a1606d7aacb6d780e96d529816d4742f6d3402b6d17a326cffa916c8001b6c630646c613ab6c3a2d96c098d26befa7f, 0x73509a9733e965732585c731b3d1731a236730e3c272bab6772aab7572829a67279a07726631772661687248bbc722bb5971bb8be71baba271b5401719235f719214d7192105717bb4a715f8ec71359e271341b97130a71712c1f7710202070f628370b8c2670a6356709d058702e857, 0x76942c1767c3aa76552a5761f8df760595375f3b1f75eba8b759a26b758826f75819f67539aac7533972752c88275028a374c540574c50e074c50de74ae0487492c007481a5d747e10274673737433117740ec2b740da33740cba873be36273b227c738683073602ff735bac0735b860, 0x79d6a1679b305079ae3b479a08957999912795f94479543d47947a77792840478fb11978df22778b702a7867b6f77dc27677b213577ae9a177a607e7774187775e8c2775c41e7745adb774280277138547702bd976fea4776fe05676f20cb76f13b176ec16976cf0c576bd8af76b201d, 0x7df19337dee80b7de68457dd1a297dbd8727d89af77d7e9a27d372f97d2c3937d121957cd11677ccd9487cc20097cbc9c87c630d87c4fb967bb23e57ba5bc37b9e8417b9602d7b1f9d57b072dc7b010447af3aae7ad11da7abe4177a992b57a8937e7a689757a3a04079e7bca79df28d, 0x80001a77fe78fb7fce1e97fb487a7fa91277fa3a1b7f8498d7f5d36c7f440147f3cbce7efd3b57efb9627eea9327ee53de7ead18c7ea41747e8d9ac7e89b407e7b3847e5a9c77e44b337e2d0da7dfe1f07df405d]⟩

private def repPencil3 : Pencil_B1 := ⟨0x7b3b2b39c77bc8fd538b713334e3a45453, 0x41c7aa0f434e290730e39b7bd006401fbc, [], #[0x378a540359a3e031c2f902dfc3302d288802c441d0273b56022d86d0227bbc0213b15020724c020507201c9bbf01a7a5d018132e0162b1a01611ca015e12e013e399013608f011bad600fe01600c01f900ba07d00b18e3008019b005cb840051a9d004ca360048933003632d001b1a3, 0x70ea22070e31306d02d806c292f06a5b40069f41b06999cc068f2e306814140680a1c067822c06182af05d2c1805ab9780558c060547bdc04f68c204b6998045ea9e044f15f044d0ae04383ef043594f0430b96042abfe041939b0413bfc0411b6403e7b2403af2c3039917f037fba9, 0xb358480b1f1390afe2640adc14b0abb9250aa61870a8240e0a7622b0a5da8b0a36c2e0a1195209f19c2098d0a9097c984097494d0963054094b32f092033e091f81508fd32508d09cf08cd9e208cc00408af9f1082596407af376079d262078d1f207853b1077d39a07553780721833, 0xee710c0edab1e0eab1d50e871e60e850a10e79bb40e3e9000e38afb0e180d30dfd26e0ded1670de8b710dde81f0db34230d9cbde0d7582f0d450490d310eb0d28a6d0d282850d27be20d091290cea8ac0cd99010cb81d20cb7b2c0ca63080c92c1f0c858250c270920bb2aa60b84b5b, 0x13268211324b7d131f88113142631281a5e127c11b127a819126cb5212519c4124594111ea2e411b92511129bad112192d10bd9c910b79b710af3e5107bb74104fa691046052100134b0ff33820ff01b00feb3370fb98d70fada210fa28860f95a660f7daaa0f50b310f1b86e0ef8856, 0x164a8d1162e12816118b815faa3b15fa3c515ecc3015bb0e5159c0171574311153aa7f151b1e715070ad14da3d014be34d14b036a149a2cd1464c371445b1c13fb1d413d70d213cd1d0139b30913988f7138b09f1388864138230a137c0031372acb1361b0f13562391350adb134c180, 0x1adb11d1a873a11a85abc1a729d31a7203b1a5d3211a2914219f79e919a90b019868ba193e9fa192612018bdb8f188f320188412c185834a18550aa183b968183a1361806b8d17e03f517b43621764038174d1d9172833a16cda2016aa9bf169a01a16990f8167a4291672011164d2a5, 0x1d7eaef1d6caa01d65a2a1d2910b1d203ba1cf910a1cef8241ce03941cce15b1c98abd1c8bb861c753661c6a3fd1c4e25a1c050e41bff8b41bfd2b71bf721f1bcab031bbe4241bae87c1ba42251b998341b958601b80a4d1b5fb651b458bc1b3c9221b3109c1b094311b018df1afdb91, 0x21bba8121bb031218c28f212a13121273e721210db211bb54211534920fb08320c093820bf97320af33d20963a220741dd206533220252f1201902c20139ac1fd09e11f8c9ed1f85bd71f841231f330f51ee40431ea82341e5ba9a1e408361e3da2d1e3d2181df3a261dcd99e1d85aab, 0x2540c2b252824425273d424f206724f18a424db05d24c5b26248b80c242b98623d9bb623bd01823bb9b123a5bee239907f23979952377a23235c1d8235a96d2355230231facf2315b7022e182022e004022b0a9122a5af3229e2bf2291a9c22893c9226716221f8c2021d937521c58d9, 0x28a797228a337a286e9a628649172821a7627fc37727ee13727d130e27c589927bfba727bcbd62788408276dbf62740204273800126d504c26c024326a8359267d1b6267c8d5267a9bd266e9cd25d9b2a25bd38b25bc29b25b51322588348257e261257705125679962554b5a254e98f, 0x2c788c82c71b1b2c4d00a2c210e92c0d3f42c08a992bb43bb2b8eb672b78ada2b661192b550262b30afa2aaf85f2aad35d2aa4aec2a8d1302a770822a2b3832a110e62a0fbcf2a0ebaa29c603929c4ac929aa95129850dd2970307295d2b9294f8ef28fa9d128e992a28cda7128c4a73, 0x30a40c63093b013078829306cbe030452832ffd1612fd506b2fb3ac52f57be42f129892f0fb6c2ef12312ebdb8e2ea6aa12e93c102e93a962e9027e2e689a72e39ab62e1cc322e00ad12de4bd92dc3bff2db23972d9998b2d963eb2d9528a2d8cb5e2d681532d581162d12ba02cdf93b, 0x341e23c340ec3533fc3b533edbe633dca5f339180933793063368b04334b091334194e331d9b532aca8d32a7957328789d328681b326f0f63250abe3248a59322a0a2321ea65321b2ad321088e31e203a31a435f319581431892d4317a80e314da863137b0030fe1fd30b192430acc02, 0x37452a43719363371022436e601236babd8366db46366d166366139d3646b36361aaae36142ff35f09ce35ef41635d90b7356184b355321d352e2e73521c2d350b40734f714034ca1ff34c083e34ae062349900f348d2fd34871b83473b293464bf7344e8ed3449a4e342da903426b7f, 0x3ac98af3a3f2773a3db7b3a3b8783a06a0939d787739b305c398eac43989c12397b842394a89039270cd38ee19138da82e38d93df38b327c38ab05538a330d3897bea388e14a388bab2388a2333880a0838610ab3832252382328737fc3a537ee8f0379b34e377b34f37771fb37559dc, 0x3de324f3d8ebc73d7c0bb3d6725b3d319993d2f9ef3d290573d1686c3cedaf63ce9ad53cda2e93caf2153ca091e3c990b13c952a73c4c14c3c3693f3c3182a3c193cd3c09a0b3c0798d3bcb84d3bb32373b84b983b822f03b6dac63b3a97a3b153533afc27b3af38943ae82f73add0f2, 0x413531d41111694105b4140cbb0c40b1334409936040992c840969a04081c1e40441474043a55403b2ca40350fc402ea93402e8c140253b2400a1563ff309b3fc61493f701ae3f639353f4a00d3f471db3f340273f0818e3ef69ba3e75c133e2a19d3e29c0b3e263fb3e122803df7b33, 0x4425419440a97043fb99743d69ea43cac2243c894343b817943b3316439f23d439e822438e828437dab443321e8432c26f4328af5432401c42ff3ac42e118142e0a8842caa8c42431034235c0c422d04641fc00841fa90441ed8ec41ed06941df0dc41cc10541c29944174bab413d3d5, 0x47e034747d9a0747c49a4479cb43478d95947661ad4737121471b35546f122e46da89e46cbc0446c69be46b63284668a354616af24608a3245e124a45b83a645878584546bc4452e3cc44ffbe144e1ace44ceae544cb0c544c808044bd32344b22b1448828e447ca5044729b344672fe, 0x4c388964c2a2c24bf521e4bc636f4bc4a794ba83904b823184b778934b6541c4b623f84b5da894b5b3f24b510324b370b54b338da4ab8b584a9d0664a8ba1b49f8aee49db2e149d632749af1c1496926b495e9bb4940a944929baf491b102490b90f48f409748c119f488dc0f48748c9, 0x50b017c50949c3506c9d6503a30550398ea4ff93734fed1464f7492b4f3a0e74f301e04ed83d24ed08f94eca4284ec33804e9f85b4e61a724e3dc2f4df313e4dc7a294dad2e64d8c2984d82b954d6613d4d511e34d1116b4cfc1aa4cf9adf4ced8cb4ce51eb4cc71544c981584c68183, 0x552dbda55159a2550885954ed87654a3af4548e17754519f0543c87553fa2035385a6753719555360210535d8e0534cbbd5340a84530708c52edb2252db91152c7087529507a52448cc523b4175223a0e52108e2520007b51f73dd517e0e151550ff511387350e986a50dc8be50b08c7, 0x5924ab358a5ad3588d39f5882023587a20d585ea5858509f6584084758292685822c2a582223f57b735c57a30a757700e857482c05746114573b037572734557090ee56ce33b56caaa256bc260565d9c55640bcb5625927560680055d040155cdb6e55c821a55ac2a355949f755340fb, 0x5cfc3925cf33a85ce79c65cdf2e05cb608d5cb53445c9faa85c67b4c5c593425c3e2415c262385c1a3c05b858705b81ad95b5ca5c5b563885aa7c095a932bb5a5820f5a2116a5a1d1ee59dd37e59cdc1159c525759c485a59b199c599801d5991b39597e2d7595d240594b13a5940a00, 0x610f82d60bd31760b218c60ae2b560ae0ca60a9871604889560308f15fd791a5fd088a5f9b3355f65c215f622025f1c87e5f032535ee7b695ecb9ec5ea64265e73c1a5e6e0b95e641f85e431485e0b0505dfc8065df98fa5de495c5dd396c5dc50de5da90655d5f1da5d429075d3b030, 0x65fcab065ee17665dd171659f3f16596b89658d330651a11064fe43664ed97b64e2a7564c8a4b649e8076438915640c33c63fec1563a6274636b40362f0b5162da9ab62da3c162d0bf36255b6b620683561ed37261e7bc361c82b861c3c3461a7b686195385618fa82617122f616aa05, 0x69082c768e785e68e021968de3ce68a8242688c84e687f1136879bb96869361685fbd3684827a682c90d682b2d0681b21668043e867f422767e72ac67cd89a67a990e678c3576746a136741a0c670cbb766ef97566d9b7c66c1aed66ba3c866862ea66682dd66402e2662f15a66188d0, 0x6cba88b6ca40856c980d86c5c2126c4b84f6c442486bdb0c06b921e46b74ac16b290d46ad9a066ace1066ab74276a994256a8b0106a81be36a779a56a7380b6a6a0a66a5db9c6a43b196a423db6a371f46a2216e6a0b85369bfa0a69b23c269ae960698eafc69743ae6967b3f69678a3, 0x713f16371199f570d240070b28c47076bb8705cbec705332b70349c7701739e6ff802b6ff38986fdd0a86fc60616f8cbd16f56b8c6eea0fe6eba1856e8991f6e763b36e750c36e662ba6e419096e011bc6ded9e56de22926dd997e6dd09a16dbe15e6db82786d5e42c6d2bae86cd331f, 0x752da4774eaa1174d640574cbaf87493379745726a744d9cb744701e7443302743d06f743cb93740e1c0740dba473fc10873de29773cd38173a98bf734599a7323174730e1a872ec21472bc9de728f8a57266041725116f723e805721680272061b971ef3f9719a3a371768d671513fa, 0x78d81b478d199078bc3b078ad3be78983ed78932eb788a2dc782e2de782a98a77be03d777b30b77749fc776faa9775b31477498847740a17771f87476dc8b676b804476a517d766f08976641887642845764040a760f95d760196575c5a0175c499275b90cf75439b275388f375353e9, 0x7d879457d28b107d0938a7cdd0fd7cd5b127cd593c7cc483c7cac9507c8c2497c460687c44acc7b841347b661447afda567ac1bca7a9284a7a833877a723f07a669937a55a9f7a4a2287a2f9187a2c0ce7a1d91c7a1b0b27a188a07a08ad279c49d779971af7913245790ec0d78ff0b3, 0x7ffd8637ff49c87fe80797fb21827f701127f613c67f581a97f4327d7f403507f36a467eea8bd7edea6c7ebe8137e99a707e821f37e5d9df7e258f47e0a2957e0123a7dee83f7dc79fe7dafb6d7d8b9267d88b38]⟩

private def repPencil4 : Pencil_B1 := ⟨0x24b39ffd4b626894e000a83e559a1cf169, 0x34871c0ed19a839bf7f988aa29029259c9, [], #[0x2b292b02afa4c02ad3eb02a63a6026bb1d025717b02499a102052ba01d41df01c4008019d380018ab490166ba8015f87801503520132133011e8fe010e3a201049da00f61aa00f39c300dc07d00c92c900c71e100b31dc0090a66008117c005dadb004b3ea002ca16002ab020020425, 0x69cb570681259065f2ab06334100617a7305e715b05db0b605cc82e05ca35b05c906005c036705b011705a30ea0555882052816205192bd04c38bd04bdc01049196904868ca0429891040cb9f040436303f927a03cb35803b905e036330e0337bda0311bb602f30f902ec33502b62d6, 0x9e688409d6c2c09d0a5609c92d209bc397092795309000b908f61e608f1b7f08ca3b808af39908ae007089faf6089b29b0887a5d083f0cb083104b0805a8807f1bc907eeaf407da9b907d82b4079c3d7078d0430737be00713319070e3a306dc3dd06d396506cf96e06b49bf06ae011, 0xe5b3e10e459c50dab2c70d80a8d0d3914e0d0d0740cbc9c80cb08850c3ca1a0c3c34a0bfe81f0bcf3e50bcf2f30bce3ba0bc8af20bbbae70bb797a0b951bb0b938bf0b78c190b601100b4c0720b460470b260060b109920aff8d00aad9ed0aad1420a8121b0a718f60a440880a053a9, 0x11690a9114685b11088f210f2c1610f232810e107110aea361099bb1106e1d8106aade10540461031bab102280f0fff1950ffe9f20ffc90d0fe709b0fb9a860fa30290f7bb160f3330f0f06a970eef9180eecac80ee3ad10ede94f0eb506a0ea21b40e9316a0e77a320e6dc2a0e64292, 0x160aa8915d0201159f1a51592408158396415703b5157033f154eba014f622614eaafa14ce09814b58b0148b9d314891f6148023e14263ca14233471379b17136eb89136d9131320b2f1315409130627d12b298012a43531266bf012398bb12351b51217bcb1214bc511aa34411a4203, 0x19c633419bc10219ab38419a5a94198babc19849a2196f17e19668f1196190819492bf192d9f7192722418b7c0a187a3aa1872327185793117fba6f17f8a1017b7974177fc2e1758936174d38e17441d9173582316fb04216f90f416e593d16cb10716601a01651325162c303160dc17, 0x1dcb06c1d838451d580161d3108f1d229e01cf68a11ce015f1cb43101c7b2391c703ce1be3ada1be184a1bc93851b28a631b288551b030aa1aee2eb1ae21cf1ac51251ac13b71a9c4371a94b5a1a793201a6c0811a6b1f11a6aa4e1a55aa51a2e9091a078001a0714d1a01c1519f5c36, 0x217895221778e02164b1c213ba772131b13212a248211db56211a2ac20fbbff20cebae20c939b20acad020430b3203f0fa202fb9a2023c2820142351ff900c1fde99c1fde0da1f8a07f1f823bf1f63ace1f60bcf1f5c0ee1f360c11ef2a871eb129f1e81a461e418c21e0c9b81df31fd, 0x257505225249822518b0124f1b1524e705724d8afb24d5094249c8fc247dab1246c14b24353c72406b5023ed97223c133d23b324d238413f2358bd0234c02123330d42312258230229d22b9b9122b586922660022242a4222359a9221120621f919a21ce94021c89f821ad0c021899f0, 0x286f16728288cc28252192824a5f28170de280920c27d48d327cf3d327cd218278cb1f2779237276e41f272d99027158b72701b8626fd3b326f106f26cec0b26bb13826b042f267eb4d267e83c264a8f32643ac326338b4260b89e260220525fa9fe25f626025f434125edc1325e5073, 0x2c95b0c2c892282c6aae82c5505d2c49a252c12b612bb692a2b8a8fb2b7132c2b1b24b2b19a722af54222aba9682ab6a412a820652a7512e2a5c1852a501492a21b262a071c229c4a4f29b09a429a72ee29942dc2971a7b292cb6228f605a28c491c28be97828aca8128a6b822893979, 0x2fea0db2fe209d2fc507e2faa3042fa6a962f9e9cc2f99a302f8eb8d2f7a2cf2f5d9302f579c72f3ec302ede9ae2eb84332e9f1e52e8f1052e8db652e87a832e703bb2e56b722e388e32e24a082d730052d6b4052d56ad92d30a532d308ec2cdd84d2ccb8ed2cb483e2c9a1242c96946, 0x3382be6336baa832f302232d395132c632332ae193328183932683a4323c2b8323921f321e1e831d6c1231d4b7531cd10331c03db31bb1d531b112f31b022131a4032315f1d0314e8ab3137bbe310d3f630f497f30f0ab930e61f430bd97030b529c30b141a30a523430939dd2ff48ae, 0x37b78c937b2ad737b033a376baa737343ec36fcb3036d83d236b68e8367706b367594336528a6364f40336259ea35e001935adafe358b22f3562a4535459563526bcd352443534fca5a34fa88e3486919346515034548a0343c053341ec213410067340eb5433de1bd33ab26433a6991, 0x3b489543b3e9833b3e28a3b2fbf83b1e23b3b1a13b3b1282f3ac6bfb3a4b88b3a221ad3a1642b39abbe3398db83398881b3969c023964a6b395d3c13940187390daed39072af38d100438ab2073889831386c0443865a3138182cb38050ba37f23e837ec89537dc37e37d12a637c78d5, 0x3e439f53e1fa8c3e151943e099973e022c23d9b03b3d9abe23d73ab33d698253d5230b3d2e03a3d024323cf892c3cdb00d3ca90123ca38d93c862233c842e03c7dac03c6d2a03c66ac43c4407a3c3c9d13c370793c2108d3bfc9cd3be20e43be12ca3ba1b393b980183b8996d3b61c27, 0x42e816042d49ee42d0157424502442111c441e1bef41b100341a725541931e9418f040418b8a241492d8412f20040c914540c730640b09c0409a099406b4004030893402fb08402e36b402c0e2401785c3fdcaa43f360543f1d9113f11a623f01a7c3ed20303e88b213e761283e61b3e, 0x461536945f642d45ecc1c45cc0c645c1a7445af30a45618f845590274551177454abc64547ab745401c1452d0af4528a0944e426144bb0be449ba68447c238446d34544663bc4454add444f864443798e442e112440f068440806143f9b5f43d8a024390a714387a2e432b2544307c07, 0x4a121eb49e13b449df196498690f494c2174944922491324a48ea91e48e23684899ae248761ec4856959482a1a8480cbf747b723d47ad137479222247818894763034475cb71472b16f46ed8fd46e593a46bbb4246a9bd4469fc0f469d2c5466c18446583984634bd846223c0462001a, 0x4c663114c2d0774c238364c1dba74c172d34c10aa24c0a22a4bfd98f4bc88174bc238f4bbc9b04bb70334b770624b7433c4b681394b3831b4b322cc4b2fc1e4b1b10b4af31414aef2f94ae69984ae1b7b4ad49c64abd8d84aad3924aac2cd4a9d1b64a952ff4a8886e4a7614c4a169ff, 0x50b10ff50990c850962ef50690e95025906500a19e4fa1a5b4f7922c4f5a3934e70aad4e690154e4bc344e4821e4e404264e382d54e2fb434e188874e1437d4df89b14de3ac14de08c34dc719d4dbc2d44dbb2124d9b0924d6d4044d5a8494d4f80b4d0fbe74cffa9e4cc2b2e4c75379, 0x54c40b2548b1635438b6f5432020542f3955418406540e92953c121453800ac53521ac5351a505335295531c81c52f09ef52b631e52940a8528002a527840c524c2f75243c24523e95a51d596b51bba82518b29a518a3f95183aae51651fb51440a7512d04f50fb12d50ca04150bcb8c, 0x590e82d58ff02658ba93258b78bc589202b5874920584d3005831b9e5818ae457f397157db03557a52115748276574088a573089f5723318571e32957008d256fc3c856f69a356f49f3569c37c567eafc5671b07564e2c655f7be955db9ba55ada4755a280a554a2e654ec3de54d9b38, 0x5d529165d2287c5cfaa855cf9a675cf61f95cc6b365c973405c44c0e5c141045c1015c5bf72525be120d5bd22f85bc00965baeabe5b96b785b95a335b920585b8da6e5b5aa6c5b0f8cf5afbaf55af13485a9f98959c4b4c595a886593b229593734e59370e7592b87559262a959203e4, 0x60959d4608c91f60641e46060188605b1be60452846022b2b60163665fe5c0d5fbd3815fba2785fa2b315f8aadf5f671b25f49b225f0aa0a5f0127e5ee4a1d5ede91b5ec7b2a5ea28e65e9e18b5e961e35e89a3f5e670b85e6220f5e5a9275e44b555dc5a3c5da60565d9f1265d68b24, 0x657d8906575390656ea6d653cb7664c016c64b332d6414bf3640c28b63a7b7a63959fc636602c635e39c633203762f113e62ee25c62e906362d0b7462c533362b600e62b222b62b205162129a66202a2761a897361a311a618b828616fbd6616f0ef6134ab06128bbd60dc36460b4ba5, 0x6a9a1766a8c1146a5f8dd6a390706a19a656a0490069bfab669a13c269a10b5695420e694410c693f11d68f9a1c68f681368f0c1b68ea34667f4aa367e124967a29de679e387675b1e26758a9367460d166f19cb66d499f66a59fa666f2e9665e26965f2ab265e0b6065c3b5e6584c20, 0x6daa8096d953096d85a576d7cc296d58b5c6d3803d6d1a15e6d09b146d04bf26ce619b6ce21d26cde8146c9b1446c949236c5805f6c38bfd6bfb01d6bf00a56bbc38b6b864316b83c1d6b6ba6a6b533af6b4d23a6b48aea6b3d4116b3a9756b2c1e76b20b0d6b1c0806ad21556ab3a75, 0x70e9a4470e1a8e70a835170a68a370a0bc4709ca20708b86d705e3ad703b2e5700225e6ff52b56fd2c146fd131a6fa1a0b6f8b8836f898a46f713fc6f6f1586f050666ef817d6ef58486ef33d56ea98d76e78af06e6c0b16e5a9016e2c8c56e0098d6ded1356de7b3b6dc03df6db08eb, 0x74fc0df74f83f574ca88c74c7a90749c8f074932f1746e01e745eb3274579a77448897743887673b60e1735ca9173499db72fc3dc72d828f729b915729a34f7272b6c725ba407258251720d10a71e2b6a71d3bc371d19bc719e3f47176298716fbb9716814a71338e5712abcc70fa3f1, 0x785d0cd77b583877a9921778c186775bb5d775aa79774d0ce773cb88773b8507737bed770f39676d2ae176ad8f77695359763fa8076322bb761539d7604ae375ffa9975e3afd75db3a175d39af75d1b6d75cb98175a41347581999756f961754b373752a213752736e751fb7074fe89a, 0x7c7c8107c558dc7c4d9ca7c0c3fa7bf5a157bbe3ee7ba91d67b8b9b37b86bd97b7a3777b5d2047b4f9ce7ad0bb07a9d4237a9a38a7a9524379fd0ad79f3aa179f198c79e7aec79da9d779c334b79bd04c79618c4794327f790d3ac78eb8f578dc30578c43b278a383f788f859787207b, 0x7fbf98a7fb31ab7fa809c7f2884e7f238d67eee13c7ee68017ed9b127eb49477e78c187e121667de6bfe7de21c97dd83947da62707d9a1b77d7115d7d521487d493d17d2322d7d2090e7cca3377cae2aa7c9f0c7]⟩

private def repPencil5 : Pencil_B1 := ⟨0x301d0a38d9a3a6429409686185a61e7b6c, 0x794800375405a770119668787189743f78, [(21405, 0x1)], #[0x4229eb040234c03ee2b103ac0800385821035024503443ab03353fd031da9602eb1d1029d9ff029aae2025f1dd02480810226ac101f21df01e30ba01d623901c9a3001c7203019b0d9018f294016d017015bbb601273470120b6300b6b4000a8210005194e004fa0c004698500259ad, 0x72e360072440006d529206b592406aeab7069e390069c0f0065fbb8064098206019b30600acd05f304705f2baf05d710c05d58d605c603805b10bd057f33f054c1030542ae40501a1404f30f404cab3604bb366048dc1c048b00c0486b280486810046e86b045a98304530ae0437902, 0xac11a80abd9ea0a5d2880a0eb0809f4bc309a188d0986b0b0913856090f14b08f69ca08ef8b808db17f08ca81c08ab1a7086530d0860c0f085b22f08588150856b920854167084b24408218770818b23080a12d079e3d1078403307839730777426075e09e075ba7e0756bf30736c2d, 0xf761bf0f4f15d0f1e1ac0ec831a0ec7b830e8d35a0e8aa160e6b2900dfa3e00dda04e0dac4220dac0060d8895e0d7126f0d044120cefb7c0cea0920cdd07d0cac8580c9a2830c8f13c0c6706c0c4184f0c0e2820c0b8830bca1cb0bb60cb0b6da640b1c1740b04ae10ad116d0ac790e, 0x1224436121b8e411e619f11be9aa11b50b511b22e811ad0b011903221175b2f1164b68115f99c115eb8f1137b2411343871110861110faca10dda4910b1bd9109aadf10991e2108cafc1061032105508b1036989101833110171d30ff5a8d0fc295a0fa51100fa09950f9b1b90f83262, 0x146bb34145f95f1452bf21446aed1445c10143c3ca141abda13e93a513e8bfb13e685313e00bf13b49d21396207138e91f137a8b213781ae1340a3e133aa671338a6c133018a1309c3312c633012c287612ba8dc12b1a4a1289408127ba551275937125f38e125929e125826b1231823, 0x18bb9f618a9a27189985d187d994186ab19185009f1834bf017cf96617a79a01788b12175116c17128701705b3c16d218c16d03c916a8388169c3ac1693bb01674bbf166b8e216553d6162a23116279771609a0615fd40315f9a2615e312015ad8421580a0f154783114b7b62148d0db, 0x1c3e3771c2b02a1c0239d1bb390f1b823651b608c01b5a2f71b509181b483b51b390221b3003e1ad80cf1ad10c81ac027b1ab283f1aa6a6e1aa01511a8d03c1a6e9fa1a692d51a3187f1a1cb5919ec24f19eb90119e333319c935b1937933192ebcb18faba918e589018e1bb918dd1d5, 0x211037620e832a20bfc342053b4120492212034229201ca0120132dc2009a8f1fcd2a21fc3bdb1fad3c41f8c1361ef597a1eeaa9a1ee816b1ec187c1e9d9131e8891a1e7f9c41e2d0fd1e1ec0b1d7c2db1d468951d0d9111d03b671d011c01c9a1d01c6d80a1c5d12f1c5a27f1c4f1b7, 0x24e7a8624db26a2493299248cbf52484a5923b9805239234b238e27c237cab3237c3ba2354a25231713022ef0ce22dea2822d42c522bfaff22a037a2274bfe226212e2252bf4222b009221d29b220229721f122c21bf3e721a0af6218c424217e0e121793ff216b175214e00d21363bb, 0x2794bdf2769100275891d275313d2744bfc273305c2724ac027243c226f5c0526ed39b26e80a626d403926a894d26a72d726a52bd26912da267a36126649ec261a19725fd0f325c7b8125bf35c258910425871a1256db16255a386253aa1325390ad2526020251d27a24fa81d24e8132, 0x2b149cf2ade1462ad20242a9c2582a9b10b2a8f42f2a888e02a6eb6d2a6da0b2a5e2082a419fb2a3f09c2a3a8292a1a01329f589829ceaf829ce8bc29ce8b929b486429ae9d629992b4296d0a92951c27293a354292a80428d794328c7a3a286817128560aa2823b7b2800be227c6237, 0x2ff13b12f9c2772f57a4b2f50a0a2f259552f1194a2f1107a2ece3732ea49d82ea1a022e603d82e36b7e2e34c252e139692d8d9812d62b092d5d0432d5b0bb2d5683d2d4b4062d440ea2d37be62cff02c2c7b9562c7b4022bf9b5e2be7a982bde2d62b900692b6d21d2b5b03b2b3d139, 0x32d48b132d219832b9370327b812322a8f5321b25f31e8ad431d81cc31d208f31cc1c331cab3a31b882731b234f31a4ae33193c32319000b314f2b5312914f310a863310539f3101a7630d608830cf26030cbbef30a79b0309882b30948ed3057a3d30472ec302bb8c30048ef2ff9851, 0x361bb1535e20de35dd1f935c819935a9150359cb57358a9e53555aa335350f13530b2d35302c434e6c0a34e225e34df24734612d2340b02d33e5b9633d9a3433c5aba33b08b433ae1e333a03d2336730633659f73352b8a334c9f13343a22333cb42332e1c5332913532f1b4432d936a, 0x39f883439f185039e48d239d3a7539c90ac39950d0393c8d338f29fe38e512a38e0c1838bb22438b2b013894aad387e0d53877c1e386889a384b95b384821e37fe36937fc25a37d9a4d37cac20377036b3760a953757ac3375325637521ed374425b374143136eaace36560e5365036f, 0x3ea31f83e8c0623e82a403e16ba13e00aeb3dbb8493db1c1b3db1b353d890543d781443d6e0c43d48b043d36bf13d30b843cf89633cc51c73c88bb23c883b43c7717d3c6c0ca3c62af33c242f03c12b4e3bcb0113ba93513b8f9a63b8c8003b5c22b3b1287e3ac63ed3a623073a46389, 0x431fbea42c71fc4291916428ca4e427190d4250a2e424b1e1423c41941f503641be9c941b402541ab3fa40e21c840920eb40841de4038baa4028915401a2c940082e93ff30dd3fe10573fb28933fab8743f9912b3f8d0da3f698a03f5884b3f3e2853f2d0453eda31c3eb14133ea617c, 0x47351054733bb74731aea472fbc7472009946ee32946c8896468d119468b33246808f645f890845ee8fc459c93a457ea3b452027d4501826449a8ee4480a1c447e99b447a35644641be445e81b43ea2fe43e712243ba109438b9654387bdd437f2d343753a043634074349ade43200a8, 0x4b754154b3f9274b309e94af20874adb3a44ab58b64a888fb4a879d74a6f3824a6d81f4a6b0024a541624a48a2a49eb9ab49abb4649a33ad499f87b496b970496ab3e495b8c749500a44943afd493e86d48da15948b793448a299048910354860aa8483b84d47b305f47a880147770f2, 0x50da8df50cdb2050c51d950132a04ff20374fb7b8b4fa3aaf4f65bee4f0c8034eac0194e652654e4d32e4e40b1e4e202e74e0abe34dd51494da68974d2a1cd4d06bbd4cf405b4c9e0714c823a24c788674c2e8fe4c269404c03a184bd99b84bd82044bbb2544bb62c84ba529d4b8e18b, 0x55f1a8755e127355d8ba3558da79550e84054cc96854a808e549f11e548ebe854892f2545eac2544b8c6542d830541dbce53fdc2b538520e537b0a7536ea4353480d85344b005332b5852b01585260397520bb4d51f1bc551e617851a581a51a2b9a5162219513e30f512f1c650dc345, 0x58fdadd58ed3cf58e516158b296a58a8bf958830a558778d758744215869c1158612a15852bf6584b99657fe06057a7157577f248577e91c5778257574f9c2570fa0556ee05a56e62f156c0187569db13569c3a8567ea1256691b4565c184565728e562023f561cb2655f6b9555f4814, 0x5da040d5d96ad05d5d1725d3fab95d23a895d082b25cc318d5c981b65c942175c9083a5c5fb8d5c450e75c32a5c5c2c2b65c20b1f5bc51e75b6136e5b4e9e05b308a25b0c8f75b0c2805b041235aff9ef5a69a335a2533959e6aae59c5b755978a425954c17594ca9c592b16059052f9, 0x6037c2c602a04c5feb19a5fea3a65fea33b5fe7acc5fc81315fc63e55fc186a5faeb935fabaa75fa1a4c5f9e1f35f96b105f8ea365f800165f703c85f5eb435f40b185f243255f1ea1a5f121bd5edb80f5ebb01e5e979525e850e85e84be15e7f9175e6f1545e381e85de28e35dbf9f5, 0x63f637263a19a56389a1b634cb5d630739e630402862eeb3862a616f628912c625c399624d1bc62260c5621b0656203a4661ed18f61dca8b61d71a261c8aef61bbb0261b2964618e97b614bb536128a726117209610535060f815c60ecbc160ec05260e99c160d288960b60796086b98, 0x67579af673690a671e2ac6713b79670d0be66f9a5d66efabe66d5b5f66d2b4966781ce663623c66228a165f7b3765e11bb65df80865cf9da6582a71657d921656494765470f9651184464c411264b0a35648c107648b145647c22d6477a93644aab86433176642f9886428bd364212c6, 0x6a87a386a659dc6a5b2a46a4809d6a339d46a281b169e6afa69c282e699037869641866919a0d68a9a9168a88c368a5b0a6897c0968848b7685618e68539286850bd0684cacf684bb1d684b8ab681126d67fa26867eab1167b618067a439167a117e678c94167800d4677e41d6767a81, 0x6e4c0416e383276e2e2786e2bc1a6e27c016e0a3cd6e06b856dcc3ec6d798786cddb556cc4a616cc42e66cc42536c68abf6c3e1916c21ba76bff3be6bfc2506bee2116be3acb6bc6bd56bc63056bbc2f46b8b3cc6b808b36b311f46b08a526b0693f6ace89b6ac7be96abe33d6a9dbeb, 0x723990671db34871d8c2871cfb7471cf06f719f2ab7197ac77163317714329f71021ba70ca89170c6193706b99e7068aa57004a326fccb1b6fc308a6fc04306f8eb2c6f71c166f632636f628e96f5b84a6f4da516f0f0cc6ef3b646ec52e56ebe37d6ebc0c16e932846e92a006e8b9a9, 0x76139f27612b0376073f8760242e75fb01875ee30c75dd06e75d519275cd26975c092975a2126759bb9c754dad9752f0e674ebbe474ad437747ebb374344047428b9473a9b7f738e82f736d886736840e735fbae7350bbc7325bd472d184672a632b72a2872729a321728207572578d1, 0x78e38ff78dd41478d4af578a09147892085787888c7877855785e8fa784814878452fb782028a77feaa977f8bde77d642977a6a2077961b5779514c77752bc776abc077451f0772d266771f215771aad176d888476c72b0769c423768eb0e766ea74766c059765d082765300e76342a6, 0x7cca8487cc62e07c9836c7c878ec7c5e1387c19aaa7c121a37c051537bfe05e7bfbb717bac40c7ae19b27ab296e7aaf8077aaac1f7a740af7a6d93b7a660f87a593dc7a5034a7a042d879f042a79e3c3579beabb79859db7983866794a28c7935314790c9ee790c8c278fd19d78f91e6, 0x7fdc2ee7fdabd77faba707f9d8947f889fd7f5b0c97f0a8687f06b527ee33c67ece11b7ec7a1f7e641797e631257e5ca237e2f3807e2813e7e270a37df29a47dcd9427dad1e47d8c3f77d498cd7d280737d27a41]⟩

private def repPencil6 : Pencil_B1 := ⟨0x798bad350c8c4aefa744bbad8d66c23502, 0x24970fd6c9f9a93b331109f5d0a7e6b7f2, [(1450, 0x20000), (28691, 0x20000), (36508, 0x20000), (53590, 0x20000)], #[0x31010b030f38b030ea2502d5a0702d540702d532a02d532902c327402bb311029f24c0288c30027d24f022fa52022b1c6021936b021809f021726f01fdbdc01f918f01f828a019893401898fa011114a00f303700ba1c400b1a6c0096b81007f21e00613a5003e85500340d00018107, 0x6b4a5406873e0066b9450635b140623a75061004405ff25b05a835105a21ee05a08d4058f926057e96305740ff0553967054b0f605179a50514be405121db050a21a049a281048f202048c2d6042b267041b018040037a03f223403c987203a64200373a40035e825032c928031db1b, 0xa2400b0a14a8409e7b0709dd07909c9a2209c22cd09bc1d40991ba909840e2096a3650968aa7092100208cc2db08700e9086f0590842357083505c080f028080324d07efb1c07e336407d13d507b89a7078f2ab077b96c076fa480763b5a0753020073213b06e91b406d59ed06d5336, 0xc9b0ba0c8c02f0c852f10c8085b0c6b9e30c6701e0c589c50c4717a0c2c4050c2aacf0c2309a0c1e2f90be5bc80bcb3c30bc62700bc21420b791510b6e8890b6933b0b6629c0b542850b31a110af296e0adb8a10acc3660ab10d20aa72e70a92b3c0a84aa40a7f96d0a412680a288bc, 0xfd4bae0fae0880f9d0a50f6c3af0f6a9480f6a8e30f4606e0f443170f3c2b20f374150f053410ef5b960ee4c0f0ea7c280ea32830e7eb4e0e788080e6d4250e5d0a20e512c00dbebf20db71200d771bb0d581160d3f0db0d269b60d073300d05a270ce4c130ce21990caa32b0ca5404, 0x12d092412cd09712920b412600b81256a781219bad120787f11f915811ea3f911e5ace119dbd3116f874116b06d116325f1161c1e115ba3d1123bfa10e1a3c10ca2fa10b538910ac84e10a488d1088b5d1083293107e1a0106eb3f106e2581053ae21025ad0100e296100e026100791e, 0x165b36116513ef165023e1604b5f15f7a1615e724a15e32d115ad9d915a70c3159096915871f8157b0fb156a42a15698a91565094154eaed1542125153537314f7a4514a242e1495218145a1f114463b514443bd142aa9813fab9113ada7d139e39313170ee131401412e7c0d12e2098, 0x19b13e519ab8b01962b521942a24193522119152a018f705318ed87b18e22a518d196018bf83c18bea0418bd03a18ac273185a27b181f36317e984217df2b917deb5b17a4bc2178e18c178b3ed17792861765027175c118175631317439051711a61170c291170b1ca16fca801694065, 0x1e172311dfd9901dd899f1dd30481db736c1dab1491d9216f1d53a1c1d47ac31d3042b1d130711cbd8c21c991321c8a3fb1c7da101c7b9d21c429101c18c211b822061b388de1ad93531ad91301aa8bcd1aa5a721a342871a230cc1a1f2d31a1d96a1a180901a0489b19c3b5619b30ed, 0x21ee35921e13f121beb9e21b69ea218a824216388f215393a21452f6210205620fe8e620fa81720eb06a20d21be207f180203b1ba201d8d91fe1ae01fcb1761fc509d1fbaaa91f529c91f4e20b1f090511f038991efc3c71ed33371ec83741ead3bc1e8f9d71e4b1b21e421b01e2395e, 0x25fa3f325cf068256d8bd254d0ea253029525153da24f2ae5249039d2471858246d8be2460ac9245f07e2449427243d2e8242917823d9a3223d940823c08f523b040b237ec01235a015230f3a2230e87522e300622ca9fc22bd294228d901228b2bb227b33d226d972220e94321fd368, 0x2919b67290b3b628f089328d63d128c12f228bf25028baa5328aa2202876038286ab7d28670a0285e9d8284190d28282cc28208df2813a1527fdb6927e902a27b8be62790bf42773335271514e26fe8a826daa2a26c507a26baa49269513c2691995268f392268f137263c11426313bb, 0x2d753422d5f37e2d43a352d3482e2d0fb982cb10042caeac42c97ae42c251172c01afc2bd9a8d2bd7bd82bd0a2e2bce4032b943cf2b822dd2b55a5e2b159e62b141a42ae502c2aa80bf2a721e52a6d8162a2fa7f2a2e1af2a2c9f72a219b929c819a29c09522980bb1296cb882955915, 0x321730c31fd00131f898d31d111131afbe331a59fe319aa77315913830ef26630d72ad309606b3090ade30822032fb50362f953702f88b332f5d2ca2f3721f2f2e0032ee41fa2ea3abf2ea20cf2e9fac52e8c8cd2e6d8432e68c162e454342e3c9f62dfd1e82ddb88b2dd32172dc3402, 0x366b08e36599ad363ab2036222b5361005735f49c3359f2e13582bff35780b23568035353a2d93537b4634dc1dd34d513d34bf05a34b8a0f3462809345bbaa34498f03418a1233e4c1d33d60b133c201233ad29f336aaf333303b7331b25932b8b76326901a3251a76323eba6323b903, 0x3ad21503ab71413aa78e73aa18313a943283a842b43a6c1533a1a17939f0a8c39b49f539a38473955b5038e58e038d8b7138b73d0389dbf0387940038540403833081381cbd43809c373809b543809afd380330d37e30e537e121937bdb2737bba6037ae823375d12d367b0da3674022, 0x3f5ca003f423433f358453f121b33eab1613e888963e633e83e5e3fe3e5611f3e153873e13a8b3deb80d3dc8ab73daea6a3d859843d7ca2b3d418c73d20af53d201563d041963cea9333cd58ca3cc3b843ca03553c392e33beb2be3bbe8b93bbab1d3bb19f93b7ba093b710d73b2c1ff, 0x431e1fb43050ec42f71e042d823b42d818e42d417e42b21a242a395942a238a4293bcb42803b042719a3424b06c421d85041dc96b413ba304132869412129d4109b6a40ec3f840dbad840aa8ab40920c4408cb584089c1c40771aa406688a4054a7c40171cd3fce1fd3fac1223f649a1, 0x47c60f8475b9c8474e3ab474e32d474e324471783946c0991460319245f91ae45cb902456492f455910a455015a44f9b8f44c62b044bbc1844b440a44b33e2449a0e1448092e4477a9a445701c44402c1440192343c989c43c41d343bd0b343bc18a438e1ab438a1ec4342424433dafe, 0x4bca8664bae85f4b9f3b24b3d3a14b0f25a4afa3004ad03864a7bbe149e783e49e6b7849d983249c01b749bb21b496a0fe49662e949632c8492e0854916ad4490312748f9b9c48f23b348df3b848dc18348b6a44489aa9b488ab5e485d1714842b38482b8a447ffaff47f883f47de348, 0x4f4740e4f26acb4f069ce4efdc264eaa00e4ea01554e9c3944e782394e4195f4e27ae64e061654dfa8cb4dee9864de84174db41884d9d0ac4d818fc4d5390c4d259684cfd2bc4cf52294ccd8d34ccabb94cbe9094c9136e4c8c1894c450294bfa2f04bfa1194bf82974bf2ac24bf1340, 0x52ca14f5296092527c013527713e524f02d523e1b552180dd51d8b8251c6bde519f070519bbb4518b9815154b8551519f45124ba75124b4950d334d509e2c75098bbe50938ad5081c1a50798d150632335061a47505b34b5055b99503726350241e1501d2ec4f83a2d4f703d24f6d23f, 0x5751aea574599d5705ab156fabeb56ee1df5680b7b55e589555db81d55959c05582a9255823ee5576b90555ab7f5524c23551025154dc36254d231e54c6c1b54be14754b623a547f41154773f553e83fc53e717753e093953df43153c63a053bd1b85362aaf5357ac6531fa4652d190e, 0x5ac32f85abc9755aab3e95a971645a7c3a35a6b2d25a498ae5a461e75a413255a1e0c559e6194598b99e5988b3e597803d5955c2f594400c5941b1658cd13658c50f158c406058c2c1458a61a858528545850bc1584db3458053c657fab1957dd34a57da04657a3b4c57969735790214, 0x5e9e8a65e7e1215e699575e601125e2320d5e231065dfa01f5df30a75de6bf65d9d9cb5d8e12c5d5e4295d16a015cf13265cf09f35cd84125cd83015c9d3225c8c0805c1a26b5bfea9e5bdca0c5ba542c5b9b0ce5b8fa5d5b7e2fb5b759d15b2bb8d5b11b605b0b9a95b064365accb32, 0x62fac0962da92962cf01162c6279629430b61ac2f461a6140619488661550f9612415460fb8dc60e133a60dd18560c3b8c60b384b5fd93475fca3c05fca31f5fc14195f6e8f25f5f0615f5094c5f258195f213a85f0b8345efc3c55ef89045eec92a5ee92a35ee8b2f5ee18c15e9e9e2, 0x66f797d66f211b667c91c664e931664c1c1664416265ceb5c65cd8af658a80a6581255657487665248216522a82651291a64fb97464c690864bf98764ae05d64a6a2f648282b641f0d563fe84163f73c963f398b63dc20a63c49ac639f913639d375638630a63820c063529d5633c05e, 0x6b5722c6b532f76b3bbca6b1a00f6a9a11d6a992646a943a46a9014b6a019cc69a1bbf69801bf6960997691e182691b9cf68ed08468b395d68ab34f68ab32368ab302686a37968670a3683c2ac67fa2b867bd0b567b83e76799b08674d41f6743ab3673b083672fa7167130c86703a13, 0x6f1d0636f1a40c6ef91ef6ecf8336eb11706e9f2bd6e958916e8c2386e8b9bc6e758fd6e6ea4e6e69a286e6504f6e5baa66dc1adc6d5b2eb6d408056cfb2ee6cd63806cb20e46c1d88c6c1d3456bffb836bef1de6bca8eb6bc33096bbf39a6b94c356b8a9dc6b79bd76b78a236b68a6e, 0x734a20e734401b72d904a72d18d8727ab2c7279422726f8bb722fa2672248077217a8971fd1da71bc25671b49f071931c7716c2df712a86271182ae7115a0571150c670b726d7067b2e7066073702e97f6ff89eb6fda2626fd79c26f9db156f918526f778aa6f351bd6f290f46f2610f, 0x76e00f376d0bf776c1135767c30e767128e76439e47603ad775f00f775b5867759892b7597237758c3c4758b1667540bea751317c74f295b74eb34474a8a087492a427459b727440310742e37c742c32174210b6740a830740a04c73fd94473ec28873b394d73ac38e73a3b3973971d6, 0x7a3aaa17a373317a0c87c79fa9f279dc04979d704d79c407d793230f7931bcc7923a7a78fbb0478a5bdf78a331878911b1788b2a878698d67856bce7853a5c784f2ef78268e8781817b780326577fd3ec77d724377aa36f776d1e9775e24176ff30676f5bba76f208276ecc1076e6078, 0x7d40bdb7d0a1a67cf93dd7cf62997cefa7e7ce999b7cc03fd7c923d67c833057c7aaaa7c50b957c3a31a7c18ab67c07b977bfba697bde3777bd50877bbf2577ba936d7ba73127b878107b5f2907b2095c7b0c4327b0206f7afd8777afb1987af9a367af84067ad20647ab82a27a7309e, 0x7ffd21d7fedb9f7f8b13f7f7d19c7f6c83b7f523d97f3f39b7f36a4b7f209467f14b037ef00007eb89007eabada7ea9c337e658c97e2cad57e25bac7e258b77e052ba7df2a8f7dd08ef7d94c2d7d811937d481d0]⟩

private def repPencil7 : Pencil_B1 := ⟨0x20632e4a5499ae708025e1c3f000883701, 0x637cb6b9d3a88b97f7de0314b41c82c0fc, [], #[0x3c907603ac9b4038caf00384a8803551ed034a38603323430327a4b031fc0002f4be902f426802e72d2026cc1a02611cb02300cd01a0a0501a087901722d1013a25f01063d200e1a9000a04370080058006b27d006a0b30053c11003426400302d30021a8d00161db000bbed0001405, 0x83e3500822905081c09608182a507d520e07ca367078dae2075e1c4074cbcf071aa29071a89806ed83f06ab027068991106818c706258e905de41005d235c05c514b05c0c33059d9fa053f8d50516a8b050501404a733f04a1952048eaf60483215047ebac047c2c50404b9003fb1f7, 0xbad4210b98a310b5c0dc0b5c0a00b419e70b14b1d0afabe10aca0be0ab90630ab11820aabba00aa9bf30aa42780a9c2dc0a720d80a2a05e0a1b1480a129b10a102da09de30009d098409b581309a380f09648c1092b16b091229d090981208f0bc508db28e08cc86908cb078086c06d, 0xee8ae40ecd1d80eaba5e0e6d9430e529c00e4b4360e383190e349eb0e248c50e01a730ddd83c0dbc90f0dadb6e0d8fbef0d6d1710d572630d45bfd0d439f10d07b160cef1940ccdbc00cc49a40cc32a40c9a15e0c9491d0c7e22a0c5ba470c3db400c23a770c051200bdf0aa0bbc8f5, 0x11a9b53119708d118d96d118b836114c9ef114a12a113728f1106b9910e7a9110e1b9610da10010d425110c405710ba37210b8ba81091bfe105f075103a04310301151027b6f101fb31100934910071f60fe90030f9ea480f918cc0f632b70f580e30f4a84c0f282220f131bf0efa27b, 0x15721e9154cae81542a3a152d2161523ab2150a42a14fd255148d9e41488c0a148284f1478b771446a6f1424ac613d13be13b802813a20f613624281333b7d130b00012ef83912c01de12b3a111276209125f82512422bb123c031122c253121db12120d39c11da28711b9a1c11b1307, 0x19bca60199284119688ae196333b193d1f019211d118d180618c1b29189b958187a830184c1c81847a2618312561802a1d17eb83417d6ba717972f31796baf177c010175893e1744a23170f33416f7219168e8c016808d1162609315f693815cbb2b15c417515b921815b70fb159e8af, 0x1d470481d120a61cac9ab1c8b8d01c77a591c4e25a1bf242d1bf13151bd21e51bccc321bb699f1ba488e1ba31aa1b821891b62ba21b5c3581b362991b0cb8e1b029241abfa7e1abd2401aa83f21aa4bdd1a819c51a811191a6f26e1a66b541a3342419f92a719f093d19e72f819dbb97, 0x20ce84a20cd2a220cc3ad20c8b8b20c5b9f209723420361a620288542011b131ffd91f1fd31f41fc91ae1fb51121f853911eda9ce1e9f2f11e9436a1e822411e540911e4e9d21e22a9e1e120ef1e1038a1e0509b1dff2ca1dcd82f1dbc2c81d83ab61d822611d62c061d57b6c1d4f0b5, 0x23e43ec23b91c223b015b2386882235b2fe233e90e233e40f232d1df2323008230fba4230a83723082e323073da230606a22dc06022b3c31228d40122613e5223712d2227044221cabd22021e321e621e21d18502180835217e90c2165ad421243ee212100c211bb0b21072de20d529b, 0x26d5ba126bbbd126592e5260bb4625fca2725e73e725d1a8a25c6292258f8bf258c86b258116a2569871255baa6255784b254c8db2545356252f2e9252691424ff94e24d920024a3aeb248cb3a24719c3244c281242f246242e3e2242c0ee241d9e22406ab823ec8bd23eb23523e4818, 0x2a0789d29f920729f20e829ab12b29a598c2971b1e29589082952283294d10729260992916c14291093628fc97928ea1e628e126c28af3d42894b052884964286e0da28449b328412c0280ab6428041d327fe9b627af30c2799b372794ad7274abfc27488de27243ab272091826f588b, 0x2d32b8f2d2f3832ce74132ca98592c762422c75c042c4dbea2c3a4352c1921a2c012372bffa212bf706e2b963942b669ea2b43b592b3e84d2b3c0552b31beb2b1b0f72b14ba32b0d3262af7c192af629f2af3c152aec3dc2aec2a82ae603e2ac292e2aac8b42a9e27c2a191542a099b2, 0x31ea42230c41e13091140305211b301b0ce301714d2ff80462fe105c2fb80c32fa80952f7b03a2f65a572f3e9b52f388cb2f3842e2f3587b2f348ac2eb6a892eb491e2e9a93c2e970a32e490472e0d1032e01aa12dff34a2df637a2dde2dd2ddb9ee2da98f42d64a2b2d44a2d2d39c1d, 0x3663b2836544263634c1e35ff80735c38743579a6b35761c63552a71355131835293cd350b31134eead934d030234c91a934c79c134be2fd348ba443487c17348196f3449097340588733f12ef332e357331d17a3318a1332b7bd3327daee3272029326e27232428533216950320893f, 0x3a458fa3a37c253a1a95c3a11bfa39b31cf395d969395920c38faa7538f291338ee25b38dba4f38ca81f38c586238b2a3c38a7abf38763ae3870a9338600c6380281937f934737eaab037e341f37c718b3795902378c297372c1e03726163371405a37118e63709c1836a1132366c20b, 0x3dfb3143df6ad53dc8b983dae3f63dab9dd3d4d3c83d461423d252983cd70173cb716c3c97b173c7d1013c710fc3c630eb3c47ba53bf13a63be2a5d3bb73813ba61063b7e1953b7a8e13b6f2bc3b5f8093b579883b56bb43b069873b009ca3af30893adba543abb85d3a830383a5bb44, 0x40bbab140bba82409089c407c8bc404b9854040a14403701e40150403ff40153febbaa3f84aae3f67c303f3242c3f1e9fc3f1ca3e3f173e83f0d3f93f088683f013663f000213ef63653edd8023e8d08f3e7806f3e62b273e539223e403c73e3ebdb3e19b613e129443e0ebd83e0532f, 0x45ca2ab45a63b7459e07245990b2459505244d987e44cc335445fb79445116e44388b0442580443e40d443e3ac14386a2e4366b384353321430485b42eaa3242da18e424738d42053c941dcbbb41dc8f841d72d841cdb7441a835b419f01b419108a4165b704145bf5411c2b340f30c2, 0x4a2305f49e4b6949d3c2749a7c204946b55492f03d491bb8048db14548a826a489c3b6489b89f489b37c4890032484b816483413947eb0a147ce23f4775324475710d474c110472a9f9471580b46eb17046e3b4c46b6aec46ae8424657325463d8b7461d40d460d33345fb2cf45f7b9d, 0x4d1fa854d181684cfa9994cf797e4ceb2c74cd01c94cccbb94cbdb8c4ca7b894c911594c4f8704c4eb1a4c353df4c242e64c1e3954bf6bbd4be62ba4bd52cd4bb73064bb297d4b9334e4b8a41b4b6c1f54b5c9464b521804b263924b0b1a54a939b74a619834a4d29a4a329164a2a35f, 0x51c490a518b1a2511c00550d315a50bebb550bc161508538850290014ff88834fecb934fd609a4fcd3424fc0b0d4fb402e4fa481c4f93bd64f6c0224f4515d4f2e8d34ed893a4eb29ff4eae2cc4e9baa94e99b514e738854e2e8b84e27a954e210734e1230f4dd92434d6fa084d53081, 0x552531c5522276551db9e551a97254e2ace54a20f1549e3fb5487886547b8925470bbf5448045543d03b542d2f95418b7e53fca6653f83d053deabe53d90ea53d539b53bc1b053a7126536914c52eb17452daa3952c387c52978d252723e65238b0952050ad51fca5851fc82351f12ac, 0x5880bb15848b365838b2d581f3f7580219857da8f257c90e757c80f057aeb1057a5a4a5792af5574020a573b0cf57233e457151f256ce80d5699849569502a566d17f56219a1561327a55b50b95595c34559392155788a85577a36556f1cd554fc025540c1c5538bb8552e35d552912c, 0x5c7c8ca5c7abc25c542675c504165bf7a655bf12525b640655b3931f5b36afa5b28b4d5b16bf05aeba0d5aa19785a788e05a7686659fd1f359f138559d030359c71bb59c719c59bba1b59b91ac59aab3e599802c597b3bc5972a5c59469d759443ba59420fe58f700e58e3bd758a82fb, 0x60ed87d60ed0e560b19296075b4f604e3cc602d1866019a205ffb3755fe6bb05fbeb395f80aa35f72c2b5f71b0e5f4abca5f210c95ed815f5ed30b65e9eb235e919095e909905e6d1ba5e3b06c5e2eb205e1d8ba5e1d0615de80945dd59555d2b1675d19b825cc60bb5ca02625c94279, 0x64c42df64a210b649c84e647f8d6647b1d6645e156645c2e7645313b644c2f7642b33d64189be640e1fb63f333263ce15363c628c63b7bff63a6280639cb486383162635c8a262d91a362bb3a9620b8d961cd27f61c340b619c18a61631d0613a98f61258116114ab961123ce60f5384, 0x68a1a866879826685a1a06859c29683423067f8bde67d916667cf3c46796bb2679199a6754a1267259bc66fc05166f43f166e581d66bf9af66b79bd66a496566a491a66a31da668494f6659a016633b5e65f127465e59dc65d232c65beb1b65a0b2a658840e652b923651517764ee9d5, 0x6cf78c46cecb6d6ce62ea6cb61b96c9a3d56c9387a6c8ebc66c5ba256c578f96c4e9046c25a4c6bfdaaf6bde2ad6bc21fe6bc19936b578e26b32b526b1401a6a94bf46a26b6b6a0386769e8be369be09e69b0080699942f6988b306941b716936b5a690620268ea12768d30a468b5238, 0x70f499d70ec99170e487770cf36070b202d70970e47096951708211c7019a2c7016341700e2d670062046fda3686f8529c6f640206f3f2f26f1d19e6f1594a6ef10a76eecb786eeaa336eab0886e499306dde1e86dcba506dc42036db58dd6da19976d4b1926d418246d0ea846d08206, 0x74222c97412249740bbd973e1b877397a107384a70737522473690d773689a77351935732e99b73290a5730d176730497c73012fc72fe42372e7b2e72b1bc172872967269bb372682a0725985672162c371f540971cc37371b1196714c2cb713c9ad712422f71170a971131fd70fd117, 0x794e2f479483cb793c160792c9cc7928c03792232278d936378aa3c37890925788f0ec780213177cf23b77b930477191b87705b0176f287f76d01d976bd17376a41f8769c80a766e0ed7665ab5765a17b762f1c775deb9a75b12e075a1933753d94175302db751d12f74c52c4748508c, 0x7caa3087ca88df7c9f1ec7c95a0f7c729377c442ed7bfa8847bd11a87bccb767bab40c7b71ac27b558ff7b320337b18a947b091287ac00f37a97a4d7a630fd7a5834b7a3e2177a358647a2f33c7a23be07a1ac087a1315779ce34579b0a1f79aea2879a213479802aa7978ad0795fb0a, 0x7ff09477fea2e17fd9a3d7fa7a697f9da457f751d47f0b2b47f04b7f7e6ac077e5d24e7e4b82b7de00907dc6aff7dc51497dbe37b7d8c0c87d5c3f87d4b8b17d37c127d2a1817d2226d7d143627cef0ab7cdc18d]⟩

private def repPencil8 : Pencil_B1 := ⟨0x5f8a36d1959e8e540034e3a575cb6e1361, 0x211b2b5b14062db6275308ba95b61e4050, [], #[0x3448280335aca0324359030abbd0307b8302fc183029a1ab028cb9c028b9dd02708e1026f0f102661c502198eb01be9fc01aec2d01aa1d60199afa0192bc4017eb9f015c34f010092100f635200ec18500da0fd00cf12c00cb99000c0a9000b41f9008bb53007a9c000600f70041ab1, 0x7c186307a93a207a5b44077a199073ea02073e04f070bba506bf85906a9406066b309066035d063089805d535805b3a5b0532929052c140052489904d3ab604c7a3e04b7b4804932c10468aaf0452bca04389c90432bae042e28f03f532503e48e803c7184039733603613170352c07, 0xc8ea870c71a830c4cc1b0c4ac1e0c4a2710c238680c1fab00b0abcb0aab0840aa10b50a98a820a9896e0a8f98c0a7e1f10a618230a589690a443500a1abbe09e19ae09de07a09a439109952b70961c00095118e090e81708fbaf708dcbef08d72ba08c8be208b68c008ad108088b284, 0xf818d60f792450f58c110f2442c0f02a180ef8b270ee82590ede1b60ebd2220ea18410e8793c0e8390a0e562c60e540830e12c0b0dff18b0dfaa850ded40a0dde3150dd98690d9dacf0d9520f0d661380d3b32f0d388760d2f4250d22bc20d188660d071ba0cf8b6d0cbf3fd0c993b1, 0x14323c1141dc27140994d13ec36f139782413742fe1332b381322836131b84212f417012d599b12c340d1299c081299065128e9371271079124540f123888e122b84a114f3f01135bf610c20c510b600110b0bd110a7912108332c103f97410399591024bc61014b5b0f9fb670f9a9e0, 0x178641017691a1175da2c173106f170c31816f7bd416e037316c6a5e16a9a8d1687157166ab3f1665b87165e8dc16498461646abf15fb42915c707515b33fa158d3fc156a334155799615444321535b14151413014fc36b14f3b7114ef18814a403a14859df146b209145c0161445aa8, 0x1c652371c3c8d91c2182f1c1a0d51beda7b1b4e9911b0f37b1ad11d91aaa37d1aa8ba91a20aa91a108131a04b7a19fd86119debeb19d02c919caa4919980b4198504e198011c1964a8c192797b19171ad18cebff1893c2e186d85b184934618480a9181316317eb8fa17dd1cb17c5ac4, 0x1fce8b21fcb3d71fbcae41f7899e1f6e9f41f588041f3404d1f25a581f1e0911f1a8c71f092aa1efd1671edb8d81ed50731ec511a1e541b91e3121e1e299ff1e1c9981e0f97f1d990ce1d7ab5f1cfab1d1cf028b1ce79281cde0cd1cd79c81cd0aa31cae3b21cab0091ca8a351c81211, 0x23a22df23432f5231fb54230f8f222f01fd22e805f22db97922c800622c58de229db0f22500e9223b382221c971220e00a21fab2621f110321d31f621ab269219aa8e217da20217c83b214692620f61bd20f5bb3208088f206a093204924c204026d2010bd81fec0b61fdd8f01fd420c, 0x27ae08a279a8ff2790b80278e3fb27883bc272216126df39726bbb8626b401e26aba9926819bc267783c2645abd262d26e25e810b25e424a25e223225cf36925c10b825a4267254fb51250e8872503a0424f492524dc40124a32cc24962a2243b1ce243a2ad23d339423cda9b23a5c1a, 0x2c7623c2c49b3e2c43b792c242ac2bf00892be8b372b812e02b59a892b3b2d12af589a2aec2d52abdbf72aa626b2a93bf32a461a42a4326c29eab0429cc1de29c6263297614e29749ca2963bda2961a2a2961072295da1629378e4292e2bb292c16228fdbb5288a07428540da27faa9e, 0x3051b8a3001a8a2ff21ed2fcfbfe2fbda662f9e0882f8905a2f780a22f272562ee72652ebc2c72eb94312e7abcc2e5e0182e4b25c2e4397d2e1d1232e1b8562e080962dff0112dfcb982d701432d682eb2d5f04c2d54b222d4e23a2d4d1a02d45b2a2d4292d2cea4282cd8b492cbbb4d, 0x352e88d34ee0be34c4a363450aab344a8f434239a334230f933f09fb33abae1339d1cc3397b923367034332b2063328058331d11d32e3b1e32b80ef329c39332651f5323996a322611f3211b5531f3aae31b719231a10df3153ab830c996c30b123030adc3430a6aa530a407e307fbf4, 0x39328fe38e393438cc3bb38ae3e4387a1c6386838438658ba385ca9c38592a0384883238371e5382aafc381886737da03537cdb7737bc3de378d8d3376b141373483e371e90c36f896b369d3ad367304435ee82235c9bd535bf357359525a358b9003582857356f1363563ade3550ad6, 0x3ce99d43cd7a613c9989e3c95afd3c8a1393c649133c04b433bc49563bbf9513bb90453b669ee3b563b63b4fb163b3485c3b262e23ae5aff3ac6af33ab0a073a832b93a7e4183a4a31f3a1e0503a1430d39d88cf39d621339ba22f398eaf0398c3aa398b399396397639619e63935907, 0x4155945413e0004129aef41151b740f8a8040e32f240d687040a141540a0002408592e40841be40351a6402b0d240082273feca243fd3bb73fd38f53fbac1f3f50b063f21c173ed232e3ea513f3e2d94b3e17a513df99863db61113d42b953d208e03d0a3ed3d062963cf824b3cf21a7, 0x443fa604438ac54421909441ba7d440c12b43d229f43d00a643cb2b54390ad94366363434bbba4343805433882e432c8154321a1f4316c1d4313a5d43120a542f414a42d400342d2a5f427143542612414251aa44242b0e42400384226412421113341d7c0341d395441d2a014170be5, 0x4833c3347e1a7347dd414476fa50474f193473a1cf4734a234723ae6471a97c4709adc470187146fab6646f290546e51e446dc38946b71b44684307466e37246042e3460016845ed1a845ca0b14597bcd4586078457330345358d045099fe44fb0bc448aa2d4488901445b40e4448104, 0x4b0a3194b0829a4aebb884ada8ae4acf3a44abe9aa4aa92624aa49424a9bb314a999ea4a8fb614a521494a503ac4a3b3404a242174a1219549d010d49cc26a49ca42f49c836c499a880497b80c495fadb495f2e7493f0dd493e20e492bb8e490c94c48f5af648ccb8f48b138c483b365, 0x4f492764f410264f2d0404f050524efd1484ef29c44ee3b4a4ec83af4eaf92f4eac9064e400c64e0f2b44e0203d4dff8f84de9ad24dc1b744d5cbc84d31b4b4d302744d0489f4d040c84cec82c4caf3ea4cae3b94cad33a4c67a424c1e1d04bbbbd04b9bc244b6406a4b5eb9a4b4824d, 0x545e93a53ec102539a3df537d9e853740605360bb053419e7532384752c508c5295aa1528bb12526d82752542da52319d351f91a551de99d51c119c5151af1513cad45113a7750d2a5750c813250961d7508495b504eaec50181e95004a7e50019554fee2104fc28e34f654364f58c2b, 0x58bb02058b83a658a734c5890b6258838ca5853a2b58220b757f78fb57e6bce57dab2b57b61f8577cb35577116d571b2b35715abc56f49dc56868c9565ab9656522d3564632055a7ba35587b8b55863f2557fbf8557a02155682ed54ea90f54ce89754bfb6a54b609b548e819546a9b8, 0x5c2b9875c24b3b5c138a45bef2645bd31465b841fa5b7715d5b6b0145b55be75b5286e5b2542a5b0283f5ae4c215ac509c5ac3b115aa70a15a9a0ab5a490295a270305a203b859f61eb59dca4759ce29359aeb75599700f5990205598f8cb5981b0059350b9593329158df06b58ce37e, 0x5f3416f5f21a925f0f1f25f083215f008f65ef82155ede1d25ed7b1c5ec02215ea7bd95ea68d75e978395ddd1785dd8b425dd63455dd4a315dca18a5dc0afb5dac00d5d79c165d6d21c5d66b105d4b8c15cfe39b5cf615e5ce5aa65cb1a385c97a4e5c6ba035c498315c421bb5c3a8ec, 0x615d13e615c01b6146b1a61469d1612402a610c81c610315060efa3d60e78a760d695860cc89460c11e3608a98960832446073173606f390604c9b5604c09260281666023bd660040535ffa3b45fed8775fcf8085fb022e5f933bf5f7e2c25f7821d5f6800b5f603cf5f55c055f3c918, 0x653223365293a8652792464f1bee64e09b364b6c04648da98642e3d3641926863e20bf63c42ee639842663760ee635a30b635699f6350be06331286631431362f813562f2c22625720b62568626241a0062180556204a4661f3ac061e70c261df9cd61ddbc361c1c1361903ec6162b39, 0x6896aea68828d16875bf56871127685b3db6838051682616568172f9681388167f03f967db30c6781b1b677c01f67730e76746c02674207b670cc096682328666db23665627966389db6622a296619c0c6606a3f66013a065ec0a365e529465cd93d65ca849659ca1a65792d065520e5, 0x6c261d56bdbad86bb99c36bb1abe6ba40f36b812ce6b55be66afe2a76ae73476ad3ba16a94bdc6a7533d6a6e14f6a6b3246a349806a2eae86a0205e69e9acd69e511e69cca5569bb82b69b1977699b8126994423693e301693c34169150bb6910194690c98168bd85d68aabe168a7be9, 0x6f87a3b6f833c76f523856f51b026f168906ef28b36ee50c36ee137f6eda20a6ed81e26ed21e16ed0b646ed0b0a6e9d4196e0a0436e09b336e078956e0241c6dd08cc6da0bc96d76a956d5e8826d2db606d269526cfc1726cd51316cb22286ca92786c4a2b26c4411b6c398c46c2aa08, 0x71eb1b271d636e71d49da71bc8ad71b6bc071ac33c71a99977198886717b1477142be3713235e712c0db7124922711e848710f9ef70fb1a270ef9af70e3c3770e33ab70cb34e70bab68709630570798647031153701007d700305470018856ffba546fcc1206fc88e66f9f9c16f8b160, 0x75aca1b75a6b7875a0275757307c756d1b175383a775270ea752090e750d1c7750a2e5750691974c818d7474a7f7472234745b1f77438bf17433b3274183c574051d873bc8b073aba52737004b7356b08735699a73161f3730bbdd72feae97252af87248225723d0aa723b0a87223b5a, 0x79460fc793c9a978f81ac78e921278e415f788128878591647853a14781d944781142077f381d77d4a0d77cd39e77cc0ed77c41bf77b0acb778e248777724f774a037773923976f218f76b19c276b0281767c0a07662a9d76571ec76441b0762012a75eca4375dfb7075c707f75b5bd2, 0x7d5386c7d4180e7d3b8d47cf6ac87cbc2c37c8d2707c749147c7302d7c6cadd7c5c0107c2935c7bfb88b7b73a6f7b5a9f07b4d1827b433817b30a7c7ae5a977ac727a7abe95c7aa70337aa397a7a9615a7a523567a4e0ac7a4b2267a2aaf47a1939d79f7b2d79abb29797597e79613e8, 0x7ff5ad77fe61757f62a407f4401a7f2d0af7f142727ef21177eef0e27ee938d7ecea537ebd9167eb993b7e863307e7737c7e468257e440077e0ca197dff1107dce4307dc3b767dc089d7dc086d7d9c8bd7d75115]⟩

private def repPencil9 : Pencil_B1 := ⟨0x7ae533531c4027f5906218e87066ea6a64, 0x6abeb6a68361c7d845c4c2c1d1cfa4de39, [(13239, 0x100800040000000200), (27884, 0x20100)], #[0x41faf203efa0e036342003633950342b6e02d19f802bb8660284224025db6c02593d1023c33d022f2c30215c0101dd98a01d50a90185237016189d0144a2c0127002011e17700ed02400e81ae00e784900c538600bb1b00061060004d80c003609f002831c001aa8f001a8ea0010356, 0x80e91b07c7a86079cafa077d20407793cc0759aea075317e0721b3c071e8e907170200712b5a06fca0506fa43006c29d706b439b06b339706a691a06a1a00069b99a064936d063c14b061737005c424c0581005056d0e5050d91204ed42a04e5c3204c4b8d04be8f904932bd045e809, 0xc121b10bd3add0bcf2cb0bc51630b9c0570b8f3ec0b60ab50b31a5a0b15b440afb04f0ae7b8e0ae58440ae1a0c0abe4280ab30f00a768aa09b62d209a3a6f0970b53096c118096027c09591a409358e709170b208ea9ad08d195d08ac8110899250087dadc08598a308211b608200ee, 0xfec1570f880dd0f643e40f4ab1d0f3b2f40f381190f100270f038d10f02b520ee215e0ebf8cb0ea70d30ea23920ea21e10e82a660e550750e3c3a50e218950e1a37f0e0e1140dab18d0d888180d6c3230d6433f0d101780d07bba0cbb9d50cb9c2d0cb20690caab2d0c500cd0c1e894, 0x125d09b12593161250bc5124806d12432ad1229be911d58c2118d15f1186190116301a1158342114e13b114daf9114d92b114104011398bd112f0c1112584c11252a111083e710f737b10f108610ba17a10b41c71098a0f1093b67103f835103ba75102e9101026bc9102413810209ed, 0x17b839c179f0ed172c9871723b4e170c43716f800416aa0e81697aee1673021163601716348fd161f180160f0e215d007415c3b2215be90c15b2ba0154d0c91531b6515273c814a9b34148f1f3147930e1442ad3140526713c4ac213c3a3d13b4299138834713420b612892ed125d923, 0x1a871af1a609491a5034f1a48a5d1a4102a1a1e9b51a0daa81a06a7919ef38c19dbc1519dbbf919dbbf819dbb9119d490219d0b2919ceba819cc29219a19731986a461978c2619461d019430a7192a16f191f82818df35918bd90e18b6b4a18a7aaf186090917e209717de1be17be3e6, 0x1e7b3641e742fb1e351301de10c31dc62631db90931db7aa31da0b0c1d84a3a1d7c1e71d5cb0d1d3c3991d392e01cfd8701cf30b91caa0b31ca92091c9908f1c732221c508b01c392d01c1f8341c12a4b1bf51b81bb02cd1baf0841b72b6a1b710611b6e1cf1b51bdd1b4f2d81b3cbc4, 0x221d27121ef21e21ea92621e333921cd9e8219f04321998f72177a82217587d216894721551502139abf213114421241012097a9f207ba97207716e2052288201411c1feb3c01fe8bfd1fe7a201fcc8e11f91bca1f822411f5213f1efe1f01ef2c0c1eee3b61ed9afe1ec18b51ea4253, 0x25a69d22571247256384d256324a255d07b25261d325073b724c0b1724b832f24b5b27248d2a7243b412242f30a242e87624191dd2418ab22404b2e23ec2c623bd02923a4c19238e424235bb2523422c52320ae322fb12022cd03e22bca0222a78de229534b226dc1e225716a22398af, 0x299aaf5296e13d295eaa9295ab8a290c0e028cd33628818b8286516628563082843bc72830b9f280d890280402c280095427d93e827b69c3276d3e22762b31275c9f926f8a8126e0a3026c191d26ac8e42682ba7265585e262aab32602a2a25f306725e9c0725ce10f25cca7625c2191, 0x2d8513c2d781292d068542cf70d82cc029a2c8b2f82c72b742c080522bff9962bfa8fe2bdc9652bafaa42b9808c2b7f0712b7c0512b19ae12b0aa602af800f2ae68f12acf8cf2abd9f72a733872a6fb5b2a5da1b2a5421a2a1425e29fe3bc29e4a7f29e206f29ca40629b435429ab384, 0x312a90d310e0a1310b333310417b30c093530b9221308b32b306c94e305495b302e9942ff6a122ff042e2fefbd22fed94d2fd14332fcf9412f62b3b2f369ba2f0f8a62ede9222ec21822ec04252eab1362e930532e7dac42e6c9372e13b752deeb882de13b92de09c22db32072da105a, 0x3495ac0348f21c348601534779e93462bc23462adf3450945344e882340f04233d4a0b33c435c33b3bbb33a7c23338ea6b3373ba63359b553310b8232cf38932a98c6328789832772bc32442de323212c32134143202a5b31de9f431a68f3319e8003193a8c3172b7631469843145a40, 0x3876b8f385e1a33855231380906a380697d37ff22637d480637b2a3237a5b0f3790939378f26c373ba3937200ec36fcb0236f211736de09a36c029d36963df36763cf36761273676125360a3bf35fa2253592bff3589814357fb793571acc356526e355802235080ac34d592e34bf161, 0x3c468593c2604b3c0c39e3be93353be22453bc50c83ba3aae3b71c1a3b639f53b438e33aec9ac3adf98b3a9cad53a832733a468133a2eb9639c8bfe39c59ef39bd00739a610039929073984172395f2a53957a34392cb21391e23b39070ca390106c38f80c438e2ba238cb9d138a59f6, 0x404bbc63fe588b3fafc163f9c33e3f910e63f8f2103f5cc103f480783f3f9313f1eb803e92a803e450ce3e291523e218013e09ae53e053db3de31703dd40563dbe3b23daba543da597c3d943263d8ab1b3d4d1333d401cc3d2c8723d0c97f3cdcaab3ccfbb33cc42ce3ca5a493c91036, 0x43fc40543f6c0243f09a643bb84143730d643552da433d313432b285432741f431714c42f6c2242ef82e42e82cf42dd3dc42d314042853b0424288e41fe41841d228e41c131441b90ae418b1bf415e0f641430964111366410d25241081eb40bb41c40a28ad407e1fc4063a01405423f, 0x47f1af747acc31478a1284761ab7475c103474591f4731a74471881e46be39346b910546910a446850df466f1fd4657b9d464c3f64634371461c0874619400460340846033854600a1945b5b5e458e01d45751a9454e3a44533aca44ed99d44c4b7a44b7bed445305b444c9c5442dac8, 0x4b7a96c4b173cd4adb4344a9fb284a862274a860da4a842774a760804a6f98c4a2f3044a183ac4a10a2949ffab449f1a3649e8c3549cc03c49bcb5849b296449ae02b4987be54972b19492709e491199c490633848f58f448db969489f8ab4871c044845850483a946482b19748063b1, 0x4ee39e64ee30a54eba33a4eae98f4ea2bd54e9c9a24e96b304e67ae74e38c0e4e19ae44e0b3014dc899f4d5e9cd4d403324d3f8f84d39c1b4d1d10a4cfd9d84cfa9ea4cf81c94cf738b4ccf3ef4ccc1064cc885d4c3c9854c231814c070c04bd124e4bc81ec4bb04274ba88f24b9f8ef, 0x52b0a3c5290a84527e87f526c155526403952470775221411521b8255212aa651ea88d51bc16051490a0512d1cb5113b2c50dd0b150cc3d850a49db50a3215509e1c6509d15a502895c4fe61884fdb1744fc98a84fbc9e54fa731f4fa68084f9042c4f568374f388234f36bd34f3293a, 0x5651a83563e03356321de55fb84555f797655df35d55b486855b1293559223e555faec554826955371a8552731e55243f055213e354fe98354c90fa54c880b547c05554272e6540ebd453e037353c735753bbbf553bba6453ac1ee53710c7535aa55533f1bd5332a08532910b52f3305, 0x5af483f5ac520a5a17b2a59ef0bc59e431059d426859c71aa59c389c59bc0eb593c9625934298591cba358c394358beaf05840363583b307581015157c427d57a70c557a6a8b577e15657623fc57291e25709bf156d79d456cb8bf56a7bf356a506e568e8db5673270565d351565aa72, 0x5e8dbe15e764215e6fa145e5b9e45e57afd5e350915e321135e1e8735e08a565e03a585deb0885ddaa615dcf37e5da81ff5d49b495d1db185cd141d5cad0625c992f15c842135c823775c499b75c339085c0f8795c0d9a75beb8895be92d75ba107e5b8c1d95b8301f5b7629c5b66179, 0x62849c162758b7626114862598306257a166237a8a623027b6229085620314a61e01d661d63eb619b9ca618b8d261771fe61463ee613c18961288d7610ea2e60a196d605b345604dc09602bb7c6023a385ffdb695ff71985fc00465fa39115f7e9675f589935f4fb945eb392d5e8fad1, 0x662194265d704a65d623365d4afc65cbbda65cb86b65ca2ba65ba97565628fc656019e655093264be8d064843de64572f36450a7a643b26a642b34063f605f63d5a2f63d1a2b63ad0d463979c063573a96356ad4633940d632a812631f0dc62f434d62e6b1262ca42962b922d62a63be, 0x69798ff6971aaa69668996953c2b694b832691bab1690a82f6902a1f68fcb1a68fc34168e0bfa68be9e368b53ae68820a2686e3af6868c0f684d19968313d667bca9b67979246788ad96752092670521866ee95866b6aeb66b59046690831668a1df667b21d66703b5666c27866258f5, 0x6c0da036bcab006bc42286bb7b4c6bb11866b9a05c6b7d42f6b68ac96b5c2ff6b5894f6b3d3ea6b172ac6ad727e6ad13376acda0d6aabb816aa31b36a9608a6a942b66a8e83b6a7a07a6a681156a5e2ef6a51a596a1e36f6a0a05869fb01669f219b69dec0b69ca36069bab6169b200e, 0x6f70a896f37a966f3340a6f222876ee511e6eb73246eac81b6eaa3c16ea0adb6e62b116e442516dc23fb6da625c6da384e6d9d4136d9a1b96d622066d4b07c6d2783d6d238ba6d1b3d06d074366d039f16cfd2436cd329e6cbc8816cafbbd6c6d9c46c643a16c5835f6c54ac16c38257, 0x74bcb837493ae274823d774808d97460038741b12a73f63b873d81c873593d973349b4732f12f731c26d731b21772df93e72db34372bbae8724f22372322b971c006471bd1a07173a947169af6713c159710ab0670e504770dd3f270722c77047b687033baa701b3c3700e1956fc2b20, 0x77dc40377d2a4f77cc80d77bab7d77943ce775f9da774f3627737953770416b76e52b876dd0487699134769203a768f9b2768f36b767e02676763157660810762639a760301975cd3507594a4275870fb7566aa2752c0cc75262d6751f1fb7516916750abad74fb1ce74ce29574bdb03, 0x7c05b787bfca487bf7bab7bd0a907bc93e07bb03467b941f27b433907b408bb7b118657a87bf77a820d57a4498e79eba5f79e03f47966b7279503487937a4d7923a9178fcaa078fa96878f01e078d226578b31fa7890b097870262783828d7820ab078181a1781408378073cb77f79bc, 0x7ff602d7fe0abe7fca01c7fc63987f961217f6db0b7f251717f089927f078b47efdbb47ecd9bb7e990637e7d2bb7e47a117dd34177dcf9dc7db68be7d9700a7d791ab7d622447d3f9a57cc08037c2cae97c13a35]⟩

private def repPencil10 : Pencil_B1 := ⟨0xda81f46159406ba9267f940440c84a2d7, 0x40e9aeb2016aaa285352914b11d586b6a6, [], #[0x3649ca035f17e02c89dd02bd87d02aca8502a3288028b22e028536e0268b14020f94e01fd9f501fd89801f3bcb01c8abb01a61a3019915d019629d0158b610140323013c0a201160b70112080010e0900106ae500c195e00bb86300aa1d4008303d00499920048a8a002e9a90018336, 0x7488a307433bb07369ae070a9c906bba0e06b805706ae2280689ac506842fd067e2bc0665ac306602c2065d184062240205f431d05e339d05abbbe05abb9505a1bb905660d205449210533c2c052629e049d86904978b1048a8c5048204e04281a703d387e03b784303b290d0368422, 0xa139b50a131060a129450a10bcc09cab9409bf0af09b9293099d287099996d0984c280955b85092513c091f0f00909b6c08ec10308e807408e789d08d09c408b809708ad01408a48a70850ae00843026080ea0707fb17707f682107c1bd307b841707acaa1078037607572f40751045, 0xd620b00d5ca9c0d3230c0d302540d14bd20ce22db0cdd9860cd8b4d0cbfa110cb04150caf1100c602d00c3e0e80c162090c101c20bf2b080bf00ac0beca3f0bd5b9a0bcf3880bbb2b10b8c3190b7ebad0b453dd0b1e2080acb0710a9ca3d0a7bbf20a71b5c0a7097d0a681c30a45083, 0x1120be3110e8c610f52c910eb8aa1055c1d104d8671036801101fa5c10048d70ff29f70fe6c1c0fdc0d60fc99b70fb2af20f973f00f6b0940f3d37d0f3c10c0f2a21d0ef90470ed73300ea71140e731640e3e2450e3a9240e34baf0e34a7a0e323670e1fbf30dac8850d793390d6535b, 0x14d8134148900e1453077145014c144491a143b3861430b98142625613f61bf13e50ee13b311c13b017113a9bfb13961d7138b88d138b11d136134f135a2031357333130c8e212d6a9b12aa80d128cb701244bb512358fb1232190120818f11f084d11cb2a3115f96b113f20b113da01, 0x1841416182b80417ff86a17f9bea17f42c017d63c617a631217911cc1772181171f02a16e021e16bface1675bf61656c2e16494301648c1a162a3241616c1316060b815e925e15da8e315d8c2315d10eb15c12bd1594bfe158abc2153e19b15091db15059bc14fa82514f310e14ec06d, 0x1c849871c822401bd49041b9b2d21b37b521b2e0271aed8171ae709c1ae3b6b1ad60ba1a83aa71a48a191a339221a163821a0cb1019ed8f619da99419c205219853de19703c019232ca19141ec18f41b418f1a5118d632c18d3bfc18c800b18bd91918b9b8e18ac3bc187b2ba18419ff, 0x20db8e920b28d320a42b7203a928202717a20078651fe83871f9f2af1f9d11b1f4b4111f33a591f300331f1c0811f0dacd1ee290f1edd2951ed42461ec72991e2a27b1e1ec191de93711dcca6e1db1be21da1a691d70ae61d548fa1d433ee1d279981d252751d212501cb53b81ca6212, 0x24392412425c24241b1e6240e36823d8b4a236aab023061e023020c722f83c522f01c722c21e82276a37227537b2271be1226e8bb22579742231327221482b220b3dc220736321d489521b8ac621b222721862652172206215b0cc2151ab6211e329211231e2107b8120f80ef20e4a2b, 0x289123a285eb84283bbca281301b27e6a9a27c081527ae909279e8fd279d127276ca2d276b9592750b75274da86272625226c088f26b53c326b43e7267219f2631c3625e23a925c221325a78a125a59b32589a47254c19125228b224f7b5724dcbbf248a8a924613f12456347244ba74, 0x2cf21f32ce82572cc6ba82c153542bdba482bbcb652bb52442ba71f12b8c9302b6fbae2b530062b0ec032afc0242af52e12abf2b92aa601c2a2fafa2a0d33729f8a422991b7f296f0e0293931c292e908292889a291c0ec290dc3229080fe28e0b9c28d829428b9b4128b313328af2ae, 0x326091f321430231cd09631bd42031939823133bb2313088830bf4343090c253079c1030301462f9ea622f308d42f2d8cd2ec52d72ea79612e6cb992e504002e483002e47b662e0b80f2df59a62dce8f82da61602d761312d679c62d5616c2d43bab2d4328e2d3bab52d219662d0a223, 0x3649bff363e16f36372f835fb23635e511535e03a635d40db35c816235c22e435b89cf35af22635af1ab3593bd135908c23535b59350210b34c2140344cc2a343199734022bf33d217033ca35033848df336099e3319b4b32d315432b5a61329f23c329cc0b32990b4326585e326421a, 0x3a431393a0d01f3a0a86b39e107939c699c399e136397caf639760a6390399d38e6c0c38dd12638cd2d83897087388a84438810d8387d27f3866aaa38268f937f68b937c4b8a37bf1e737b993f37a1058377abfd3748ae7374294437078a0369798b36873563671b3b366327c365d25d, 0x3db2b113d8ba673d2735d3cde1953cd33d53cbf1173c70b313c709d53c611473c5e0f23c301e13c228bd3c203d83bd38dd3bc385f3bbd33d3bb808a3ba81fe3b7f0423b7485d3b722ef3b529533b513513b3dad53b243733b0530e3abba6b3ab81683a829803a7f18c3a5d31b3a560c0, 0x41460bf411837a411014940f798a40f012b40ef42740e427d406ea3440381b14036391401f0e73fdb39e3fd30a43fd19483fce3773fab1bb3f7e9d13f4b3173efc02d3eec2553eea1853e7c0293e7bbe43e6582c3e591893e571003e402e23e1a3453e169a23dca0ed3dc8a313dbcbf7, 0x4567af045668824557362451732f44faba744bd8ad44a138c4466a80440d9fb43fd2a443c83db4399338439112543672ed434443743430fc432e3d743029f642e12ec42d7bf442b71b642441414238baa421f1da420508941fc97641cec2941bc84a41a187f41779754170bcd416cb03, 0x48ef88448b53e548b20a848a120a489736448758c948679aa483aade481d13747f532647f440e47cd9c147ad35f479f031478f0d5478401d476c3a547623404757ad647220d946f612f46c3b3a46611de4656adc46520f14629372462885445ebb0b45cd12a45b222545a7b134572a96, 0x4c5ca764c533964c479ba4c1a8304c133534c112784bfa3c74bf7a0d4b8ca7e4b8c3974b731ad4b6e2044b4e0b54b42b4c4b2dba14b180ca4b0f13a4b021a14acb1d84abd8c44aa4a164a9741f4a8e0764a36c0f4a118394a0521449f23a249c320049b083449a31f449701df490f0b6, 0x50580e6505728b504aaa94fc22834f51aea4f2d0f34f2a2ab4f0f9574ed889b4ed0a244e9badd4e97a204e500de4e4cafe4e4b4094e4abc84e2513e4e211294dfd8324dcc1b94d4fa304d4d12c4d4b9354d3c40a4d388484d08afc4d02a6c4cdb35e4c922f54c91af74c7015f4c5d183, 0x54a5b48549582e5494406547c8705479c1e53dc87553d783a53cea8f53c88365374b6d536715b5365a6d53362185319284531042652fe15052c2b3552b031a528ac2b5253a725240037519415c518523b517781951702a851432d4510f0ea50e2c1850de289509a90a5095abe5087c01, 0x57a414d5792af1578e1ac571b86f56f985656e99fd56c040556b739256af3065694bda56943e0569217f568ca7156878235677ba356712ee564d1fc5636a705630ac7560e87b56009eb55f32b255e53b055ac9a855a285b558c193556228d550ebb654d609954bc1fa54aa3b754aa32b, 0x5beb88c5bc301e5b883ac5b73b185b632a65b3a38f5b3292e5b041d95aed8cb5ac22825a870f75a6d0165a582335a4295a5a0ab6a59f697b5955249591d34358ca1c858b50d158b2acb588e232588daf3588d2ac5869bb4583f205583539f580121557dea5b57c5aff57b926a57a9334, 0x5ead9425eaa92d5e9b84c5e779cd5e704075e5ebd05e5d1e95e572915e380595ddb0515dbc2d15da703f5d9c0dc5d994215d9386c5d87a1c5d841f85d4a8185d0c2295ceb30f5cdf09f5c95b155c91a645c803ce5c7f1ed5c6d8505c679ee5c6224c5c4885a5c3c2025c13be85c03165, 0x62ca9af62aa2e362a298d62610e162533f962201ce61bf9f961b0a7361a2433618aacc61851a461770026165369615828c612f35560fd01360888e56069a22604235860199965fda3935fd12cf5fd01e55fcc2435fcb3d45f9ab2a5f750bc5f33aa05f23a635efa2eb5ee5bf85eb0003, 0x65dcbe965c306165a5891659424a655f049655c005654c277654340d653230d64f624f64ab8c36474167645d24d63f42f963f423963e6bed63c3ac463bd2a263afadf63860da636b83c6368955635598e6351b25634f3c9634b81a63221b2630a3ec6302b0a62d831662d204662cca5a, 0x69fc8f569a1a5369950416994a1b695099a69461a5691c90568e1bef68c1b8d68be3cf68b138368aa0ae687837e683cbc467dd0f467ce9dc67c51a067a993267a780a6796a386770ab3675b360674c1d3671b20c66f093d66e491866d11c06663b42663e9c5663808e663695865e9866, 0x6dc00d06d91c1b6d85b466d6bbc16d572ad6d4632e6d1cb286d189126cfabb16c7131f6c568866c0dbdf6bf18a56bd314a6bb93216bad1786ba18c16b951136b8bb896b711cb6b42ad36b369016b020ab6ad98b36aca3206aac17c6a8993b6a762906a5800c6a53b496a4fbbd6a3c838, 0x71f2ae871e729271e115271ac0ff71a1260718605371840557154b797150169710eb0470e330570d60e470bcac170a1011704f8c870249be701905c6fbf8646fa99886f428626f3583e6f1da5f6ef316e6ed83786ed03d96e9aa986e95a3e6e5f8226e4eb906e04a106dfc9e46de2a81, 0x748b111742480873f61b073f0b0973ec91e73da24b73d0bba73cb0ce73b5ba0739289e738987373873d6738039b736f9d67360344734f33e734b2e973362797334221731e938731603b730780972e712372e01ea72aa20f72a53fa727a04f72793747275ab8725c404722699972039d0, 0x7870a17786902f78631e377d09b87779a2f7774b3c776e956776e332770d87276ff23576e107a76da38b76a014b7666b3f765924e76479d27643c2d7625b017616c1276119f075df1f2757f835757e151757d26f75312da752ab6f751ebb374f402074d92a574c88cf74a8be67494000, 0x7ca41027c944357c3d3eb7c2429f7be11e27bc58077bbfb807b6c0787b33b7c7b232587b1e4087b1bb227b11c147ac41207ab43077ab23a47a788287a680937a5f0127a563f57a560be7a1ea667a0507c79528407944907793786e7928092790716a78ee9ef78ec81078cb22c78939bd, 0x7ffd8607fcf08b7f962977f7021f7eeb04b7ee022a7e9c4317e95ac87e7ec2f7e75a687e161637de61737dd39727dbf8687dafad97dabb4e7da494f7d712fb7d70b5a7d591797d32ab47d2d32d7cc59437cc4916]⟩

private def repPencil11 : Pencil_B1 := ⟨0x6f3c35e8d79847de76c648de18112c2396, 0x4e436c847454dcab058d9eb55e40a7e90, [(53680, 0x402000000)], #[0x38d3c5037123c036da96036d2ca032ba210326843030811c02fa2e802e818402dd1f602c236402bc43602bb3bc02aa22f025cb6902370d9023480601fc15301da15b019abe501998c60173956013937c012118e01189b801080c800fa92400e1978006a18500581370054067001486f, 0x775417076ebcb073f2df06efa5506db06406a312106950d5065c1f7063b97405f69e1056fb1d054c31f05419e7053f93e04ee83b04e3a1f04ad94c04ac2e304a6830048b2b804840710444a2604391590432339042d84403d904b03ca94b03b280b03b110e03a02ab039d09a039891d, 0xb830b00b6d1fa0b62b620b402050b003c00afb2950af71700af5aac0ac48e20aa5a9a0a9c90a0a751120a600410a0bb4209cfb3209be95a09b79b30991b9309851350965a5209262d308fb10608f441d08e8ab008e60e908cec1608c83f908823870832c1e082c80507d31660790bf7, 0xf0c3a10efc2240ee710d0ed31c30ec004d0e8d9df0e869c10e4888a0df5a0e0dbe0f60dad2ee0da4b7a0d960330d8c0930d4287a0d201600d1d1f30d128c10ce0b030cc60110cc3ae00c9abd80c651980c541320c2aa970c284190c27a6a0c241260bea4100bcf8c30bc11520bb3aa6, 0x14a401f14a0ba41437a9e141e0fb13e88c013daad013a3a35138a869136038313432ef130e8a812ed33712a682312961821255a60123fac31217abd120d2631209b3c11d6b971195c33115f90410e315410d8a5b106687f10318270fdeb630faf3a30fa73cf0f95b230f612d80f250f3, 0x183526417ed29d17d81e517c987b17c68e317a33f317a337b179ea9f179dc1317592561744a71171b85b171603916bb3aa16a601a165896b165026f164a14915bf0e615b61ff15a133a15a108d1593401158025a156e20b153706d152493d151730d151138a14f3bd314ea88114d6b44, 0x1b051ee1aedbb81ae00ab1ad58681ab92a21aab35f1a9f0091a8236d1a81b471a8013c1a768cd1a739d41a6d3ed1a3d3201a3a82019fc0f719f7b5b19e329219ce97119b6a8b19ac4241991012198a9231984a1e193e427193728618e1bc918ab23318a419b18a0ba71891a341859832, 0x1de5aaa1de100f1dd80701dcb0a01daebb71da30451d94a091d930791d4b0ca1d499e31d258141d2442e1d183d21d0eb401ce4c321ce29201cbd3e11caebee1ca3a111c8e1d81c812dd1c4baec1c3b1761c1c9461c0e0fd1c0cae41bde3c61bb832e1b783f51b718971b561c51b2122a, 0x21fc21721ec1f821ae3ad218a92a21801d2216e2a8212aad1212911721232902090c1f20849b7207bbe42019bc21fed2d21fce0731fbc2b71f870a91f761cd1f6132c1f610e81f439a51f37ba21ecf14d1e9209d1e560611e540961e3d23e1e3c0f11e39b551e2017a1e1133e1df381d, 0x25cd0d425a885a25943f82551115254f38d252b0cb251223f24e501e248e4152487b9c247e0ec240e10f23cc31c23bd20123a7b8e237b237237085523701cc236e98f23611ad230541a2303a3b22ce03d22b1a8a22af3eb2280042226c1fc225cb9222404292224aa1221e3fe22098d3, 0x29bb27829ab3012960a25294936029473092922239290a00328ee00428be8ba288638b2883c2c2848ae528342e127fe0dc27e4bac2794345276e015275cb57275605c2731b1226fd1ae26f5bf626d737126d692c26b980e26b692526a70be267f96d26742dc263f2592609b4125f6b84, 0x2cc8be32cbc07c2c9d8832c940fe2c872942c75bb52c550602c2b8942c229302bf4b182bdd0c22bd54062b9a0ff2b7a9022b7033d2b579e92b33c0b2b1c9282b0e4032b053942aee9a12a95a702a6a3d62a5a4022a592102a49b792a3f19c2a320462a2488f2a2211e29e61eb29cf8d7, 0x2f8a3f22f8618a2f819c92f661b62f621792f550582f309f02f22bc82f1919e2f0bbe92ef62322ef30662ee88372ed8c112eaab272e93abe2e918ea2e902532e58bca2e3dbcd2e389bc2e1ab002e000aa2db797e2daf1972dac3512d879012d86b782d3f3ff2d2c2892ce2a4a2cda22d, 0x3346a51333d9a0332011f32e43ba32ce87232ce1ba32ce0c7329f857328b20a325bb59324b0d23247900322c9733226b6c32130de3210af03207b7331a502e319aa583162944314f3653128a2330f895730d7b5e3099b673084a08306e21930149722ffaa722fd38ef2fd34222faeada, 0x36e1b4936d812236c60743669bd1365a31336440a536423fb36248af36130e5360b88835f604f359e315355517c354b807354807e353336b35193f4350bae734fb98934d11a434b902534a9a36349e3fd349d89b3492099347918134720b33422b1133fe24633e23d533dd85f335a8d8, 0x3b301a93ace42d3aaa0eb3a7dc213a618343a338e03a22ac939a5991399385e399188b397e325395a08739502143918c3138ff02238a3c08387636f3867163383dc26382385d381b35637df11137dd30637d641b37d383137c186c37b6aaf37882f437881e8376a03e3754abc37361b0, 0x4031bea4016ab33ff60f03fe63af3f8ca7b3f59a813f4686e3f218a63f178bc3eb39de3ea19773e60a483e570353e499093e408ae3e389313e37bb23dfb0df3debb4e3db11183db01d53da38ad3d978913d630823d5439b3d1930e3ce8b353c3d2fc3c341b53baf3d43b788f43b72a20, 0x42b5be7428d8894282ba94277c374258a1a42529b941fd20f41fa29841d42e241af39f41aca5f41a0b0b419018c418b0e4418aa844184c0741681bb416232d4110c00410480840f641240eaae640b727940b224140af105409930f408c863406a9454060382405f80c405e19d40461dc, 0x45eda4b45cb3a845ca3df45bb21645aeaad45aaa74456981c454d0484519af54507b0744ab18b446fb86444f08c444a3e6443092d4412001440cbdb4405a6543feaeb43eca4343c028043bc01743b9158439db90438639e436113f434c8524347a85430039642d30a442cf22b42b7a57, 0x4a26afe4a16b084a14a8d4a1115d49cd0a749b6183496a358494605049448db493eb85493bacc492faf648e533048a52b648909d3487886b486f9e048632c0485d8494851077484b40f483a11a47fd8c547fa91047d4ade479f3b1479f21d4782019472cafd4672ab5462e27a45fab19, 0x4dc5a284dc394e4d7ca614d701b14d5b2b14d562c64d06b144d06a274c8faa44c880984c340b44c292824c131144c030b64bf98e74bf93704bed8b94bdcb364bcb1434bc38164bb2b434bb28bf4b943de4b8c1c24b871db4b7c4144b501c44b4139a4b133954aed83c4ac49bf4a3038f, 0x523c862523c15e51f625e51e191351b73d751b00bd517b82b51422c551331a250d2b4b50bf8b750b321850a6b174fef30c4fdb3ab4f90a684f813534f8027d4f699674f5b0d04f441cf4f018d64effa2c4ef9a3d4ef140d4ebec204e778754e2b90b4e201384e0d3764e0ca8e4ddba9c, 0x55d6b5a55d124455c82d555ab838559d0765596c0c557fbb3557bacb555589f55318b5550ba6d550b89c54fd25d54fb96554acb4c5484968542830454251955423a7654071be53f0af353af28353a2c045399ac4533c13952dc82652ae02852a8a0352888215281b215279859525cbe2, 0x58bf2a95889955588896258819a8587d11b5869ba557feb5d57f732f57df8f857db25c57b9b8157b118057a71da579a9295799245578f853578ca47577eb5c57443725727361570535456ebb6a56e710356a0418569d434569d215569202f56892a756779f55655b7556118ee55e52c1, 0x5cf4ba65cc1b745cc11bd5cb20245c380b15c2b1485bffaa35be718d5bbe3505b969c05b8c2fa5b33bc15b27b225b1da7c5b12ac85b0b1f25ac93465abdaba5abc09e5a6d34f5a68bef5a3819a59f894159e9884597f0f2597408059579c6594f907593ebf158e8b1e58d805158c5b91, 0x603e81b601d9e2600da8c60089f15fc6c2f5fc61345fa70f55f980ed5f703bb5f6c12e5f662495f5c9ce5f5b1ac5f173265f10afb5ed70c45ec31d15ea02385e6c3895e51a915e19aed5dc49e65dbcb1b5dae0bb5d930475d909a35d831ca5d73af85d722f25d642db5d07a305cfc368, 0x65911f965710c9654b16a641c18863a315063a11a7637fbc7634f2ff633a83a62fea8762e429b62b3ad762893c36285a676282127627a33462618b2624eaa0622f94261faabb61c3b8061c310861a39966155b1a61341b260f9c3560e92e960db93a60b497d609f87d6074bec6067992, 0x68d813b68be1fd68a7ab2687181368631c8684e32a680081067ef2d667ed37d67d0a1b67b58ce67a2a006795bda6769b3f6741b026732a0466fa42a66f4b1666dfa9966ddc2866c922e66af80a66919ec66769946673a62666bbd06607a7f65c2bbf65c2b0a65b933365b0acf659da02, 0x6cd621c6ca13386c8b1ab6c83a296c36bbd6c04ad96bf616e6bf30186bc40926bad1616b2137f6b198dd6b162696b03a316ad3acd6acf1906a95af76a611b46a549476a45ac76a3402d6a1024c69fb00069eea7569ce98769bcb6e695dabf693f26c692a329691f93368d837e68d8207, 0x70f432870de05670d614a70babae70a13dc707b2b97008ba06ffc0ac6fe91d76fcd3b66fb783f6facc1c6f5395f6f4e34a6f382406f088da6ef22ae6e859166e8184c6e7ca7e6e722a56e6cbbe6e2439d6df219f6ded12f6dd4b316d950296d759696d753666d6ca8f6d1aa0c6d11a4e, 0x757fb3b756427375179af74c09ed74c08fa745724d7437b8874332507411bb4740e3fc73e01367372430735382a7350bfa734a42572fa88e72ee2f1729aaf9727e090726d199726838c72298a2721886a71faa6e71f725471f296c71cd24271c2a8871562b4713f3e071202d4711604a, 0x78cd14078ca20d78b034d78a91f478a1885789097f7863305781f85477fe91977b70cc776712b772f036772195c770887876d8bce76c826b76a1222767e02c76740cf766f42b76341fe7616193760780d75e640575e39d975db04e75d997575cf0e175c79cb75b115175afaea75af310, 0x7c4a96f7c26b247be40407bc3a067b771d67b769ea7b75a777b5f3dd7b40a127b2eace7b268657acf0867ac6b997a8b0f97a870027a7d8b87a754097a6e94f7a691e47a652137a2740e79f4b4879debf079d697b79803cc79800a179709d079469dd79073d978f426678ec2c278d58fc, 0x7ffe8d17ff19867fd810c7f9f1ef7f990957f81a4f7f732937f3bc237f1f8a37f19c0a7ef13b07e893c47e7c9fb7e6b23a7e54bb97e15b2b7e009c77d903777d721aa7d573987ccf1a67c729647c70b527c6b3e8]⟩

private def repPencil12 : Pencil_B1 := ⟨0x754b36a1877a77ad691b919907e767e8d, 0x40de83fc52e968e6f151c95bd9ed364354, [(14754, 0x10000003f800020100)], #[0x42e41504129f5040931703fabbd03f711403dabaa03b52cb03ab20403a913c03918e9036e03c03471aa03301d3030922e02d437a02bb123028a32d0273a3202428c8023007d0226b850218868012fb6d0106bc000dc05000d320700b9bd0009d869008c9470083432004fbbe0015926, 0x7412d70728bf1072421b06fc343068098d06699110665271064cac0063aae206280b30623b2c061b9f205b995905b905205b629505b4bbf05808f205530a5054a04e04f7b9a04eb41d04e88a704b636304b432a049e3a0048d02c0489a8804898c00486b830478b45043aaa504322a6, 0xb7e2690b5eb770b3938b0b211510afb2010af42920ae006a0abe1ec0a79ac90a532340a47aed0a4406e0a401090a1542909f40e609c2433098f1340988a05097e1b209641200950a6509398e708ef15608ee98008c68bb08c6046088a3b5087ca9308583d207e6a0c07c59420765925, 0xec0c170eb5ab40e8c9e50e890260e6d0b80e6089e0e1731c0e139e80dec0d90dcd2840da5a1c0d9928a0d2baf60d0d2540d0089d0ce50710cad23b0c8c3370c8b96a0c839210c5b3ae0c59be00c50beb0c5015a0c22c2a0c2033d0c068a40bd9b600bc58570bbb2d40bb10810ba4af4, 0x12f440512ed94812d12ce12c503712c0a3612b7b1e12b101512a39cf1229b751221885121bacf120586d11f61ba11c4afc11c19ee11b89c8119f1521196b47118aa5510f805510d62e910cabd610b005b10ae81810871db104c04c1039b990fd72a30fa7b3a0f588420f51b5e0f0e979, 0x16be22a1686bea167988f1673870165cac61603b19160091c15f7aca15d4aad1580333156b10f1561a1d154db6a154aac41543bec152290514f580814a2362149715d1495407148c82414610bf14584041458226145795814291d5140b9c413c7ad613a83f213a3414137f8f7134c9de, 0x1ad7b251accbe71acc1dc1a310091a2c93d1a1909419eb82919e8a5b19e383419e0c2119ae0f319a1abd199f20019872b2197f045196ca9f1959aac190b03a189faf31844a4a18153c1180ab6b17ea11f17e6b7317a18be174db971736190172eb7b172e16516e506116ddb3f16c3a64, 0x1e303e51e2f4011e2742c1de79cc1de38f11dde2601d65b7c1d583001d42a311d3aa241cd13fb1cd12631cd11851cd101c1cbe3481ca434a1c823c91c4d0011c358631c28acd1c2087e1bdf2291bc025f1bb50911ba0b9d1b9b9981b830dd1b6616e1b5c2ea1b47bf41b332161aee0cf, 0x2152b50211f1552113b32210539020f318620eb98c20e28072099a7c208301420643bc201fba31fcb0781fc188d1fc11ef1fba8f81fa69431f988e81f939ca1f928321f8127d1f800a21f22ae31f148001f0fa371f0b24b1eff2571efc0e51eee37e1e9d9811e6cb5b1e6b00a1e31aec, 0x24bb2b324b2afb245d3cf2449c1624420fe243c1bb2425987240d1042401ac123f4a8923d79e323a821e239fb612391030238abb3232483123048d1230100322fbaab22c3c2d229b1b02291a17228498b227d2442251a8b223b944221fb74221101321c09182198b7f21919e121821ce, 0x2827aaf27ff1f127f892427b793f27851fc276210327583a12726027271f9c7271695e26f792826f20fc26bbb6f26b82f726930e02624aef260117a26000ef25fa31f25dc82125d5b5c25cf1c225b785c25b01fb25a410825638e42534a192524805252408925110d424e3a9724e2a6e, 0x2c0db182c0815c2bf6bce2be3ab12ba3b942b7e3b62b7cada2b6d9f62b0c40a2ae028c2ad33102aa780f2a898672a583512a47c342a324062a189fa29ff0a629da36929d324d29d182829b38512996b982938822292e171290f173290227528a4bc4289a9072873364286428028292a8, 0x2f7a1972f743d42f522fe2f3cb572efd93b2ec834d2e9ab2e2e671c92e5c0ab2e354022e353ef2e24c302df52a12de21492ddbb022dc01352db73bb2d88acc2d5b0cd2d4d17e2d439e72d1b0af2ce3a382cd0b202cc324e2cbc9ae2caf34c2c8300d2c739822c6f2ae2c649ed2c29422, 0x32640fd324383632363e93217af0319d11a3196339318ac2b31522d831483593135a0e30f418e30d53a930c429130983403083ad13078b3b3070b1d306b0bc306814c304041a3020848301419a3005b722ffe4032ff9ac82fec3d12fd69992fcbbc32fc19c12fa8b8f2f7da402f7bbcb, 0x37b0a2237a931337730b5376e40f376784b375db123730396371685836eaaff36aaa1836a331b36929cb35ae14b35a692f3599bda357d3d535781eb357088c356b011350506f3502bdc34f10c234be0353484898347daf9347415b345f196339ebdb32a80ba3294424327e0c63267abb, 0x3b82b413b5e03f3b4499d3b159fe3acc23a3aa91d93a9c8e23a8c4353a86a463a61a9b3a3d3f839f7c3739f786239e737139bd20939629bc394009b38ff05438fd04d38fc09938b0b4e389e29c3895065388fb783885a68387dc1e386c16d38632773838117381792c38041da37f5ba7, 0x3ee38933ed8b563eabae63e972903e86a203e6790d3e63c0d3e469373e330db3dc50ed3db327b3d950643d809d83d588123d55aa23d4910b3d360a83d2a9e63d1bb1a3d193d83d1787c3d09b2b3cc68ce3ca54233c92a063c820ee3c7fb383c78a473c54b0a3c0c3a83c0401a3bee38e, 0x4391bb2438229a4365a87435a87a43533a642ba2e142ac30742a1145426c1f04255b8442098ea42021d741fca5141c21be418d3df416718841203a240fd04440e4b4b408a87640870b7404a1f84030a7a402c99b3ffc2303fe9c1b3f7d1223f658803f3941c3f211f43f01be13f002be, 0x476542e47618a1474818f474685e4729a52471100446e1936469d17c46901a44665412462930f46290bd4624b9345eb80245b4380457a3e4456e2e845480b244fcc2744f139e44d8b6644d825844d488b44ce82044682f244619a54443b5f4441a0244321934426ae743f206643d8043, 0x4c6f3d34c680a34c3b3064c36bba4bfc9764b6805d4b339724b19b5a4adb2de4aaaabc4a7b8d74a692764a563fe49db8d349adb95497ca1a4979a6749461154926a50491ca45490282548e808348bba23488cab84837add48101d1480caaa47f02d247ba355477a0d6477481e4770aa7, 0x4febb154fcfb0d4fc3b274fba26f4f3b00c4f3aa6a4f2a1a64f2730b4ef816b4ef5bf64ec6c0b4eab2864e9c8b94e8e9754e8b9774e7d9f74e7d99c4e1e89c4e0e9624e0525c4deb1894dd112b4dacbf54da10de4d770ca4d553ee4d5514e4d43ad34d110964d0a8f64cf92df4c7d170, 0x54433ed543913154042fd53dda5e53d1886539727e5302c0952fabca52e03e8528b1dd524e26c51fa03851f1b4451e527f519fa3f51871d4515723e51530c7511e3fc50fbabf50cdb5350c69a250a317f508a9b85081150507e3225073ab550720ae50662dc502f40c5011a564ff2095, 0x57b429e5790a4f578b82f5784100577b32957570ad5742b0e5741a42573e08256d48d056ab9c556ab04f5682b3c567a426564821f563f24c56311e9561ab705604b8d55e220d55b5b355590c20556ba485569be65536a3d5530bfd54da83e54b1a0354a819e5493aba5487b49544eb3e, 0x5b6aa415b221c05b1aa625aa235d5a8f9105a7b9d65a4f9665a3714f5a339d05a3301f5a1782d5a152535a0b8a05a05c0e59fe35859df8cc59cc04059be87759a28905975bde59472d559312995919bb458dfab758ccb6e58c32eb58ad30958549b3580dbf7580da7357e932157b51df, 0x5f36b045f14af85effa2b5eec88e5ee32e55ea48235ea40c55e900f05e882665e781635e572a05e3fa115e2c1a05df13795daa11b5d803655d7938c5d5f1e45d4c2c55d1c30c5d15b115d133b05cd222c5ccb0aa5cc1b235c54bf05bfeb885bf98b45bef2435bd99ad5ba41305b9f112, 0x62ff98362f81ff62db31662d69f362ba85362a01bd62969a8626f42f626112e621b07461e8b3661d7056618db526173a25617202e612da2d60d91b960bf1b660baa0860b59af60aa9ab608e21460788df60620c4604a1b1603d88a600d901600822f5fdab315fce3c85fbca815fa836c, 0x6650bf3665085f663385a662a24965aa1a7658392a65809d265772396561bfa6541400651d20f64fdb4664e78cb64afa78649d184646e992645f04764589ea642d884640094a63f332863ecaa963738d56369b86635bb26633b1a1633a20a6337019632a0416315a1363078f563062ee, 0x6afb2826af33146ad99696a961a36a6d0b66a5eb686a3eafa6a2a95369d003969a59916977160694ba96691941f68e3a72688a3d96886387688089f6874ac768412a468359616821816682112d680982a67fd8a967cf89a6793b426767a5d671e26b66db3ac66d032f66769c3666e2b9, 0x6e8202b6e529b56e14ab06e144116df39c66dc04136da30886d6f8756d46a946d37b306d3593e6d351676d2537d6d173ff6cff3766cd88ec6cb080e6ca111d6c7fbc26c598b06c573c76c4b2c36c1b1946bd303d6bc43056bb625a6ba93816b6303b6b4811e6b343f96b330d26b0d1e2, 0x722f8e3720fc3671e728571d632471ccbad71a339b719eb8a7198006718439f71579b47150a61713a12770f4bab707cab67079b9c7044a15703eae07037235701498a6ffd8606ffb2d06fb39336faf10c6f7e8ac6f729166f1b8b16ef994d6eddb676ed08336ec90736ebe93a6eae8f4, 0x762e3a57624968761b995760286c75f935475d314175c2879757886b7530913751da9d75152db74d405974c20d874709ac7459334740fc08740b8eb74091387408bb173d4b0873b93e373aca3c738720b73272c272e081d72df01772a495f7293849728f9327258b89724101b723a1a9, 0x79248fb791ac2578f79cd78f310a78e215778cf95478a3a6d78981067880a70786caf17855233785500b7850b01782a07f781b30377fab8277f729877f339277e397477799bf773fbb9772d2797727810770f3d776ee96c76e58f976b9b91766c2217669872765934f7641c107638c18, 0x7cc70da7c3b3c67c382597c1b1f97c1907b7be71787bdbae47bc69197ba48877b973e27b6b3cd7b33a747b2ebb77ac31fd7aba8977ab4ad97aae8fa7aac2f57aa597b7aa59647a9184a7a8628e7a6d3cc7a0fc287a041297a02a1279ddc1979c589279920c97985baf7979a8f7971946, 0x7fcaa8d7fc71b77f8f16f7f6f2277f5a0e17f39bdd7eb010e7e739027e2999f7e243a47e221e07dfc8ff7def0c37deebb87dc38dc7d9c3c57d991397d6817d7d430c17d0e9407cfba837cf5a107ce72287cdbc31]⟩

private def repPencil13 : Pencil_B1 := ⟨0x53449304d1e3615f372ba93445f1ca5f32, 0x17a29922014e27c1768c9b3c05c3942180, [(65134, 0x501028080)], #[0x3cd93e03c68da03c0b2a036cb0d03372d702f707002c734902ba0e502b907302a41d3028f23d025cbad0252c370227b8302020a801d1b6e019922601840ea016e1b801528b101270680119103011439000f327e00e68e400853a0007eb97007d94900739b2004f3ba004112b0036adc, 0x69c24d0684032066a1920647202064422c0621121060f26b060e98d05e433605d0bca05cf33505bca6c05932de057fa93057816a056e8780555359053b87c05391650510206050e09d05091e204d7ac804a922904a8bef048f92e047b11e042f8d2040728403feb8903f1be303d8c30, 0xb0e2000ace13a0acdb250ac71f80a8baf90a6c1950a4c1f90a389fb0a2fc240a2401309ff05a094eb1009440ca09379a3092e04c09272ba091c1bc0905c2308f323708eab7808ccb4208be0ad08b08aa088b8f4087d1e308333e0082dacd07600300735024071cbe706e503806ad946, 0xeab24f0e96ab10e5d2da0e5707d0e491230e271310e08a460df742d0ded8fc0de90900dc91fa0da5a440da42760d95b140d7bc2a0d128000cfeb820cb49a20c71af30c6ba380c440a70c200610bdd13f0bc42660bbb30a0ba9a080ba72f80b981b60b5a2520b4a1820b381ee0b361c1, 0x12930d4128b4171285bc412110e911de39911d936d11d524811c8994119137f118e151116b250113f14a113e166111d0291102bb510f729510e0b57104d894103f2ca103e04810043df0ff12390fbd8670f899fc0f5984e0f51a5f0f4f1910f489430f3206f0f2816f0f172b70f09051, 0x177904f1733c12172504217202bb16b402b16a632b167524916462f116450c61633bb1162690c161a11115ada1915670bd150186d14e8b3b14c598014a4937149abd3149109614873db1482ac91453c0b1441941141408213cdb79139b875137cb5d134f2a912f5a4312b39c712ac819, 0x1cea3301ce6bb61cca0071cc91471ca9b7b1ca5bd81c7d3dd1c7514e1c46ab31bc081f1ba5a141b632961b5e8d51b578951b348571b3232f1af0bfd1acbb851a8a3161a600d11a4a01d1a099f019d01e819b8b0b1932a4218a4afb18a33ea188c1c018528211851c19182438d17d8052, 0x208801120260171ffbb4a1ff73e21fc93131fb9bee1f9da851f99a971f849221f7592d1f20b811edaa721ec03721ea99531ea685e1e9f9091e452991e3a3ab1e2393c1e15b061e031761d9c1f41d5db321d569c21d4439b1d364031d2017e1d1f27a1d1299b1d11a771d0b8531d0789c, 0x255505f252731c25168e3250092724ffb0324f5bb924eca2f24dc02a24c606924be023249324e24713e524302f223d431e23a50ae2367084233c9da22e91bd22738cc22663052264a55224eaf5220320d21fa28221b92ec215c38c2143110212f0f52124b9621153b7209c845208cc22, 0x284fa59282b92828278fb281095028031732801c0827f237e27efad527de19a27b4bf3278a10b2786a1e278633c2765a34273d96427113de26e21cf26c82b426bf215269a167265a1e02658420262eb4e260340f260305825b720b259aaac2595352259213925868062568a8925688cb, 0x2cacae42c8d87a2c6794b2c610982c5f1fd2c3d2362c1738a2be60de2be42122ba92472ba428f2b5e2802b42ace2b29a532b25c112ae7bed2a6e3f82a540e02a530032a43bf22a22b2429ea3d629bf08b2974a8d2967304296196d28f722d28e8af028cc89228a0af42878905285590e, 0x31988f2317cbe9317c2cf31543c3314433a312b138312189a311c29a311508830b307430a412930628b63034b9e30269ba300b0b82f701f52f47b922f3b8932f0c1422eb92d32eb6c292e5291c2e38bd92e12afd2e049d92de58af2dd10b22da241e2d5abc52d08b8b2cbc1202cb38b7, 0x35c51cb35ba809357fa65356b26d35138c334ac258348281634718f6346312c342b22a342797a33fac3233e738833db1c633cb42633c325733a4077337320f33431d033232c2331e8f7331503b32e61c532b79d832ad05032ac37332a80493246a2532343f93233ba4320e12f31db9b1, 0x396802f39672af394d85b393500238e290838dc0863888902386280f384d163383d0ed382901a38040dd37fc32737cb14c37bd278378cb0836e78d836e501536cec0136c929236b488336ad25d36ab35136942703692b1136730fa366983e3649115361b41b360f8db360a37135fe1bf, 0x3cf102e3ce83703cdb9ff3cce08c3c94b8f3c8dc0d3c79a6a3c6a0563c4d3843c1e0973be03503bdbba33bd59753bbfa8a3bb5b7c3b8eb5f3b8a3333b7f85d3b0a2a03b0615a3afb3293af19933a788653a5400a3a403af3a318bf3a2d29e3a121e539fe99e39fd34b39ea04b39d6124, 0x40559e4404e076403b0b040383da402f8ce3ff03c73fe52453fdfadb3f821013f620343f50bfa3f46aea3f2bc043ef43f63ee01d13ecd2bf3ec73393eba0623e729703e6c3ec3e6a8e13e621bb3e6109b3e5b35c3e198a53de39cc3dc996c3d6d9eb3d5f25b3d572ef3d281883cfe9e7, 0x43a6b4c4395154437c42e435b08043573bc435318e43428f042d999d42c798f42b79b54272b6c4265168425f89e425c376420d3d541f714041e328c41dd22741ca12541b6a6441930a041653d4415c317414e18940938dc40919b9408d8364085a634080a3e407516b40730d74067ad6, 0x476134047503b4474821c473e35a47219e1471908747009f3469721d46874054683a0a465d0e74642997462429d461faae45d380845b2a7c459d81c45968ee458dc13457a3b0451640e45011c344ecb6844cb9b444a99d544980b9446983c443abf043f497443e504a43b63bb43b583a, 0x4b098104ad53cd4aa8b9d4a69b3d4a2e9ab4a2c4164a0417249db36349baa98498d99649823604970341495c3a8495ab18494b1df493e2ee4924ac4490124c48fa0e848e531548d836548d7b1f48d624b4893bc148691d74848a7448163f447d9ab847cda0747bf1b747aea734786344, 0x4e9517b4e90ad44e7d11d4e5ca324e5c0274e500a14e4d17c4ddc1dc4dae96e4dac86e4da28b44d742be4d4aad04d0f9774cef0474c9f2cc4c7e08f4c7d2a74c690554c4c3cf4c3f0f94c3b88a4c348f14c2921a4bfb3694bf2ae64bc88e24b952544b813be4b7d80c4b7ca7d4b702b5, 0x533600d52dc9c852dc37d52ab935527f9445238a8e5236ba9520405951f980b51f48d951f31ea51c927151aab09518a0795175398513395b5108a67510006350f40df50f305c50e495d50cba225091b2050268c44fee0664fd73454fb39524fad88e4fa20cd4f851004f258ec4ea60c0, 0x55f110755cf1f155ce835559ec34559c90f5596be6558b133551f936551398c550e2d9550140c54c011b54bb19f549dae8549bc1c54739a65471b3e546e211546a04054639f754620ac545f3005450b745434ae153ca0ff53ad21653a6bff537fae3536936f5364b58534e27b534692a, 0x59e0a1b59b61aa5985387597c95f595aa0c595541f58e0af758a5a8b588c1a85858291582fb9f582c30e581798157ccbf757c8a9f57a31485786961576f213575fb435735c07571e9cd571538e56ca3aa56a7aa256a340256953ac565e2a8565c1af562794f5614b01560e1ce5603ba2, 0x5ce48d65cdb0a25cb29e95ca74355ca5b615c8b1a55c859a95c812015c80bc65c5c2105c3c9ef5c322fa5c08bbf5c08ae75c039ec5c0342b5bc32905ba53465b682045b633195b5fa095b2323c5af9a9b5ae59e65a998a65a8d1d25a663225a400d05a38add5a3143159f791659e90c8, 0x602b145600e8eb6002c335fe40ef5fc34005fc2c275fc286c5fbd1125f6f34d5f4ebfc5f39ac65f383cc5ee90145ee60f85ea68ba5e9b31b5e9391f5e8c1ad5e589555e52aa45e4342c5e2422b5e151785e108be5dd70c95dba3865daa2605d61a4a5d25a415d2336b5d1391a5ceb2bc, 0x6410394640601e63961fe638c39c636c07b632318362f718a62f509162e1ae962c43b3629e35362728ab6255bc8620015e61f9b5661f901861eca4061b840961a0beb618f9db61772d261761176170410615419960fdbe160f58fd60ca2cb60bb10d606fb5b606a41a6056169602b269, 0x67baa6f67b2bce677d3376747889673e9d4673a0b5672e9906718b6667032c566caa0366c8ab666c0ac36673ac0666c13d665e25c665a323660382565f88c765eabcb65e6c3665e5bf56575268655a2b96546801652218665008a364fba2364eda3064b341d648dad16456b28644988d, 0x6a4ea0e6a48c256a3c1146a319a76a1b0266a059b369deb2169d421769ce28169b9a1f69b720569b6c1869b183769a0854698fa87698f27f698406b696286a691cbd26902a5168eeb0268e39ae68c00a96889aeb687083f68658c16863956685f9876859171680982d67eda1867e8bfe, 0x6dc0aab6d8497d6d7b1596d6032c6d5c9a46d4f2f66d3994d6d191346d0e30f6ce09ca6cd72b06cb995c6c791986c5c8726c3dbc06c352626c24aa56c1c1186c12bfb6bcebbd6ba02216b6ca6e6b092286b05ab26af110a6abb23f6ab737a6aa10996a91a246a6f9a06a5a32e6a58aa1, 0x720cc0a71ed9f271ba18471ada9471938a471750e671528317142b47711f2fc70d817f70bd1b070b83c970a03777082be4707bc1570583a77057bd0703d3f1702ab4f6febac16fe931d6fdab546f5eb5e6f4a2e26f2f87f6f05c216ecdbb26ea70056e702d86e312aa6e0e3346de125a, 0x75270c27521adf74e084674ce98574b1a5674840647476c287421844741f39174189be73eaa8873d291373bb41473b8060738298b735a02873378cf73339f6732cb3873012c772fa33f72f227572bc1a172bc00e72b1b4872a839a7290367728d31a726323a72588397240233720e81b, 0x78f8b9378db93b78d896278bd10678910fe787b36478698337810a83780c9ac77fabdc77f904177dc09f77db32677da83d77a21dd7770aad771b13076f32ff76f304376f215876bc3317691ba5764d8b37639ba676213957608abd75fd3d175fb1c475deb0c75c8be875aeaa6757c286, 0x7d73b557d06bc27c920227c591197c483627c2cbd77be8c067be302c7bda07e7ba68047b9a3807b680bc7b542617b2d1047b1b8f37b062a37acf9267acf0bb7ab52fe7a7a2ed7a682357a5a19c7a451d67a413a179dbb0779b5bb8799aa2e797a279795c1de793c25e79361577917885, 0x7ff2b6a7fec8207fe13127fdc0817fb4a317fb18717f80ae57f682207f4c8127f371ed7f371327f3704d7ed98d37ebf2e07ea83ae7e85c2f7e479607e4529c7e2532d7dffb757dfd1c97de69797dd4a3b7db18c5]⟩

private def repPencil14 : Pencil_B1 := ⟨0x4cd13795937eef51c249634cd5f98c87a7, 0x5d7ebe1b90ea0c054096084ce93828900b, [], #[0x4778260454280041a88f03f63ec03ec09c03e19cc03b7418039342903760f1034e1a8030c41a030b3b102efbcd02e49f802d7be502cf93602bc2ec026e1ed025e20d023caa901a1857018dabb017a141015f895015c0a9015132c011c00b00eea4f00c20fa00512af0032b1e0002bc9, 0x77c3ac07550ee07540a2075107307420ff073c120070dba506fd16206f880806e924806b840f066811e063fbe20635b3406340b706272ba061e14c05d216905b728705b008605afa3f059e1230588a0405849c0057295d055e851053a8c9052b89804ef1bc04c7a5d04800d40478b4e, 0x9e9c2509d99d609d23b809b3a2609a483109971250992b760976a67096caf9096280c094cb93093d431092abda09299ae0926a610904b5608ff36908f8b0c08e222c088b0c0086fb47085d3bc083a934082113807dd0bb07d715107bfa7007bd1df07b70fd07b102207ab85407802b2, 0xccab710cb94010cb83e60cb7bad0c8a3c00c8336e0c6c88a0c50aa00c470960c4604d0bcb9080b7d07a0b63b590b4e9d30b4ba860b268790ad103d0a970320a7e8270a6033b0a4a2a20a4909f0a3c11c0a3a35f0a371970a358d80a222050a2016e0a1f02b09fcb8009fa80a09eb182, 0x117a4131171b1a116d17a1154af51104c2c10fc97510e330b10b230e106710210098d20ff89700ff399a0fecaea0fe21090f863260f628750f5d40e0f0e8130f0025b0efaa120ea42730e87c270e66be40e3bbfa0e2ac200e1133d0dd899e0d930840d7087e0d47b570d1f8020d143b4, 0x14eb98f14d431214c091514a2809147e01e14680f614638af142ec331413a0c13e791113b129a13ad97e13a63d213332251328c2d130217112ff2fe12fec1d12e4b3e12ba0ac12b6b97127c195125bafb124dc2e124bb4c122b955121a240120b0c5120833911ff99011bab9111b2921, 0x184426f183187218311a018308cb181ba44180934417f13f817ed9af17bca9117b5a651793ab817278051723bab170c1e21702ad116e6baa16e1b6716c086916af9d11683327165d8e816453401643a3a15fcc3515c90c11594bb0156dc24156c06b156b864156098c155415f1514301, 0x1c119e01bde39a1bc61f31bac2581b839ac1b7420e1b5d93c1b171771b12a271af78001ada0831ab22091a9328c1a728bd1a6fbb71a6019b19fe80719d82dc19c181119bf81219ae8ef199920119968771976370195984b192cb9419221cd18f418a18c40e718a3b9b187a278185620a, 0x20440f5203d1c52032b8f202eb681fd83781fd10ec1f81ae51f35a451f2d12e1ee22821ebb1911ea680d1e7f15a1e4f1481e20acd1e1929e1e038241dff1881da54191d9a2501d94a331d028621cfe3651ceaadb1cda81d1cb72081c9992c1c8c2231c6632e1c5dbc81c4ca771c2eb83, 0x236c868234c8b6233f9b922cea1422af28822a639f22a1bd92274b23226242a2220c32221f3e8221a3a721edacb21d298621d21d2219706d2192a9b217ab03216e01c216c2bc215abd521528592133a35213213b20fd1ad20fb1b320d610020d2c1720beb1720b494a207a203206a9fb, 0x2815ae227f383f27c836127bfbc327b831f2798b2b278fb73272439e27011ab26fe40926f9b4226bba4c2666b5b264e848263a2532608a9425e5bba25db96a25a821d2575a2e256f2f22560b1b25282f12524b4824b805324758182461a982424bcf2420ba2240819323d68a3239e2ee, 0x2a568652a4c24a2a208e62a0f03c2a0b3812a0b1452a052a82a012382a001c329d5b6329cd1d429c30e12977aac296ca3029652f0293702d2929b74292927c29211b628c812728b1b4128ab3a128a41d7289313a2891b86286b27128691b828630e92849c102843910283d88b2838181, 0x2df6c2b2dbd0a72da63cb2d8935e2d70a222d6ba7f2d688d52d493182d26b872d1a8d72cfd0f02cfb0f72cf7a492ceb12b2cd8bce2cd33042c9b3bd2c830042c7c1a62c613f92bf6bf62bde1d02bc10632bac0582b9f36d2b92ac42b851222b18bd12b010e42ac18402aac84c2a5e030, 0x30b51f030aa22f309f1ec307889b3072a573020052301298b3010ba4300d39d2fd70562fb5ba32fac1722fa08442f85a8f2f742932f6e3502f4e3e72f4813e2f1d1442f1c16b2ee52d62ed63332eb6ae72ea82602e8c3962e7517f2e71b7f2e6f3142e68a762e5b8252e419732e13a6e, 0x33a912933a488c339a8b8338a09d336bae03350ace33420c23322b46330884332b606f32a095032a01353292a993256bf4324d16332369583235078322ca213202a6c31e3a3431d612631d336431cbb5a319c210318ca743178179316e1c631479f730e00a530df9fd30cb42330bfbb6, 0x38cb10e389c25c38771163875241386a049384e80e384681a38080d637b6b1c3788bbe371cb09371724636fc0f936e118e36c61ca36963ea366e21f361b1f235e3bae35dfa1a35bd9a935a58373599c1e35752be353d215351032034400fb341d2d433f593133e1b3833d536a33b9bf1, 0x3cc82793cb99063cb6a953cb292d3ca237b3c822c13c65be03c1b35c3c18c213bc29a53b7ac153b5802a3b56c143b49b223b23c003b1faca3b1582e3b0f2c53af6bc13aa0b213a711283a642523a5b2e33a0c86e39db30f39c6c22399214239880cc3955a0f38eeb5338dfbed38d6335, 0x3ff03193fd42323fd09683faaaaa3f8837e3f749f43f668da3f3608d3f22b153ef736c3ecd2b13eb709e3e81bfb3e819e33e730ad3e6594f3e3cb793e3642f3e2aaa13e292563de71173dbb04e3da410b3d920b53d70b003d513303d460393d3c3a63d2b0eb3d0f1043ceb4083cce167, 0x43cc92443982df437faf8434cac342fd9e742ea8e542e72a542db32542d4b2942c59fe42ad39842ac202428b9cf427ab4d4265c26423b3524233001422f0cf4219a7d4207a3e41fcb544196842415237541499e9411893d410b89240a02de408008e4076b0a405117c403291340092fd, 0x491b91249143c248ee855485d91a48578d14812980480d8ba47c925e47c005f47b917b478a283477e9a747638ae47411c4471015946e2c1146daaf346a928a45f3ac945d709145b91b545a0a4e45631874521254450738a44e12c744ab881448eaff44678fe4463c1f44121dc43f01b0, 0x4dada294dab06a4d634164d5205b4d4ab9c4d43bb54d4040a4d1bb8e4cf38d34ca59d54c378aa4c0415b4c008df4b8a2814b873f24b75c284b4bbf34b4215e4b2b9534b29b2d4b0d87f4af81664ae2c024a959324a92a2d4a8aad34a62a3c4a17aae497f3d7495bac64941290492f8ea, 0x50cbb1050a22f4508fb6b50870065080b5d50753bf50322315014a645007c0c4fe5a894fc82684fb91894f9cb844f7ea434f0892a4efea364ee30de4ee01334edf0a64ecb1bb4ebe26a4e8790d4e7b2d74e762b34e62a6d4e3a33c4e211ea4e1e02f4dd63a04dd023d4dca1d94dbc0b3, 0x549a2e6548510a54521be544c14653be2f653b614b53ac9db53a181f5392ae9537f392534f200534183b531cb1d529eb28528e076528c38d526b3fe5268930525c2845252ab9523eb4b52168fc52122635209c1c51b902c51b420651a18a051933a8517a2cc5150211514214d513c952, 0x598822a58cf8e258cf8195887943587785a587124d5820bd057ff80357f41a157c716157b6ba957763b957462e857373fc56ed04a56b3297568539956153f55611351560586155dd30555c2a9f55b91a355b007d55af33a558f255558181b55339b2550bb0d54f334a54b601654ae0b1, 0x5db33955d772595d378345d1c9f65cfc8b95c6a0ed5c682d55c151da5c078215c0699f5b9ca625b702135b53af75b2f8155b150365ac53d65ac2a075ab32c05a97a3b5a969ff5a8b0885a5a8235a539d85a3d0745a389c95a2e8705a0fa7559fb8a159e71b759d521e59ae92f5990984, 0x60c5c0460a797660a08e0609c403608925f60851646083a9c60773f760772d060640e36063893603a020601e94e6012a475ff838b5ff09b15fe21dd5fad0a45f852b75f611655f374125f273ef5eb595c5ea9afa5e5dbd85e4b34f5e479bf5e4418d5e1f91f5df2bd35df12eb5dc526b, 0x64d936f64c999864c4a1b6467aa46463107640491463f01aa63eead263e097463c687163ba99963a337d6391b2a634805c633085e632e96c62e3b3262da83362d43bb6286105625e01462461856244183622a192619d1bd619589761789de616e40b616c1fa616137c6152a7e6148835, 0x6912846690e16068d8beb68a40176888b666844860682790f680b8dd676ab24676a20b66f6bd466f01e566e91e866c13ee66b6bf066b30806682b43667387c66558c7661d3cc6602afc65e739065da269657f3c6656633f654d1396534c3065282856527c07651b17d65023b264df066, 0x6d1e8bc6d100b06d03a926ce30c46cb0a186c671786c573886c028f46bf48cd6bdaadd6bd62bf6bd0a376bc93c46bbeb456b8e40d6b7522b6b518b46b39b856b2f3116b1013f6ada1ba6aceac26a9c19c6a92aa36a818386a41ab469c40a86993ada698b8876966272695d25a6916355, 0x70fbbc570ee06c70e238270b39197097103704a406703ca42700d9c86fc73076fc31496f9f11b6f9d8676f96abd6f741406f569e46f27c1b6f139ef6f079cb6ec109a6e918476e608db6e5c2a66e3e3626e2b1c26e213606dca05d6d8521c6d5b1476d533fd6d5280f6d4024b6d2d2b6, 0x74758417445bc774389f174334367420a2473f63e373f610173e7ad873da82973d283a73c391873c122073a81ee7395010737eb0872feae472cf38972b3a517298157726db167267a197226aa77216994720132f71db8c871ae2b0719189971852b571783af71711c7714f40571041a4, 0x77611e1775c38c775504f772c0f2771bbca770e8f376f92d976f48b276cd85076cd37a76b788276ac028768bbde76881eb764a0c6764816d764291d762ea8b75fe3e975faa9d75e11fc75d49b4759bbdb7588be1756d16f75688ce75473377535bdf752790c75038bf74fe09474d01c1, 0x7c6887b7c65aad7c59a967c211ce7c052397c032ab7bee2cf7bdc8dc7baaa667b9ea8e7b93a7b7b558be7b2b9f57b1f4347b0228d7a6e3137a5c03e79ddbdc79920d97949aed793e3ff7924a17790c3dd78e12c878db37778b795678250907814b49780c22877bdb3677683067761437, 0x7fd70ca7fc1a7a7fba0ab7f931967ed22ef7ed01f97eb7b317e9bb727e660f87df79547daeb587da39377da38857d9c1e67d959a27d5919d7d482e17d158457d078897cd22167cc5bb37cb60c37ca3b027c6e8d0]⟩

private def repPencil15 : Pencil_B1 := ⟨0x3ba96fa0bef4179b37392ffb583b043d8, 0x70290a004417e0b112e5190b2531a4a6c0, [], #[0x2a19f302862b8027f8290277bcd026d38e02629df02321700226a20021e0a101dc8f301ce27f01cbae1019f87b018ab810176b69016e23301568b3014a33601398520125ad60122b6b00c6ad900b420e009540e0082236006182e005f013005cacc00339920020a050015ab70011120, 0x5b834a0593212057d9d4056eaa9054da2a05383d2052914f04f1bb104c816804c48d404971f4046730e044e27b0446a1b043b250042b8aa041e8500418b9c040f0b403f01bf03ca24903a3877038d01803791c60338b3e032a3c3030a8e003061ef02fe85d02fdbd802b7b5f02b39ea, 0x87a93d086493b080eb5908062c007f21b007e19fc07ce97807c137507bf40c079f36207549e2072d04e07169c206fcaa806e595006e299606c207306bd12b06b832906a6ad8067dba306762990674a29066280e062ea59061e2a1061c8f7061792206150b705fa17605c735205bc420, 0xd1d3190d0eaf60d0dbeb0ccbb1b0cad3790c299b70c0123a0bff06f0bbbbf60bb214c0baf1450b95a9b0b0cb1d0b092420a5789d0a578160a4e0f60a339830a0100609cebfc09c12ab09a3a3209882d509778d1096321309503af094321d093d0ae08dc29708d1b3b08c42730892834, 0x1254af0124589411e89d311e408e117b2091171bfb114ac17114a1fb11339271115b0c102c3d90fb887c0fb83680fac0af0f6939d0f5d0df0f4b0490f3e2e80f2fb3d0e8e2ad0e7093c0e643b60e4f2d70e3581f0da3b730da03a10d969230d894360d863640d69b8d0d632cd0d3e9f9, 0x17082151697ae0168b868161d08a15f32fe15bb9f7159ba0f1586b921578bff15229c414f1bde14eb8a014dfa7914b387114ab3cb14801f814713ef14122c613c591213b23bb13920db133f0eb12fe24412f216212b001412acc12129c2af127714d12763ba126db33126c26d12681af, 0x1adf8c81a7fb391a568a91a55aa31a392c71a291431a1c3231a18b8c1a132ce1a041d71a0039a19ea1f119e09e4199637c1952bac193ea3d1937b371936abf1909835187380b185eb2e1828038182631c18169b217fd8cc17f8a2d17d79db17b13b5178c9d217541661738064171781e, 0x1e84be81e420251e3d8271e3b2211e3301a1e0c3001d7f17b1d4d8411d4a2eb1d23b961ce5ac51cd2c1a1c899bb1c7c0e11c6e0481c670fc1c382831c37b201c26a8c1c1fada1bfe8871bfbb5b1bcfba81ba2b551b9f1a21b803a41b41a701b1bb351afea311af5be61af18dc1ae1851, 0x21d41ff219f8222166800214db91213d8e221392892126a7820ff1c520e317720b29aa209fafd208a293207abed2077bc6204c9bc204c84420443ab20001631ff4b421ff19391fefa261fe4c2e1fe289c1fc885c1fc0a341fa63741f983181f8a9fa1f4b1e51f31bc01f1241e1f103df, 0x26b43c226b31cb263486a25d09f025ae2a72557198254bb6124f0a46248fa41246b8ad24680f9245a8ce23c5c0123b397223a914723a2b14238d96d237589923610dd235c01922b9ba022ae87222a8b9022842ee225b1332253a65223b10d221f89a221809722003dd21f9a3f21e324d, 0x298696b29663fa294fb2b29493da28d734128d4aa628d432d28ce80828bd98728af40228a4188287035e286316c284fbf92849069282ac2f28120f1280e83627f227c27e319927db9cc27cc07a278e971277e41f2745263273ba3e273514e272dae427091e126ed30926cdadb26b6296, 0x2dce89b2d97bad2d8ab6a2d58b502d230d62d1f28a2d0ea772d041042ce32f12cc33c82c9c0ec2c831eb2c2c3652bf39ee2bf339e2baf87e2b9baa02b8f2ed2b5f9f22b321262b2911e2b1f9492b112f52b041c92a7b9fd2a5b2512a1dbe32a0f0a22a0401129f40ef29c6be729b0c37, 0x30bb95230ba3b3307c9173070b88306b0553063a0c305f9cf3055096302e890302d0592ffc1652fec0812fba2b02f8a37a2f6d1422f600b22f5901d2f52bcf2f4797d2f3b9902f174212ee0bbf2ec790e2e9793e2e912de2e900c12e8ec222e7ab012e5619b2e183492dfa2ec2dd1a94, 0x347305834338d93432bb2342732a34239a9340f36c33ca23933891953355225334998a332109e331b35c32f292d32efa4832ef42332b19da32af3f2326d363324ab02322b0c93224433322193832151a131ef3f431c198631a829a31640ee315b1a73131b3230d890f30d49e830bf810, 0x38ac9ba385d38a3846b6d3837b123816b22380139337f0bdc37da05a37bc9b537a2afb378b25e376aaba376504d371013536a5387368bb05368996f36703d5365fb17365f25f363b26a3634a5d36061c335a7c08356b9ae3564b83354f21c3524103351619734fb2fc34ca80234989e3, 0x3c0a3e43c01c2a3bf41fe3bd727d3b619573b602f23b562353b1aa5b3b129583b1224b3b094253aed0153ada3ee3ad41813ac31ac3a81ab33a6b0f83a590fb3a4d1803a4137d3a1babe39fb1d939f78a739e942839dab15395fb8939533be392fbe5392f086390890738f785438b2c1d, 0x3fda8c23fd2af33fbf26b3fac00d3f8fa143f7b30f3f772693f6ca473f5a8373f4d0ed3f412303f2831e3f281243f0a97f3ef7a863e710233e5597a3e18a9e3d959a53d92a7a3d872873d7f3863d6483f3d329b43d200cd3cca1133cc80033cb8b0d3c85b4d3c6fa663c631f53c56a2b, 0x42d7a2e42d490842cf37642b088f4297c0d428e00a42671844265093425132f423822f4227140420ba80420133f41f1b8041df8d241da8fe41cf3db41c313a413e08041292c24115ad04111ac140debf840c91a440c49544081240407ec2d4079410406f918404284f403d9603ff3276, 0x46fba7446f4add46e610646b08e446888f2467436f4671b2546671854641a2c463714845f135645bb812458e898456c86b45542604547105452d267452b15944cc328449325544740fd444eba6440cb9f43ea8f043c0a4f43b6879438235a436a406434cbb7433b41442ff0b842dcbbd, 0x4b0d0754b05b674ae115d4ace4294a878e34a6d08c4a6433a4a3614a4a182064a17c054a032c949aa2b649a4bc4499505e4985b3c49819e049759114958b584957919492f28b48fdbd448cca6f48c7bb0489c2d34898017487c87047dda3847931d8478d88b4779b57473ea9d4724c0a, 0x4f748e64f678da4f51a904ef803c4ef18894ee1c0b4ed112e4ece11d4e8d1b84e79c044e6592c4e2daca4d7d82b4d3da0a4ca598b4ca32dc4c7f4114c7005b4c6b98f4c692454c690614c4e0f54c308d84c258bc4c17b264bf58b64bf33b84bc89ce4b9a0e54b671154b3bb404b3186c, 0x531e8a552fc2a252e10c652d301b52d0033525c95e522ab85521422251e4b7e51df8b151da8b951d52bc51d1abb51b70c3517104a51630395139399512a19151239e7510d083510c398510615f50fba0350bfb6050b883b50a58f45034b48501c8ab4ffa3fd4ff09284fdbafa4fb784c, 0x570c94656fb19356a4bfe5698c00564c18c5601ba955e803255e407d55a9b725588ad4555f2b1555d99d554611a553f8bd552b8be54e92ac54c114154baa7e54a697554951a65491969548eb43548db03548a9105489c2754703515418078541727553e0b9b53db21f53c28455330ae6, 0x5a502f75a461d65a372435a359015a2598d5a0a0405a041dc59c62ff59308d3592900c591e961591c97e59069b958e634f58e23e258caaef58ca8d058c9b9558c6b34588115a585a82f584f295584cbbc581e9025803bc557e985357d31ad5777b045747c15573c0575718218571283d, 0x5d38a585d319c75d2e2bd5d202105d1ca115d19a815d020925cf20a65ce5a915cc84315cb629f5caebd15cac9f65ca9b845c813275c3f2aa5c2e8ea5c1a8cb5bfe23c5bf09675bd13d05b7883a5b750a85b749c15b4e8b55b4d89f5b331945b16b105b10c195ac8b7f5a7182a5a638cf, 0x6110bea610193460d095b60cc83e60b841b609f8476072174605f377604c0e8603837b5faa1bd5f930e95f8f2a45f6c4355f600745f54a235f3a2045f231de5f141215f111ca5ebd3ca5e989825e7611b5e542a55e4326c5e208bb5db19795dae9535daaaae5da790b5d6ab465d5fac3, 0x6543a5c6533a07650e16a64ce2d264ab031644c1736406a5663af0b063ad95663aa20b63aa07f6392a84637719f6336bec62faae762f72b262f43f362ed22762bd31162adab962a79d5629bba262638c46245c34620f06662058bf620092561e5a2861e08c76152bf7614caf46130254, 0x69661d1695bbe069554166952b94694fb4e694ec18691213f68cfc1368988c5689720167c630767c1ae367bfb1f678b06e677eb5367609ab675fa92675231a6702c3066b702d66b31d0665624a65eca8865ea26465da9b665cc3c7659d11f659219a658f382656842465548ca6550345, 0x6d8b3c16d092d16ce7a576cd20016cbe11c6c7c1516c5b4036c0d2b56becb476bc98956bab2826ba80ac6ba00436b809166b741146b628076b619c86b0915c6affc326af020d6ae68636adf0a46ab08d56a8b88d6a792cf6a5c8626a439316a42a5a69e4b0869de93669c41dd6991bf0, 0x70f7a1970dc86070c888570ba42c70a5932709e28e707b262707ab0b707025370653d77028bb46ff1a1a6fdf3716fbfb136fb8bf16f6fb446f512ea6f2a0656efda4e6efb1c06ee5a986ee099c6ec8c096ec33316ec086d6e9b0916e5cbce6e5ca1e6e48bd36db43386da81b16da5a68, 0x74e33f574963cc7484be174793167471252746e84b746826e7465be9746182c74549e674002e973d4a9c73d0b3073be2f973a9272738a00573893a5736581c734e285733502872be88272b000f71f419e71f3b6e71ec92971d004671c593771adaf8719aa61717c34b71380207104100, 0x785598e78391b378383b9780c84277d4c2b77cbb2177c240f77b58c0778a12f77763a7776037877590a377512e2774db2477293d6771c96476f295576c105f76b9c2676a541c765a1a8763e8677614adf760d9e975af109756b22475599be752894b750397c74ff9a074ee00974e7217, 0x7c138de7bca8e77b9e3aa7b82b5d7b7590a7b3b0567b141ec7b0423b7ae82007ae10d77adc0307ad99447acfac47ac44077a1890c7a0139779f416e79bb23779a7a0879a19a379a02717985076797082479620047953ae579320ba791da8f78cb98978ca08878b63ae787092a78578fa, 0x7fdb3c97fda8847fd3ab47f3338b7ed924c7e86b067e4f32c7e452167e19b547e0e0267de1a027de18ff7db128d7d8b9307d732c87d501ed7d1e3667d033707cda9cd7c9cb4c7c6b30a7c6ab8f7c412cb7c14021]⟩

private def repPencil16 : Pencil_B1 := ⟨0x607912f95a7b0857549acb8d2919383363, 0x1368aa734f7506d164dd33c39446febdda, [(59769, 0x402000000)], #[0x349258033b88902e796402d5a0e02ce83b02bfb04028928f028423b02723ff0262a3301edb7e01e489f01dcc0201830ad016d1be015f1ff011220d010112a00f4a9800f1aa100dc2cd00c192300af81300a0ba40085284007f0160070088003e94600230ce00202c0000e8170003078, 0x66ca780662833065c35b064db250648bc805e722505b896b05a3a000591ba8058d97605840a30556c1705491b804ecc2f04e833c04e48c104df35404bd9b504b53f2049018f0472857045496d044e8480444a8d0439b1303ca3af03c9ac303c895e03b1c2d039c85b039835c0355007, 0x94b1f408ee8bd08ea36f08e6aa208c796008ba2f208a1b57089a18e088da6908751c10854a5108540dd084ca4a084326f083bbf107dc3ba07dc20a07a781c0793020076bbeb0754a53071124706fe3f706f311e06e810106e61a406df3bc06d030806c4ad106a08a706901fb067b89c, 0xc4a2b80c2436c0c1f9560bf53b90bec3020bd689b0bc7bb60bb4ae30b923aa0b8db680b8aa3d0b479aa0b3e1f30b1ca660afda4c0aacafc0a7d3d60a751480a5703d0a4d21c09df30b09da90809cb08309c930a09c3a0409c0b3409b59fe09b034c09ac8b5098d0fb096c8ec095a810, 0x10658fc1037b8910011c40ff03760fd818b0fb83820fad9b30fa92810f98b980f5741f0f55b7b0f552d40f54a560f499c90f441900f251f10ef939c0ef6b650ea11c30e514230e4e4250e1e83c0e0c0e30e020310d588ab0d441d10d33ae10d1ebb50cf78da0c6e2520c6a84f0c63a15, 0x13913d21381a75137b84513738001325b4e130da4312e000e12b60c912ab95b1294b07127faad1273949125894c12578e8123cc04121141c120f93f12091df11c71f911b82d81199ad0118db3510cd08a10bbaee10a292f10a18ba109f0c5109917b108e2e7108bace108b2e210828e9, 0x17c8bc417bab531796a8e17570c016e63ea16de898167ea46167d834166640f16258d315ca8d0159f29715509d515410f115311f614e798614cb2e6146ca2c1468859142fb22140111913ffbbe13f2a2113dabb213cc21213ca0cd13b386213b31ec13ae2e413ad80113a59d7139f05d, 0x1b4b1af1b401e31b323f91b299ad1b0bc321b010fa1afab881aca0d51aa301d1a932721a8c3331a852181a4cb941a342e81a078c619f418319f13731969bda195a96f19403e418ec0d418dd00918d11ed18ba1091897261188e00a187712518508a1182e11a181e2c217e6b7c17e0250, 0x1ed63291eb8ad21eb22391e900a81e4595f1e2200d1dfc1d41dea8bc1dd496c1dd42161da30461d1ca681cfe38c1cf3c0d1cea4211ce0c131cd29811cc633d1cc39381c842551c640601c5d9c21c1eb6a1c01bc01bf8b521bf5bad1bb58f31ba59021b950121b8321d1b643c51b56306, 0x2290120223d1ac222631c21fa15921cf19d21bd3bf21951c82146248213106a212e21e212887d2124157212382b211a9fd2117b5620ffba120b342a209bbac2099958207e41d2068875203fa27201fa9e1ffdb1a1fc43671fba2f71f558b71f4c8441f108c41ef40cb1ef09f01edd23a, 0x25bc36325bb1f82588be8257c0d92560b8e25230db2521ad624af90e24799e82467c06245e06f245a100244aadb242ca9124113a7240a094239f90623923a0237eb41237e8852376141236c41e236643123660b2231e14f231a16222e83dc22bc19322b3af622ae18c22a5400229c93e, 0x29892922976435296c254294e2762932b5f291b26728dc35e28c702628a808e28999752870a7b282592927db33727b1b3227a623c27648d1273e1cd27218af271f01a26fe87626d020926cd32b26cc25f26ad0d82657b5826431a1261312e261280c25fe03225ee11325d189725c38b0, 0x2da2b9f2da11352d6e1eb2d459bb2d032412c9a9472c6cb552c383ef2c1ea3e2c081692be3b772b941112b90bcf2b6a3142b589d62b239ee2b1a0d72b153832b0cb812a853612a7fa6b2a43a442a334242a30a062a1faef2a1002929e927729dc3e229ac1b4299d1052993a2f298b880, 0x31479a330c7a5c30c1a7130a73c23087c283074bfe305fa96305c30530312102fe61d22fb13722fa03782f712642f133872f028302ef8af02edd2572ecd4342ea38bf2e9ab462e883742e6b83e2e680c82e653ab2e5a3242e480c22e411872e2eb202e0e04c2e0a3a62e009a22ddb41b, 0x362c3f0360ab2c3609b4f360680835dfc2735df2cf35b090c35afb3f356e96335522f334cd32134af3d73450944341b369341991d341229f340491733fd2b633f708f33bdb66335d2953330904330b40b32ad01b32a8a28327986d3275bc1321faf831a628931a199f31a098a319ba31, 0x39b1a4d39a7be73977ad9392f9fc3929047392730e38ff82438fdab238f988738ce89a38cab3038ab28c38a81a838a541638a3a65387128a386e3d4385225a3841a2a37c9b6237c426d37912e5377310a374e8ea36d807a36d700436a92cc36a2a8b36881c0368613d363e068362f207, 0x3cec8a63cc6aea3c911663c8c4073c890503c790273c758793c1a3593c10bc63c0f9373bfd1e03bf207c3bd60e03bc724b3ba68a53b8b2d53b843cb3b7f3d13b6ea4f3b5f92b3b432ae3b0f14b3ae48963aa241a3a9e1b03a5d8ed39deb9a39c217c39c1a7d39c022439b5b7d39b5916, 0x4142979412b15a412199240f08e14051aab403eac6403d91f3fff9453ff8b8a3fcf85f3fce14d3fbc1d83f8cb5d3f7738d3f1aafe3f15ab93ebc90d3eaaabb3ea7af13e81b863e691b73e68a7f3e67acb3df43233de61673dd0bd33dc3a223da7a833da0aa83d581d93d32b393d12a63, 0x457f822455a130454404144e882c44e32364477b28445e980445505443ef39e43ef331439ebcd4378397432cb2d4317bf6430212142e834542c32fb42bbc034274971424a1c6424997f42340d641f1bb741e905141d3a8241cfb9d41a420f4191028418812d417b01f41538f74152928, 0x48bf0b64878933485c9d34859c2c48570934811a3547e931f47e7a2b47e738447bc8ac479e87f4795184478d853478502a4774bce474db964748273471f349471c8c746e6b6e46deb0f46d9abc46bf0d2469c9b14699a6c468e203466fb36466e073466582d46200184608bf545f9c05, 0x4e5e1db4e5bc104e492a64e3e9124e1fbfd4d5a2c94cfd1894cef9034cdd2ec4cdb0a04c601bc4c418904c40c2b4be5add4b9f0844b4a0384b0e2a94a8c3de4a76bbd4a5eb714a489244a483fb49fa15c49d83ed49cf03a49be978499126a495c0b4493e8054912b0c48f68bb48d134a, 0x522318d520a2dc5209ac551de06651b5c2e51b489d5180ab7517e3a5517508d5165bb3514e837510a8aa50c0b0350b21b2507d82550781b6505688c5049c154fc49ef4f882f44f868e54f5c13c4f3d3b84f24a594f211394ec8bf34ec62bd4eb32a44e9c3d04e9a31e4e783b44e771ae, 0x5546a62553c433553a34d54f837a54da12254d68b154d436054c9c1854af3d5549f1e9549d9e65495b92544fb7f544da17543f8df54378cc54342aa5392b0153908f8538d9f553818fe536e1e55359955534d8745342ada532fa5b532f25e52e484d529a858529a0b8529990f524a342, 0x59948f4597e06e597c232594286c592b08658fe2ac58f396e58ec87258e59a5589990758841ea5853161582789158048635801be1580004a57fb92657d7c1257cdb80578c414578540a571f8f556f0a4956bd82e56938a256502eb55bca9d55ba3155599be9558ca025589a7c554a08b, 0x5d8f1f25d7db095d50b2f5d2f2305d2434b5cf3a3f5ccca195cac8435c9b1e45c74a295c4a8195c419c75bb9a425bb94115b541545b463d95b31a7e5b130f95b07a1f5b050215b02b915afa1d05ac84095a8b29c5a8b20c5a7619e5a5a4085a32c3759e784059c10a459a111559a026e, 0x61299f7611a803611684260eda9460e480b60c88ee6066c22605f12c604d8e46042b43603606b5fb0b6d5f7e04e5f5e0815f411775effb405eed1e25ee3bfc5ec925d5e9407e5e6833e5e673855e3b0c35e351965e220365e208b95e1c2be5de73e35de30555de02c75dd6ac45dc0936, 0x64c9aaf64c982f64bb15d64b701e64a0056646d951646ab276427ab16416285640987163742a063648de630c8a9630320162f114362d13c762b90b362aa17362a2300629f882629e91c627f223626c1826267127624c052620a237620091b61a4b1661a4864618a0f26179998614bc19, 0x68fd2a3687a092684c877683ebee6836835682799c6825299681c9ba67e511867c78ae67b4b0d67b321b679bb1267188e666efa3866883ec667296a665e9526640972663c0cf660c97a660318565fdab365ea29a65e92fd65c494265ab2886583049657089e654bab564f027964de395, 0x6cdca346c7ebb06c5db476c3a1cf6c262456c11a806c062936bd01316bcf1de6bbdae06b551dd6b522ed6b36a606b203186af421a6af32266aeb2c86a618ca6a513446a3e84b6a211996a1c0dc6a0eb9b69fa02369eda1369ae86569a8899693f0ef69323dd692e2ff6921c0c69210ff, 0x7042165703531770132146ffd14a6feec016fb12ba6f984296f849a66f56b2e6f269326ed810b6ea78676e7e3106e7cb516e5522d6e4a99b6e3b0f66e1b3bb6e161b96dfdbb16df1a086df11c56dcd9916dc5a2e6db39686d9db936d4d38f6d469a76d3abc96d3805a6d2a9ca6ce8afa, 0x74af364747aa4e744e869740f09573a7940736c2057356bf47343c20732a014731c9a973081cb730381572fe9a072cebc372b585e72a60fd7288c36727f8e7724132671d281171bd1cc7178220716f970716ea0b71669ab711dad770da93b70c92b070af91070a49bd707f3e0705987b, 0x78b10397861bf878489fa783bbdf783133877cd2a577b29e177a29e7778638b77552a7774ea9077430f076f58eb76b73d8768440e765e3fa765794e76371ce76291dc75f899575dca7075d61da7558430752fb2a74f3bca74eabae74d685c74bd80f74bcb7574bca9b74bc98874b717d, 0x7cb73997cb293a7cad0e27c783797c53ba27c30bdb7bfd0027bec3cc7bd61747b99aca7b392de7b38a877b1e31d7ac43a37aa2be57aa1a407a74ae97a700be7a18b5a79d5b6b79ca2f979b7ba979a5ac179a42df796a1977969b3b795d3117954953794099a7909b3a78ef86178d4350, 0x7fe317e7fd69347f7ca867f653907f419147f3b8707f21a117f163197f140067f0abe67ea89bf7e8d9947e8583f7e493487defad37dddaf57d942b47d923707d6d2bf7d5ba7a7d3e4267d0f2747d0831b7cce150]⟩

private def repPencil17 : Pencil_B1 := ⟨0x6ebdb46057f72dcbd6ff40789128d8533a, 0x5aa99914c287e9aea47b086b3053662aed, [(37918, 0x20001)], #[0x2df3a602c49bc02c322b02c105902941c802793d8026a165025342b025195c02010ca01ff3d201f81f201e43f601d299101c7240019a9ee0198922018e84e0170afe015e97501392650127c2400e7bfb00e609c00e1a7800bfc3000aaa7e00a18900080b0000789c5005089a003998b, 0x66d31a0653199063c0780616bc205bd8c8058da800584aaf057daf8057785d056f8a4052709b051d86605011f604ebbea04c496404bd85a049c188048d4320462369045ca7204232f00420423040c87703e73d603bfaa9038d36403892fb038790203733b4034bbb3033f16702fd9de, 0xa0312c09dcada09dc90909d88f709ca0ad09ab06b097326d093bb3e09389530916386090e12908f341a08cf9f108c5a8208709a9086206f08480b808333a4080e9b607fc02507e502e07e1abf07b4b0b07913ee07773dc07692ec0767b3007321c2071722306f8b7006f520106c5a3a, 0xcc49900c96a350c8c9280c440130c3a1780c261570c102870c099ea0c040e50be92500be19860bb42b70ba08210b9f39f0b6f1120b62c040b58bae0b409f40b30ac80b2598e0b1683d0ac3a930ab32770aab30a0aa48ea0aa33280a800a50a5228b0a2c0c60a16b340a11a8e0a0d142, 0x109c04c1051b4e0f6cb430f643790f63bba0f5f3ff0f5e9fc0f478330f469b10f263590f119e90ee73d70e89ab50e7c9720e690ec0e3a0890e262580e1c12d0e11b110e0d8420df28870dd29e00dc69df0dbf83a0da7adf0da7a690da637b0d9e8650d900840d5a2e00d2e8ac0d11be2, 0x14159ef13e6bac13d824713be24f13a1c151374b731322360131882713028ba1300ac512fd05f12eb2e212e795d12c1a9212c01f712851e7123e0be123d982120c3bd11c634b11aa34f1184085117b147115d9131148c1e112d25b110d0d5110bb2710ea9a610be0bb10a798310a30f8, 0x1835bfd181e32d17ea95017b116217459bf17293c316f23a116bc20f16b236d169b9bb169aa33164282d162187e15d529815b10cf15ac20315a99ff15a78e015970e31592304153e8c714d3bbb14b894614a20a7149e026149691e147521b1473046146f92314538321428bad1427ab1, 0x1d530a21d309261d308221d0c8d31cd5a511cc301e1c160bc1bf21551bbd8151b9bbc91b9aaa01b75c0c1b4b8af1b1ab151b0232e1a9ca391a97abb1a8b0ce1a6fc131a6c3251a40a211a2f38919de27519cc11a19a898d1973b0319530601921ac418c634018b932f1864b751857a66, 0x210398a20ea1cc20e81aa20b1a2220a3a8a2064802200a82a1fff01d1fdeb321fb09321f97b3f1f773f71f672911f5d1dd1f53add1f43a151f35c071f04ac21ebd3a81eb81371e8c3291e7280f1e4e3ef1e3f2531de71101de42f41dbea0c1db09a41dae3f01da1ba91d9d3921d94bb5, 0x246c028244d346242380e241796623ee11523c9bc023c83de23c803b23b4880236ba30234ec0e231904522e81da227e073224c31c22420c0223312121f7b8e21f68e821f283021f132021d5af321c5a7921b1c18217498c21700b9216131921562e9213f22f213a07b2123bd12122204, 0x27e343727c794a27b88b127b2097274803f271081c270d339270186126f517026a086d265d2d9264e9e5264c38f2631a6f2614a09260617a260421725e5c3325e31c925e13b825d035625b342225ae14425a434a25740112541a7a2531b9524ee322249b30d2498a26247da1e247235e, 0x2b8e0e42b5b0d42b3988f2b2a0862ade13f2ad10692aca29f2ac8a072abc17f2aadb0e2a7f0ed2a7dacf2a70bc72a4fb912a390a02a372f92a2337829e4038293640f293294c292c21829289f9291986a28ec13128b48cd289482f2839050282f19e282d8d7282c2572826b02281d099, 0x2f9029c2f892682f86beb2f283142f043372f0395f2edec252ecdb932eb91342ea39182e948642e1f14d2e0b2992dedad42de0a742dd8b9b2db7a672da62c62da139d2d8221f2d4603e2d3522d2d132f22cf98c42cc52a22ca90092c9ca3e2c98b362c583f42c5635d2bf314f2b9519c, 0x32a28e73290a6131dc9a531b936e31acc2c31a68a131683f231640a9311f21331120c2310337130e713e30e09fb30dc88130d787d30ccacc30ca2a830a5b54309b01030942f630849bd3057c10303fbd9303ba0630300ef300e952300d0c92ff6a342feda7b2fc2ae52fb3b2b2fab0d8, 0x35abc1f35a227d357810d355fc0635562c1352f0df352ca94352000c350332634fc3f934f2c2134e7b7e34d6adc34b38d1347099a34708793464bf5343bb3134391fa33f128833ed20233ccb5333a98d0339cbfc33891ed33878d63383823336b195335d1d232f399332d99b432cc14b, 0x382ab1638239ba3821a9637ffbb037e607037cc07c37bc93a37b68f937a700137a09c1378d2d33784a383752130374f0f5374c940372da593715355371516e370415137010ff36e996136bf28d36b38fd36891d3367e20e364d06e3626be735ed38b35e6b7d35c42d135c03a235bf16b, 0x3bc4a6a3bb7c193b9688c3b8837a3b7d3c43b63b673b618033b3c97c3b0484b3aa3aba3aa2c263aa1a443a5bbd53a4d8243a2d3743a1a9b93a18b5c3a178343a1506c3a141c339d91ad39c01f539b5bc639b4154394730c393c2d53933c2f38d700538c9ade38aca8638518c5383b141, 0x41601dc4107a1040fc37f40d39d7407d2834079bc840748544067c274040b76402ea19400aa413fcd9db3fa32fc3f6e0d93f0242e3ebd3903eb4c1d3eb13963dd71af3da08f03d8cb573d7109d3d481cb3d150473d1020a3c7c2113c5aab03c491083bf1b3c3be030f3bdc8193bca39e, 0x45adb3b4570800452fb63452490c450039444ee1b244d893644b53b9449d2e144953a54493aee4483abc447511f4415c1c441113343cb959438685743768a8432e8d242f903c42ec00b42de31f42d9b4242d4348429ac2d426810442621b3423939a422825e4221ba041b590a4178960, 0x49b004a49780434965aae491303748e019848beb7c48919fd4864ab4486333348361ca482f87647f436847ee29047e729747a03af47921d04789a48476224a471d14546fa35a46c4bdd46acbe54665b1b4658018464634d4626048460790545fd0da45f195e45d898045cd29545b82e6, 0x4cb42cb4ca736b4c963124c580a34c482eb4c3527f4c342424c31ac04c2d90e4c2640d4bcb99f4bb72a54b9a08d4b99ad24b918f34b8833a4b82b3d4b7e3104b74aa64b0d3844b0110b4ad0c144a9fa3d4a989f84a613244a5d3ca4a0f2144a0f1924a0f0fb4a048c149ff1a249c02fa, 0x51361d650b138750a99a050a888b50a63ce508bbd0507316d506dad6503c8554fefa6b4fe43994fc02274fa7ace4f80c054f5bac94f498e94f281774f1b96f4eac8fa4e8e9a84e2d8584e294094e02a164db797b4d8dc354d6b89f4d5d1f34cea81f4cdf90f4cd79274ccdc1b4cc8bdb, 0x5541a37551c1e154eb90754b13c154a740a54a62fd547320054321be53f18b453dc19653ba83153a42cd539ebed53501c0534bbdf5314ae752eca4b52bc97e52b6b1d525f2085252417524601b524238252220f2521082b520b9845200a0551f098f51c9894518aa1d51508955147a64, 0x5a2ea5459ea85e59d317359c3bfe59ba29e59b91ab59a1af1596a3625965974592340b5917a7c58d441158ca28558b111658a99e8587a8175850281582db5f581aa6c5802b65579f85b579a1ae5734229572ac0356f486756c4b6f56c026e5687ab3565f3ec562f81655b3271559f99b, 0x5ea29855e861d95e538eb5e25b835e0f84f5e051005dd64205dd28625daba605d79b455d4bb8d5d482325d312b25d211035cba1355c75b185c38baa5c30a1c5bfd0365b62ab65b613e45b5a0de5b3117d5b0c9b75af93515ad98cc5ad20885aac25d5a971635a739cf5a628ee5a50a5a, 0x61a1377616b2e3612c044611b24c6116171611604d610f284610c9c760f8b6c60f408360eeabd60e4b2c60ca23f60510535ff838c5fe013c5fc09c45f8a8045f873a75f38a0d5f1e92a5f1b2ac5f0b1cd5efd99d5ee52285ee329a5ece35b5ebf0fc5eb688e5eb229d5eb13cb5eadbd3, 0x6550a70653b436651934964fa16964f0ab864df9a764c11ec649d8ab649413b648faa164240bf641b148640cbcf63e932a63bf35263bbb3563a7a9b63a0c346359b88634e3176343117634300a633ba0b632286362df24d62d5a1a62b61eb628b2e46278a2c624f8b6620f30561b8049, 0x68d01a368c201a68ad8c368ab0fe6887b06687a2ea681014367e218167c924567a341267a03a36787bb7674e14e6711a4966ed9b066ed3e066d992566d00b36681aff667c007664baa7660931e65e9b3865e2b9c65df14965bf8f165a4bf3658c3ab6572197656907265678356563428, 0x6d143216d112a46cd82db6c9a87f6c870086c56b586c101066bfb0396bcf0b26b9fb086b9aa5c6b7b2366b6809e6b609876b5d0dc6b2712b6b081116af73986ae73816ad78dd6acc8e16ab33bf6aa90b76a973bc6a92b6a6a552566a292e869fe9e669e612f69ca0b56975be668e4068, 0x711a80d710009670c89e370962d8703285170311146ff1b976ff01ce6fc69d56fc625f6fb90826f9f1246f810756f7285c6f3691c6f2bad06f2128f6f170206ef3a4e6ebba2a6eb391d6eae1e46e87ac76e76b8a6e463666e0fbf86dc707a6db82ab6db04016d970296d831d16d3b920, 0x75f134c75bb00675b51fe759c892751019474f63cc74e004174bca31749e1c674279d874059587393139738eb097371b01737196a736e1a173489687335ab972ea3e972de2f772d1aaa72a395a72212737220aad71c7bf171acbbe71a81b871728f67170a25714fb44712c3b67122a43, 0x7b21a247b1b4317b01a207ae03e37adf2467a952ed7a940937a800e67a5bc087a2e01479f6abe79e0be879b7ad779a13fa799e938793a9b579162f578beb0778781f07867416785f0db785782c7840aa3783e05278070f4774295676d707476c38b076a23cd766c252761c96c7612b50, 0x7df3bda7ded3e17dd82557dd6a2e7dc4c027daa0ae7da523c7da08567d8f13d7d74ac37d510987d219797d183617d010a67cf59e27ce7aef7cde8127cd2a8c7cbf0e27c7ac007c609ac7c428717c340cb7c26b477bf39197b74a637b62b237b5d8aa7b418bd7b3623b7b2cb857b29a62, 0x7fdf4297fd892e7fd4b137fa6a127f90bb27f8f3417f7f2767f779767f6cb807f45bb17f421d47f25bd47f241897efba897ed48917ebac2a7e9911b7e8908a7e382ca7e2d95b7e1c1017e1b8407e0f3727e07bc5]⟩

private def repPencil18 : Pencil_B1 := ⟨0x6d4eabfbdf2548a397914130f1c8a0e7fa, 0x405b065ddf81c698b3c4199438ccca1898, [], #[0x3a300e039c04303741ef033c36c0329b810319a15030c9c903031a202e125002d41a502b041b02881930286340025a0f4020fa5601ebb9801ce32d01ac93c019ab99018fb28018ba4101889b00187ba901868650172123014caa0012089b00a922f009b22500711af0038ab00025090, 0x8250a508030b1080006307c641307a8bf90780259075b812075a04d07363fd0706b36065d0fe063f283062d9c8061f23d05efc3105e58940593203058938505690190534a4604df11d04ddb9a04ddac104b5a970453a6e04130310407acd0407105040541603fc99203e78d703dc125, 0xae19480ac9bfb0a8ab4d0a89be30a7e80a0a75ab80a6c8be0a403250a35b690a1801c0a138bf0a0d41709e002e09b343409b2b3c09951c6097d108096d9bf095815b08f4a2c08f034808b8c02089f00c089e40a0894b660893087087916c087419a08640a008500b708410f70830abf, 0xdc20890d998400d951ab0d392290d269cb0d2308f0ced2bd0ce73030cd595f0ccd0420caba490ca70ea0c871460c652d40c4fb5e0c042280bfcc180bfb24e0bbbb730bb127f0b9b2960b9823c0b89b800b758d00b5c0530b5ab7f0b4b0f60b3d1b70b0c1a60b09ab40b040e80afda30, 0x1136a1b111a9e5111727510dfa8a10b9aea105e387103b2d710240010feb2850fe6ad90fd2a600fc5b830f700c70f599940f4f3570f4635d0f348080f231e00f119470efca840eec2f30ee13b10edab8f0ed49f00ead3310ea0a200ea03ba0e7e9d80e6bbb00e628610e4b39e0dd0b86, 0x15bcb8d15ab9fd158b97d15869c5156490a1553be114e314f14dc87b14aeae01484b7513da20513ac37a13a093b13769b313293ce13260341314aac12ff39412f084412ebbae12da23e12c5b9712703701254984121419d11f8a4f11ef42a11e19ce11e13c811a52b5118f32a1149b0e, 0x1957c2d19548671945a3518f1b14186017e1848c37183399e18208ef1815baf17f6aa217d421417a989f17973d51772a70176f9ea17263cc1715c1a1709b5816f016f16bdb5016b908b16af94416a715416a5c36168419f167ca311621c0f160188415f286c15f081f15ed8ab15ce0cd, 0x1ca7c1d1c8cbec1c6934b1c2ea381c070bd1c002a31bf72bb1bf13a61bed2d11be11f41bb73a01bb0b011bb0af11b93bd11b482161b4086b1b3a9c21b1f02c1ab7adc1aa78541a8a8571a309901a2e8971a23b151a06b8b19ef3eb19d831819baa9b19a3b5f19890f219801421962264, 0x20718b3205a023203f218200a1bd1fb23331f700c51f6f08e1f473c61f1f8281ef49be1ef13231eefc351eedc141ec71811eb5abe1ea932c1e8e25a1e8b0c41e860761e7d8a81e6a0621e63ada1e28c251e0d3e61dfe1861de29881db49561da8b1d1d9b3ee1d85bc41d00b721cf1c00, 0x24732c4244db2024229eb24211e3240513e23ee81a23d817a23ca912237a2ae23789822377365236b3b2236a85023523b6233caa7233415e23159b122c49d122a4c0b22958e322838a9223a94521751df212c085212591721170cb2102bbe20e488d20db27e20c42a4209c36f208132e, 0x274fb05274d2432748a0f273083f272ea3b271e0b526f831026ce05926a23552681130265e364263285625fb3d625f536a25e5b5425b7978259d2e1255592a2550970254d3a32547a11254714a253a809252b26a2528a872503bc524f309d24cf40924a9233248f0ec24773612475341, 0x2bfe1892be29e82bbb0b22b3021f2ad23f12ab5bfe2aa410f2a892402a76b0b2a612aa2a5e9392a588ca2a462862a2712729e29db29dd16229ccb4f29bdb7c2965a7629330aa292b3a429138d628dd2a628ce174285eb8828569d227c4bca27b520e27a52ec278ca17277e89227559cf, 0x2fc69ae2fc42de2f8b1552f7940e2f579b42f3a13a2f278552ed185e2ed12c72ec83a72eb316b2eaf06d2ea536d2ea20512e7c31b2e6396a2e0e8fd2dea2ca2dc3c0c2d95b2b2d8e1b92d69a8c2cda3022cce95a2cc1b4e2c8626d2c72bab2c672222c5d20d2c573f52c41c282c0096d, 0x333287c332c2f2330217232e63c732c321332c18d832bc12f3266959324a9e931fe11631e593431ba07e319c95c318cb3e317e136317414e312539d3117309310fb60310a396310a18730f028130ed42730928e4308431730763373066a24304fa663041b432fea8cf2fdeb742fd01ac, 0x3768ad637558b937481633717363370a91536b0bef368041e3667239364f01b3649bc1361684a360226f35cd24735c3bb5357dbf73551a58354725e353a9fe34ee06634e886834d085f349b17f349692b3491be2348fba234712553461b8234309cd33fb12433da872335ca1a334f845, 0x3b4e8f53b4c20a3b221383ad2bcf3abd0fb3aa01673a94b0d3a779c13a6704b3a5fb163a508d33a492b73a3b31a39e3b1c3950078392cb5a39202c0391405239109c03909a9938ef1a738a6032388b07d3857c033857a01384da5d383516637e72c337c830c37bd9d037b791837829ed, 0x3f8a8963f848a73f6093f3f42c203f210933ef81643eccc053ebb95d3e5bb9b3e3384e3e0a0953ded2093de38333d92a123d8c8163d80ae53d7e33a3cf1afa3cdd0303cb71203c50aff3c5096e3c298063c10a2d3c022543bf09e73bebc043be9a363bd59a03bc0b673b68bb33b62b26, 0x449c0cc44850eb4435825443427a442c8db43e031943d7b0043a318343a0346435a903433abfc431ea8d42e73bc42e092242d689c42c920242944194248b32422d8da42081f342058d541a79334178a9d417704141620034103bad40f8bcd40e2b8a4024ad23ff418a3fc2b083fb99f9, 0x47b98d947913e5478b83c47880c8475ba07475b0b4475483a4749977474889e47411d9470e33f470a88646f0a1046c501046bb8f846a92e346a8ab34699a654694bf4462b42645e4b4745df84f45bb0ae458a97b45782a1453a98b4529a5144f086e44ea90b44d63ed44ce2ed44b51f2, 0x4ac68e14ab39404aacaf54a990ac4a660b64a423db4a3e2b64a281aa4a2384649e819549e127249b4a78498128f496a42e49579584942929492ab2f4921aef48d222348c9c2f48bd34948b622148703a8483cb594834acf4831871482b9b248128d247c631e47c3a7947c0a7147ba104, 0x4e749804e400d44e2d4224df78884dce2fc4dcb3274db71314da31374d7cb514d753d04d4b9134d21c0d4c8e0c24c840e24c71b914c622f44c5a8804c252a54c218f14c172934c14aa94c09b524be5a0c4bcc3e74bcb0f04b9c1bc4b4c1f54b1ab244b0dbb44b043304af9b394ad1064, 0x52df09152a8b1352a040852900e9525512d523f262520b81e51e986951e63c251c9a5351b63bb519a09951818dd517bbff51728185151371511c09a50eb234507b98e50328a150153f04fe401d4fd02984fc5bf84fc32804fa33384f89bbd4f3d1b54ec41144e8e3764e8b9ba4e890ce, 0x57e63f357bdacb57bab4c578739f573f9a356fa8f956f516156a994b56861e656751e255ff81155f38e655cd21c55af4065592a8b552b8fc54e49b854e197c548a081547182b5438b7754343a5542733554060ff540595353f918c53e3ba153a4af753981325374900532e004531d3fa, 0x5ba12425b6b80f5b604105b242775b1b3425b082575b051fa5aff1525ab983e5ab699c5ab69715aa48825a9f2615a4ca4d5a3780759f903d59f392e59b43de59af81459810585973a69596026c595cae9594795758e943258d03d858c91d658c4b7858a1bb858829695881a9057e82af, 0x5fbe2c55f4b23f5f03c2b5ec2a7b5ea7ae85e9bb045e5eafe5e544295e393c35e33a375e168c95e0f9ca5debbd35de48c65de41975dcaab25db41435dac1dd5da89f65d5c8bc5d512825d500475d3baa85cbe4015c95bac5c7c08c5c7b2cc5c671285c2f2d85bec2085be50245bb0870, 0x631d43063120ee630f9a962db25262c40756288160626f2f0625e86f622b0a262099ec61d02f861809ad6170910615c0e06153368614707a611f23a611a16860e527460d8c2160a9bdc60a7b62608d31f6087020607025c606d00260592bc601d10d600f2c65feb8ba5fdabdd5fd606a, 0x66a126b668335c66471a466333296618c07660894c660385a65fe2b165a91d4657aa1d657a36e6571248654a28965432fb6542a04653b37965192c864df30664dca2b64c99f86494906648311c64351516413a2763ebb3463e534463d785b638a1d363509ff632c322632ba00631fa68, 0x6a3c0266a3997669ef3e069a2a9569a1839697ebf2696b2ba695f3aa6959c15691e9736911109690811968f435b68968216876219686e883682b9216815126681427d67dfa4c67b78b0676f2df676a1dc674f29167312e4672d90167112f96710165670bb9066ec80d66a88e566a133b, 0x6dffa946dedb536de19a86ddd0c06dd41e46d90bf66d8a9d56d770fa6d3f3e86d3842c6d2f9996cf20156cdb0796c96a326c819856c758ad6c7138e6c6d8496c0703b6bf31116bed0a66beabc96bd005c6bc82266b729f76b058bb6aec0366ae93bf6ad93d26a7607f6a71be46a5424b, 0x71cca9a71c391a71a736b718a979714e8df711c8f3710f97570f634a70ca3d470c229e70b31c3709318f7080029704419b70411f17027b7b7009ae76fce2636fbe9fc6f8ba5f6f5911b6f3cc1f6f39ad56f0f9026f0e94d6ee1a446ec58dc6ea4a4a6e91b116e6cb7d6e1dad06e0db8c, 0x75a1835757888a755b9a1752d022750905d74fbb0a74f842474c099174a9206749e02f749c20b747829c746ab077431ac97431a4574170057407aad740294173c8bb7738b2e2730d9da7309a8872fe0ed72d5c2372a522a728498d726b0af724a11f724738972320a4720caeb72038c1, 0x79dd99879dc9de79761ee796a384795eb457956a1e791c038791011e78e0bcb7879ace786f0747861b95784d80078453ea78373d77829013780a87377fcc1c77b31b6778dadd775d0d1774282a772986077122c276f90e776ddab976929bb7651817763c3d975d51fb75c810775c5135, 0x7dc4a7c7d891c47d7eb937d439507d3e2ab7d392f67d1d0487d0a30f7d023927cf229f7ced0987c480777c424117c218de7c20aee7bd2b9c7bb81967bac80b7b769cc7b6fa2e7b6b3c07b5f82d7b520277b3984c7b11b3d7ad6ad37aafb567a9b8c37a8290c7a6e2fd7a0043379ea267, 0x7ff428e7fd01497fcf3127fb94127f8bb217f8abe97f708b87f642db7f58bb97f45bdf7f2693d7f261c77f1490e7f102927f0fb7e7efa92c7ef33da7ec425b7e858a37e7e2e67e399e17dfe9d77dcb8377dcaa73]⟩

private def repPencil19 : Pencil_B1 := ⟨0x2762278e5b7b6cf9234cb9f87c365e7c26, 0x5772a87b0f25c4b753f1a05714adaa3436, [(3593, 0x600000000), (29188, 0x80005fc050000), (52637, 0x5fe02ff01)], #[0x3a0b6b038f121033709502fe18402d93f402c584902a0b35027ebd20275033024811f0245246024242102372900226288020801e0204c1901fbb4d01e582801e52c7019b258014a284011c87c00f204d00e31db00ca8f000a1b750099b1a0081a80003f2ab003ca9b00269ec0018336, 0x6799a3067496106688fa065c8050642a050633880062e99605ffa0805f00c605df00805c7a2305bf9ae0592926057d3ff05778cb0575be3054534f0507a3a04cfb8104c141704a438f047eaef04502da042c9810425090042123f041fbc903fb91503f78d403de3c003cf97603a9420, 0x95f3550954b8b0948be509412b20937c2e093739b08e104e08de95b08b407e08b391208963990891401087e997087da71085b97707d335907b904107b182d07aabde07a0b1007508e3073a82e07048be070485f070480706f92ae06d7b2f06a2a4206a11fa069d3a4069cb610684b3a, 0xe0a3200df9b570df01b20d642a80d23c320d1f1730cd59ce0c95b830c91a040c729e90c20b800c082470bf521f0bea8c10bcb1520bad2a30b85b2d0b593b80ad88d10ac33ed0a8c3fe0a6826b0a61b6f0a3119a0a25b3f0a248640a0485d09f599d09f51fc09e71d909b62f4098a22b, 0x113f2b9113d23c110ba2410f604c10841831038a7b101ca0b100ca101004b3c0fe28a00fdeb220fcc3d40fb4bba0fb41f30f8d31e0f86a3b0f743040f738b80f611170f362110f0b2860f0ab470eff3d70ee20890edb9580ec21430e9b9990e799b70e69a910e5d83c0e51c340e4ab07, 0x14028cf13fcb1f13fb00b13ddb2513c035113b825f138e0f7138ab671389198137c8291367837135f052135317513419ff1331131132da64132a970131ca18131702712fb30e12c51eb12c495e12bfa1212b5225126d91911f429511ef28d11d229d11ca29f11bfbe41178acc1143108, 0x17e397b17490691718830171381216f431216f3b7e16e111416c6944169092f168b3a1164fb8916489cc1645053163040c162991615f42b715ecbfd15af02a159797c155b0381544b7115443f615252551503b0014f192814b6bee14ac1f5149fc361499346147085a145638c142da7c, 0x1b0d1d21abb1b61aa607a1a984311a7cb931a7913c1a6f9381a6893e1a40a341a3e8db1a24b6e1a1a2171a042df19b2c2a19a9ad6191536818fe20718fb16318e698d18bb407187181c186a073185b8fe185aa021857818184ea9918451df1843bce1840bda182a061180d0a317fd3a6, 0x1f1727a1ef923e1edb2671ec49021e21abd1dec3c51dbd0fd1d99b181d618d51d5231d1d4d3f01d48b691d408871cbac121ca819f1ca5b341c960631c8c2b11c7b9691c5c3df1c5893b1c38afa1c3012a1c2dae71bbe94b1bb82a01b96a981b678ce1b589571b583261b399881b1e193, 0x23d9047238b8dc237d21b237bb7d236cb1923319fb22fa01b22e5b4822de3082294016228311e22808bc224b06221f41c021e122e21be11321ba90f21b333721a38ac2195a132158a7e20d996f20d715020c91d720bcc3720a79342083b822042b0f20030c81fca8eb1fc5acf1f60a6d, 0x294c3432936ab429263d529240b928c6084289abdd287641128292d7281bc2728171af28112d427a49ba276304a27034062702ae526ea2ac26b5baa268b275265fbdb25ef14d25ad8b62596ae0258a99b25493c12535be8250da6c25048ca24c214024279c124159a4240a16e23f1b16, 0x2d7e3772d642372d361322cf83b12ced2d82ccb9232cc2ad32cbf8812c84c0d2c769ed2c533582bf041a2bad01d2b7db5c2b53a302ae821e2ac93d82ab907d2aad21d2a7fadc2a682c32a5db902a511362a04c0f29f08b029e50f329e0bab29af19529ad395298303429829d429809de, 0x3096214309397e3091ac6305f2ed301907f300535e2ffc94c2ff8aad2fb19052fa30752f031ef2efd8f62ede2682ed50ae2eb23862e88bd32e83b622e678f52e63a522e59ab02e4f2fe2e11a092e04a922dddbfb2dd51372dcc9e32dc6abc2daa2212d9face2d920672d914052d84949, 0x34a6265348b3b53489339346fb70345d27334559d834233eb341542b34010a233dda5033c6a0633ad2f9339ca33338309c3382b5d337f001333499c331c1e232d93a232cd09f321b3d631c3a1931be30531b740331960bd319542831871ee318582f31793e6316f29c314b42530f21b8, 0x377834c3767a0c375f0d937573523749af6370426336fe40b36f79b336f703636e8b2c36c00fb36be9a936ab1ad369c400368ebd136649bf3661002365e95f364b24e364126f361db06360eb9635d489a35c982c35a21ea35578df3533b333516c02350db3d350220134e71a134b73a0, 0x3a8c0863a819743a4a86a3a341e839fa23939d2c0e39ce07839bcb6539a3a9a396a2d039679c93955b603954b79394780d3940059391a3e0390c857390227639020c3390207038e724f38db41538bb8ed38b903138b0b493865845382d2cd380fadd3806aba37f21c7379bbc637919cd, 0x3e232433e17c243e1011d3de58983dd91073d9e06f3d541e53d4e8173d4aa453d4521a3d38b5a3d1cb873d1aaa23d0992c3d038d03d031863cf08c53cc637b3cbf94e3cb5ad23ca68443ca64083c0b8e73bf0ab83beb8403b98bad3b921d63b4c18e3b0abcd3ae2bb03aa28ff3a9830b, 0x4188a0e418494841808a7417b1b14168b4a4151a0a413739d4126be1410004340f38bf40a888a4085330407cb21407824a40759004060106404083d4023bbb3ff41f23ff093d3f0c3383f041c53f01c1b3efe0653eed9a53eeb1043edf4133ecd1c83ebc3843e729e03e5dbf73e5188c, 0x454fa20452cb92452a1294501bb744db2fb44b0253446724944003f343faa7743dca4443cd98243c00e543ad3414391c2c435085c432c885431786d43111f14304bef42eca0042d03a742ceb3242c925742c292542a8a32429889d428c9d142570214238142422923541c78bb41a5afd, 0x488a97d4886178486f90148638d7485f8f148482f5481e8ee480fa3d47f231c47d523847d310b47a69e647a18004773bac476e0a847318e246f40da46dda4d46d5bcf46be41d46b49854667848465db3b4653b1b46492de4646414461291845d73a945c392b45ad21c458bacb4583a22, 0x4c910884c908aa4c8303e4c7e1e44c4e8354c461354c3c2a74c1d0a14c18b6c4bf12a64bd206c4bad22a4ba72934b8c00c4b868e04b73af14b45bcb4b29aa94aedc184a79adb4a72ae34a67bf84a600044a434334a029ca49e229749d483249ba9aa49839f4490da31490095c48ce165, 0x504988d4feb8934fea16b4fcb80e4fb5ac44f35b974f200544ef2afc4eda41f4ec4b984ec43234ec30e64eb83b44ea7a164e6c3444e633914e5f8ec4e481594dfd0964ddb0ab4db51cb4da5be74d943c24d85bb94d720714d6438d4d450744d0ca5d4d078a54cef2e44ce13174cca979, 0x549cb885411bf953d315553b42be53ada705358c105347296530ea8152d3b4052af274529d38e528e826528a0d35277009527391a5261356524d9b451d215451c31c25185ac0513815a512397f511fa29511d815511d1fe50f704f50e703950d22d950bc90d509039c50890dd508806e, 0x589a014586213a585aba858328835807b5b57da93957d33f557d03cc57b38e9577942d571625a570626e56e6aea569691156931d0567c9bd566211b56121f855df18c55db81955b3b5355a9924559f20f559b9c35596966557aae8552808f55173c755172405513a8c54f010354bf324, 0x5c6180f5c3eb635c39bfa5c2e8c25c292d55bceb015bca10c5bbb0a95ba803f5b550685b261275b1a8f85b133295ae9b665acc10a5ac49915ab68135a7e0065a403ec5a2481a5a068b159d811059b58d659af22f598d162595e25e59543b2590f97258fd9a758ea86658e990e58ad32b, 0x60c9c0a608a39e6082092600509e5fe43645fd339f5fc8a5c5fbb8cc5f9d3115f51aff5f132c25f0c9f95ef63855ef19225ecc8465eb0a945e981bb5e948515e898105e3a36d5d8b0795d898d85d8042f5d6e9475d602035d32a605d0faca5cee3d05ce73545cb1aa55ca0af05c678ba, 0x64b985b648f9a06476a1564769a8645285563d4a8f63c286063a692e639e81163699b0632b3e9630f87662fd19e62f928262f524b62ee37f62d196762621cf62282c561f341661bc9a661a238a617985e6163a8561628c7614815d613a8de612c2bb6126b15611314f60e10f260d1850, 0x69cdab56963b7269380b2690810968f1bb668e622668830cd6877c23686584b682c82267e382367589f76733ae6672f9be66ceb6a66ceb2866cea8a66c6ba366bd153662920d65f123665c52a165b722865b314565962af659608b65453f165259e1651e9dd64fec0964dcb0d64bba6a, 0x6e1c1d56e09b2e6dea2566dae2f86da3a896da08b76d6e1716d509e76d120ea6d0a8c06d08b4e6c890206c65c226c653ca6c3c8b46c0b3506bd8ad16bc2a416ba13c46b862666b65a616b40b0c6b3e1c46b022eb6ae98826ad433e6abd3036a593f26a58b5f6a1b3bf6a0e2b669e21f0, 0x709f01f7095262707e96d707d960706f31370601fd705cc35705196c704903a703d3bd702cbc37005b317002c266ff98586ff83af6fab0036f882c16f8792d6f5a9926f329876f318e46f00af26ee397a6ec014a6eaf0ad6ea624c6e969c66e4c9206e490ef6e2991c6e26ae26e23ac9, 0x75b698f75a58e875a3a7f75621f675513a575280fc75252b3752130274eb02474e1c1e74c7b4574b813f749e13374681b973852e1737484273728d27355a4873398f47310bbe72dfa9e7294951728034b726fa6972328af72243d9720ea2d7207b7671f686b71c7430713d1ab70ec877, 0x78e198a78e096a78d8b7c78c4a2c78a725178832c87874a27786203b7851b9a78190a677fea5977da9dc77d18947765130776325b77592aa772007b771cbfc771a27276f428e76bcaf776bb18b76bb14676719417670968767030a7665287764d2a4762e1d375fca8375da85675d580a, 0x7d6f9567d6e3737d122e97cfdbe27cfd0257cd73b37cb83277cb6bc87c459647c3f37a7c050c47bdd3ea7bc99947b9e8c97b984297b7a2787b571bc7b4328b7b0f0997aea8727ae72bf7ae00a47ac93427a762ec7a334047a31c1c7a189897a1802b7a0db9479e9af379c19ac78f40e1, 0x7fd08b57f8c27d7f863747f363147f281da7f27bdc7f13a547eff8f97ed43787eb6bae7eb38977e7288e7e709a27e60a797e4632a7e310917e239807e0f3bc7df6aee7df609b7dd39907dcb0b37d8c3097d861b5]⟩

private def repPencil20 : Pencil_B1 := ⟨0x49b8aa65cd3badcdc57cc9156d1ed83c76, 0x79f1232b1cfb8f9bf18569a3e9b54296cb, [(21844, 0x20001), (24287, 0x8040002000100), (27167, 0x400000001), (54070, 0x20001), (54213, 0x8000002000000)], #[0x43003403f93b903da30403cf20903bc0e503958ae0377ae203543520318952031820702b2a900291b4c027d32f0247a560243a5e01f788201d22dd01c99e701a82b4014f1bc01469b6013f94a013b36000f71d500d73ce00b58a8008bbbf005784f00402810033b9c00180fb00012bb, 0x90e0a708e79a708d8b5008d421008ce37608baad308a9afb089a08c088ac1e08581560828b6608061a307f9bc507dcb8e07d8c0107b4264072e8db0710b3c070e8d706faa8e069b37d067e3fd0626ae5060e18f059cb2d0596242057f82c05712bd04e390104c9b67047b1680439881, 0xe2c9940da797d0d4787f0d23ba50c520c80c491c30c382c40c064210bfd0de0bda8ef0bd6b4d0bba2ca0ba72de0b5d8980b5820c0b442540b0921e0af2a880a8218a0a6306c0a60b3f0a4ec130a422a40a3d2510a2fb1f09f384809d1a5b09c588409b624c09678f80960bd60952267, 0x11d499611d19fd1148b97110c2c211000c410f13d110dcb0b10b43ad1071071106b812105229b104c9a01048b0c1025284102407e0ff711f0fe7a280fceb250fbc2a90f8bb360f19a4a0f13b4a0f082150ef9ace0ec398e0ea71530e99a020e8da0a0e8b9b30e7025f0e691420e5a946, 0x14a53f4147b17614680ce14399b11413248140e1a6140ab4f140593013e594513cd10913c190c13b928d13b89ae13a4033139caea13992d0139127313908ec137a96313733d4134a31512f7a2e12ed29112ec07912d8ac912ae15b12a6b21128c9b7127f8b912411bf123194d12081d7, 0x17f136917e13e317cd80817bb35817a88c0177cc241743bc2172604a16fe19d16ceb2916ca2ae16b4be116b48f316b1bae169436d167835d166d3c416692d516669cf164a2e9163bc18163a03e160bb0d15eb92915e726a15be8af15a6346158605a155389a14f508f14ccb4514bc876, 0x1b482631af51201ae12391addb511aa88e41a9ab681a86c341a689281a528231a40bac1a34c281a06b7919f494819ec27419ea17119c686d19c5b0119c58b719b633219901a81945bea190591b18dead818dcb2618db8dd18d1ac5188a0bd1864051183a23a182ebfb18222ac1815aba, 0x1f61bc81f35a381f18b0f1f130491eba8261ea81dd1e662db1e5d1c51e5a2b51df61311dd89661dc33121d3c2c01d35a801d2b0e01d202f71d022111d003491cf00661c8d1f51c773231c070671be74321bd9ad11bd91221bd4ba11bd41d01bd290f1baf4081b7f2771b733801b67878, 0x22900a122850162279af3226d38522639fc22302f92204ae721ed9ce2120bd0210780520f73d520ea37420e92fc20e021620db3eb20ce0dc20b612c2093125208b07c208081020713f1206d82d206524b2040872202b07a2028b531ff38411fd48e71fc88941fab9331f929d21f8abdb, 0x26538d62636acb262680925ef31c25ba9ff25adbcf25308592527307252384625108e124b8a372490c0f248a2b224861d824719b224562e123f802e23e195c23d6a3c23bf1ef23ae0b323853c3237dab123758c5236c0a42356227235604d235083723478002320ad922ba2402293342, 0x297a88329530be294ebe9291317428dcb3d28d7b8328d084328c822328bd9d428bb29228b11132893c252883a182820183280b2d2280aa2527e136327dd3f327c6ba727be90d27b2bd72776b5f275ea57275e23127480f52727b3927261c927218b826ef3a326df9322697acf2674436, 0x2daa9472d69aa62d569082d37b2a2cf826b2cd18062cb996a2cb240a2c8e3482c642c72c4405d2bfea3b2bf2bcb2be9b622bc1a472b739a42b71aee2b46b172b411192b369af2aba0632aaa4192aaa4072aaa4022a5f1582a3f0bc2a090ea29f39d129e1a2f29cd92e29ac2c629a188d, 0x308ab773085b84305a0d0304f3703038a04302884430242872fd581e2fb3a2b2fb338c2fa30a02f8cadf2f6fc2f2f6fc272f6faf22f4c27f2f3a0e92f2f1ad2f2b28a2f272ff2f2288e2ec823e2eb33992e99bda2e830b12e772b62e5400c2e32a8f2e2e9402e2389b2e1f84b2db13c1, 0x346bb933463997341c1803409ba0340287b337a93a3372b35336f10733640683358949335583b334e1e9332c02b3326be732e022232cca5932c521b32b181c32a311a327cb08323916f320cbaf31f70d231c221d31bb1d331a1b1631472e83126afd3123b5b31201f9310538b30b2a75, 0x3710814370bac136c814c36c71cb36c2bc636bc0bb36ac03c36a9903369c0c3368fb82367d065365406936150fc36098ee35fa05435f8c2d35f59c835d51e235ceb9835bbb4035b206a3592a8b35671ed355184e3549a0e3526ab335129b5350fc33350fc0e350fc0d34f81ca349238d, 0x3bbf0193b6516b3b5e2e03b54b863b4a2833b339673b2db883af5ba23ae52ec3ab298b3ab0afa3a8c3be3a4108a3a133cc3a1028939e724139dabec39c900739a9270399d0d3398730a397413c392231e3898243386b39b3857213385012437ea855378a104377823337463713718b02, 0x3f1faab3f0196c3ef24293ef24123ebeb053e898923e833093e7d13e3e77b553e5916d3e0ea653ddd4153daca7e3da73643d9a94e3d7a2953d388c23d28bee3d269d93d2401b3d162693d03be23cf813d3cc5b8f3ca042a3c9a2983c5028c3c4d1613c2e9653beb8643bd4a7d3bce058, 0x42a643542a642042a08da428c97c4286b92425db4b42520ab42422aa42338574225c1741f92e441ef14f41c8be5415f8a94156bb1414d24f4131a194109bfe41051e540f1c1640cabe040c0bbd408927a4069286406521a40301213fdd9273fd985e3f9b2613f6b0c93f562363f2c09f, 0x468b89946711a2463e8f046342a84625159461d35745e632e45c0106457b2f445671bd4526b5445228ff44e1b7c44ce81344a9bb64491a7844910274464414443a82943f59f843ccaa1437a9ac4373a0643590f2434741c43461f443268c742dc9b942da41142d42be42bd9f342b4061, 0x4a4e1df4a472e64a44c2249e73fc49e51fb49c729c49b6a9449b491e4987890494e10b494ab6e4937a96491394448b7179489d22a486e040486c91548602d74840282482c39147f2af547de2b847d3b0347ad8d8475c9514740b6a470eb9646df83846d400a46cb32746c295a46af2f1, 0x4e8b8564e6abd84e6385c4e32aa54e1c26e4dfb9f14dd0c044dc02494d839874d3bbab4d269dc4d102054cc024e4cadb344ca30c64c3f0424c3795f4c1d1394c1c8324c0b1ee4c072084bdd8864bd83f64bd61864bcdb8a4bc11374baa1934b711eb4b5125a4add1184ac03104a67378, 0x5375aa253533305351b005336b595335875532e1e352f382252f0a4d52b322452a881d52538cd52471e052059b851db9165193320510499550f91e450f212a50e980450ce0cb50a231a5077a525058245505620050129da4fe23c94fce1234f7a3754f0dabf4eb39704eaa9894e930d5, 0x56738455670134565986256492f856400b056183d95613a7c55e7b8955c3c3055aebf8559c0d15569973556900b552340b551ab18551502f54e880f54df9cd54dda9f54c298854bdb1b54bba2154a598154823b3546f3a654670e2542b2cd540703553cf29753c18f753b70fe53862f6, 0x5a540245a2b1aa5a101a95a0893859f49bb59e110059c7817599d172597aa0d595e372593233b58f9b1358c737f58b91a15880ae357e319257c985357672eb57628e3573fc1d573e8f4572717b56debca56c209156bb19156b296256a4aed569d93f569d262569d0a356999de569018c, 0x5e1f99b5da98935da79995d99b6c5d938eb5d8f3735d721825d382355d1732c5d050d45cf9bd35cebb7e5c7c9905c6cb375c339ba5c0f3115bf339f5bdebb75b930365b5c87d5b19bf25b160775b068305adf1855ad029e5acd89e5ab8c235ab118d5a8f9105a898975a6e8ca5a621f6, 0x628ab7b6254acc622c85b62061f061cc3fa61c286f61bc860616b02161609c76145a7b60f41c160e103a608e9e8608d90560503e45f96b615f7b3385f798015f4023f5f3f3565f2eada5f261fa5f169415f0c3a45ee60b25ed1b905eb9a0f5e7c8e65e692c35e57bdf5e2cb435e26818, 0x668a2b9664ca76663c15e662d26865f60f965d6b2865af10265aea3d659a1b46599080656321f65503b565390c1652895d650f272650c8f164e6b9a64e28ed64d407064ac8526481a996403a5063d39fe63d31b063bf42e639ca2963658b562fc2c862edb1462e4a0362cd14362c1889, 0x69e2c1b69e2bff69ceb8169a825369a481569a21e1699b42b699b410699b40c69248a6690687368d7b2268d33ed68c102a68a1a6d68a1178689f0a26898bb2684f1c26847afe683abc7682f169680db4e67e280d678f0036773028671f03d67030e866f52bc66eb3de66e9255668ec1f, 0x6dd20b66db937a6db53b86daa3e86daa2586d8e9846d86a6c6d45b3e6d2c20b6ccfa346caf8ad6c974006c723f76c402796c389776c104056bdab2b6bda96e6bcba936b8d17f6b7a3f06b758aa6b532126b268116af02a06ab30396a99b1d6a399366a252dc6a1a84769e99f269e2c37, 0x71ab01a71a630e71823bc71673bb7165a5d7157aaf714d319713036b710909c70e1c2c709f92d7094a14704b92b6ff90a56fed0506fdeb3a6f5d2466f3a39d6f2c2d46f0f1266ea30ac6e91bf56e7601f6e600ba6e3e0cc6e3c1356e349e66e2b06e6e11b656e0c8f66df79db6def1d6, 0x7511c0975111a574f6a1c74e99ab74e82ef74beaad74b103f747617a746129a74563a9744e111742ebba7400a7173caa2d73ba05f73ae89573558887342b6f734133172fc9f772e2ba872a44037293b06727c9c67270b5c724c8fa7215887721092f720b97571d69c071cc00271c3ab0, 0x78ec9ea78c791d78baa5c787810e786935e785410a783f89d78173dc77fdaf077d426077bcbaa77b7a6f7775c06774c04c7740912772f19a768a0cf767008576653dd765f2d6760a86b760211775f48fd75c211475bb1c475adb337573074756eb877561aa375591647556b957534a30, 0x7d80b447d72b247d690b47d4f80e7d471cc7d30a327d288207d220bf7cd59be7cb32017c89c1a7c7fa207bfc0257be19507bb135a7b85a177b734317b52b417b4008b7b3713b7b2c9557b1391c7af329d7a662857a5d0d97a462b77a031ec79d314b799197e795739e79280317916bef, 0x7fdf3c07fda2267fb93f97fa7bcd7f9ba667f5d9577f598967f573477f2e1547f2099f7f1b3b47ed499c7ec9c267e8f2447e86a2c7e78aa77e67be67e653b07e558df7e549987e53bd27e3c99e7df61607dad394]⟩

private def repPencil21 : Pencil_B1 := ⟨0x2216353ed55b86fa537f91e59da0584110, 0x37afbd42919ee63bf2b9697ce91472916f, [], #[0x4caac604c031d0468855044101203eb97e03c63d803a21580393ac103829470374c11036c171035e2910345808032d2d5030021c02ed98202e415002ae1670285a03028305301f1a32018c04d017c9d1013f0c0010817500ed15400e6b41009eb2100619fc005f1f700221d900041d7, 0x80f35507e185c07d532907b59b7078c1090781aa1077eaf00766a72071f32706fba0906df9a506d924406d0ad706bd31e06bc23b068f9c5063e0c406280700611bd7060608305e90a605d207205ccae205bda8905b11f505690710563945055d2c30556a6d053331b04dfa7f04d42ac, 0xb0f4100b0da150b018ab0afe8e70ad10460ac7b890ab890d0aa1afb0a873ba0a7e2200a761a40a531180a062ae09faa9509ef82009e7a6a09d617609d13c409a4c170971a1a096996f09338b40918019090406008f634508c889a08b802308b49c6089b807085a0a30822a50081eab1, 0xe610ac0e5fbe40e10a4b0dfa24d0dba9e50db895a0da32bc0d8cadd0d8b2280d63a990d5dc040d559530d4a8240d300010d2ca4e0d0c1350d03a490ce11370cdc8220cd8bab0cc318a0cbac120c9c05d0c59b0f0c39b670c0f27d0be09ab0bd00e80bca3b30ba5b7d0b8926f0b3e274, 0x11cf38211af3cc118a28b1182abf116d1b41158a3d112d87e111423410f43ef10f426010c415c10a72a710721121062a31102f01e1015a47101094c1001a0b0fbdb930f972a80f68ba70f629400f581510f4a83a0f322780f148390f091380ef64020ec6b5e0eb99de0ea2bf90e66437, 0x168c08616272fa15de25b15af83615718fe15590bc154a1871529a3814fd9db14f210b14d1b8f14caaf514c20e11473a571454bc21409b3713f19e313e33cf13c29e2136f01d136e1d2134c20f134931f134884f132499812e3aeb12d5b2012cdb5412a692d128dbc5124f387120f845, 0x1b2db111b1ea211afd3581a9c1921a602b51a1427b19fe96e19eaaa019c899c19c818d195dc30195141d194c363192314418fb94d18ddb24188f8961877c1a184f122182f91317da8f917da32a17aac1417a837717a6baa179e852175b8aa1718c181710b9e16db36516c78f6169900f, 0x1f190741eef8a81ed808d1ec2b181ebf9281e558b01e3fb351e203061e14a4c1dfec161dd2a2b1dcab721dc4acb1dbb0ba1da28471d979001d969b31d7e01a1d4b9c81d3387c1d2a8331d06a7c1cc32301c970de1c803471c573461c15ba91c07bd11bef8cc1be93d91bc895f1b5312e, 0x22ce3602278279226a8572266885225b803224d1172230b5c22109f621cc13c2180c13215801521549662123261211d31320f891420b2a6920ad9bb2096a80206d149203d8172033bdc200c9ac1ffa0101ff09241fec35f1fe98b11fcf1861fce8c21fb418f1f9097c1f5a1841f31395, 0x25a728725a50142574b6f254d9fb254a8db252720425090bf24f1a1f24db0ea24ceb1224c020824bfacf24bd33024b69d424b40cd24ae4262489403246caec24699dc244f91d24490ec242404b23e4bc923c7bd423bc904238fbe7237a20e23743b723738f523322d3232606b231d3c8, 0x28e62e028a50fb285a1852854b6a2852315282faea282d80e27ec05827d5a7727c237127bb9cf279a35d27819af2726bb1272299d26e318126afa2226a49df265baa6265ab222648a762639a6c262119b2618197261520c261334e260b3a625f521d25f2b3a25d4c0925d125625b9131, 0x2cd99f12cd78dd2cd48412cc21772c9a0312c732a52c679062c628782c5fb3d2c15a6b2becb6e2ba88bd2b95c342b800592b7f17b2b6f9702b66a002b5428a2b42aa92b250512ab83142a9c9e12a983e82a648022a4305b2a050f429fd21629c1bd3297d05629133c029109f029053b6, 0x30ec02b30d0b0330c116130a089c3085a0630608bb305e009304432330280cf2fd7b8d2fb72c22fa71942f921cd2f8fb442f7c0272f451b22f341632ec111f2ebda3e2eb44012ea12ff2e4a0692e260fd2e022d42dfa1cc2df83512df31a22def1952d8214f2d7937a2d61bbc2d30c07, 0x339d2df3395b5033871a333503b033349803321b97331db43331395d32fca2d32f939832f2b2e32d411032af3bb32aaac832a71ff328d13a3287bb2326591b3260be6325e816323bad13224adc31ff93431f388e31c596831bd22331a838631a7ad031a2087316012a3148bb430f029e, 0x3970bec3946082391099938b0bb53894b3b37f512f37d619f37a8aa437a49b937938d2375108037458643717a1336ee2e336dd978368c39a36462f935f787f35cf8ee35cf10f359c36b35990c535891bc34ef11a34d241534ac06834a99ed3497095343eb16341b9fd33ed84e33a02c0, 0x3cc14273ca20d83c9d0f83c95abe3c8b9593c882bd3bc624f3b6d8813b2fa273aeebc13ae180d3ac8b363aa38f73a9c2983a92c2f3a928fa3a871733a72b943a570663a508d53a1d0a53a0eb9f3a091233a0902d39f4b4a39f4ade39dd03039d909939cb293399a3ac3985af1398288c, 0x40a5317405b390402b36d40049033fbb3df3faf1013f870e63f6a3f73f680a03f601e83f3d1bf3f35acd3f2798e3f203fb3ee70b23edcb753ec63fc3e910ef3e8eb663e751d63e2485a3de68483de010e3dd6a9a3dcf29d3d4f9a93d4a14b3d04ada3cfe0b33ce8b853ce60fc3ce21ec, 0x4453172441493343f1b8343b89a643979d8438e253438202e435603c43398d442bb9c942b041e42a1ba0427332d4255c064255b34424c3ff423cb01420d1e641eb42e41cea2f41b6bfa41aebca41ac25d41ac0f041992ef415e22a414d01b41341fe4130993411aa3f40c907a40c3285, 0x4814bda47d4aad47ca21447bb1fa47ab90747a406a47972cc4790ba4478634047511ad473f9cb46e8aa2467797446322ed462310845e100645da0d745cf16c45ad381458097945412554534a81451fa5f450d8a744eaa9744c006d44a9c2d44a985044a916b4480ba544750c8445b9dd, 0x4bb61a04ba892b4b549da4b3cc284af3ba34ae820d4aca84a4a912b34a8486e4a40bcb4a31b9c4a319ef4a2e9964a27baf4a22a664a148624a12aaa49c590a49c31f849a1a0549768e3494121e493907d49329ae492b3eb48f83ad48ef0ca48d32e148c0aba4870c0e485d1b648420ce, 0x4fb88054f70bfd4f3c33f4f31ac44f10b994f0016d4eeab644ed60294eb3aee4e7631a4e67b0a4e5c8e54e5140d4e4e2734e2e8a94e0513b4dda23c4dd396a4dc72354d6a3db4d692624d2e3484ce190c4cc50e04cbe1204c1b3624c192104bf289d4be0a904bd21624bce9294bbc3d0, 0x52f2c05529c0e452980ad5290332526da7e525dc1b525d2365235077521d1ee520fb0252018c751f5a5851f11e951da25951bb21851b6c0a519f91c5199a5a5179a485157243513886f512817d511b0af50d40cb50b993f50b9286507da6e506c141504434c50303ee4ff7ac94fe3061, 0x55d39eb55c40c355bb0b7559c3a85587bea55561c25548b8a553f0ae55223f3551b964551419154d82d254d48eb5498a8c548dbae547d3a15473431543d1e054371a8541b1115415b78541218953f19b053c512553c4c2a5392bbf538ab055389849536cb5a532c33153042715300be1, 0x58d938b58d238058c603858b702858999c4588a3795871aca5859c2b584b408580f85e580532f57e8a5e57e215b57df29b57c78b95793b26578522c574b127572f15e572402a56eca6456e609e56e2c0c56da94256d4b7c56cb38456b3b04568a29c5680a655674156565a81f5640865, 0x5cf20f15cb74295c5f32b5c220df5c042395be69365bc130b5b8891e5b7804c5b670c95b3f1ea5b1b2e75ae34335ac91ba5ab8af25a1a37f5a013bd59f342159eeb08599aaaf5992c1c598fbf859878a4597a93959489b1593d8935934b7359233525913b0d590708b58fd9d058e7818, 0x611a2406119157610986c60c191560b5b91609802c6095423608413e60708546024b565fed0675fe22075fa92515f8909f5f252965f204225f16ae95f0c0d15ef41a75e8c2f65e8ab9b5e192125dc921b5dad28d5d9619e5d829055d7ab765d402ab5d3c8325d1b88f5d1a3595d1480a, 0x654a8ff65248d064ed1e764d2a6364b634264b322e648c1c0646b88a6468c32644b03f6420a75641587563fa0b663f53be63ec08963b728363a93f4639bc1963521bd631a9f962e984262d314362a4ab8629b3d562653396237165623624a62269a161eeb7061df025616e894613d81c, 0x687bbfe6879282686f3e268678736862040685e0926847349683db0c683002f68290be68252256812233680a14e68008ed67de3b967b143567ae96967568a26719a8e670a91666f708466acbf166a3be36657890662f2c76613088660a97f6606aa365b236165aa8c1658000c6563294, 0x6cb99326c9141f6c8dbf26c882e46c56b196c400796c199e46bea1526b981b86b65a846b499f26b1c9ce6aeb2416ad08346ab88766ab334d6a958d96a8cb1c6a8b0c66a69a3a6a611026a412f86a2722669df3cd69a234b698cbf0698094869609306925420691c29f68ddabb68ac396, 0x70d739d70c289770c18dc70a4a547051bde7005ab26ff4ab76fc98b56fa23746f813d66f513256f44afd6f2ea116ede1266ed8a016e870e26e688d66e64af46e3317a6e0cafc6dfe8f26de88216dbfa296dba2706da78986d5b8e96d55a5c6d4a8916d1e2d66ce13696cd34006cc693d, 0x74c5a2474ab30e74751f374712d97420b3874042f773f89aa73692b0735632873512427337063730d11972b60b872a5043726e3337262a527262188726020a724c8447249a377236c0b72040a171f1b7b71c1300719c219718187b717f83d716d1d3715fb7e7159ac5713e19a712a89b, 0x78e3be578c9c2478b3245787a40f7850bd2784833c7817b6c77f812177be1be77a3bdd7763b3e77612e8775f01377572027728ab6771583e770b1ca77021c176fa98376f938876ab85f769cace76919c3764d9d5762500b761ca6775fb24675f6011756f0f37532b687512b0974ea3ed, 0x7d3ec367d2292c7cd383b7cba0377ca72887c711b57c582927c4ab577bd69607bc41c77b8f8da7b8698c7b47ae57b3b2d87b33afe7b2b2e67b0ab5b7b063927aadbf67aa99467a94b077a773c77a5a8357a578047a403e079f9be979ed02679b28d379a832c796db8e792aa68790eadb, 0x7ffc1907fd8b107fa00007f98a177f4d38c7f3bbf57ec13ce7eb0bc67eaf1557ea84257e9d34f7e8d9f47e782b47e6918b7e4927a7e383b87e332f37e2428f7e223c37deeb537da6c2c7d9114a7d85ba27d542b9]⟩

private def repPencil22 : Pencil_B1 := ⟨0x50a4adcada68a82917310a8d89dd48051f, 0x3a010fdd591aa27ee00bc1d0b15792e807, [(300, 0x600000000)], #[0x3778c903760840360918033f08003291b20301174027713402348d00223b3701c888701bf18901bbbe201b12080174b7c015923a01341290116a2a011540700f2afd00eeaab00e2bd800d31ff00c905e00b8057009c9b90096242009623700960f7007f0ef00739dc00478c3000a26b, 0x7f9841078d026074120607384290726293072534b0717ae606cb09006a39780685c19065ba7106558ed0610a8f05fb8fe05ea98c05e587d05d726c059912a05963e805933ae05759d905682ad051baa304cc01204a03dd0493977047134c04543af041520f0409bf903fa8d403ea891, 0xc7388e0c023860bc88980b791210b640080abd3010aa82040aa419a0a8b1560a7d2d80a4d96a0a23afa0a028a909fd9ea09e718409e086b099b322098f8b00982188091f18a08e8b1a08d73cb08d603208b686308a11d7089e230087f93e084f28a082ca74082c26308178a2081186d, 0x10e190f10d1a3510ca3ee108e3b8107a1fb106e9b3106d0f2105d11410231ac0fcaaa80fc62640fc132c0f7f8510f4180f0f180f40ea68d20e7192b0e70bea0e26b570dedb240deabd90db8a3e0da03620d973d00d962b40d4c31b0d1e40b0d1399b0cb20e90ca90420c988020c84b7e, 0x1478bd514654011461987145f0e113f4ab013ee3f01371850136501f136039a1322a24130a27312f1bf612d932a12d91431280bad126b302126802a124fa0312422cf12271a7121d2c6120e268120530811dc11d11c5ae711b391b11aa2dd112d211112197b110e9a110e78c710e5ae2, 0x19581be19381a218ff3c818edba718e735818a7b7918770aa182201b18199e817b83a0177e2e9177725c175f416174bae3173d06e17242f6171008916e905c16851631683354165399d16209fa15eca7f15a241e15949981583259152b345150b86414f393514b286714a107a147f336, 0x1d1eb7f1d14a341d103881d060b61ccd8381cacb111c81a7a1c610241c58bfb1c4c0531c13a661be9adb1bc1a861b88be11b88b231b7d82e1b7bbdf1b6822b1b2eb141b23a8d1b182471aca0ea1ac6a851aa41b41a7225a1a49b211a390f11a1c3441a0710a19eebc619a99a81975077, 0x2148378213ea97212d2af21258b4210302820ad2eb20ac3032074b732060966201f147201aadf200f80c200683a1fe54351fa83491fa6c031f9a9d61f958611f80b071f7712e1f4a0ac1f36bba1f1694e1ef51fe1e9582f1e8293c1e4c94a1df82c01df19921dd72491dccaea1d4b09e, 0x2633ab6262d40e260583b25f7c1825abaa2255b4052544913253cb27253191624fcc3024fa15d24f48f324aac1524a12d7247e3a6245d0c62425a1023feb8c23fbb9023f00cf23c58e82382bc9236c19f235135e23360fd23090f522a89ae223c39921c93f721b5bcd21abaa6216da55, 0x292096928fdb1c28f510e28b9a0928aaad92888ad2287e0dc285aa38285583728500652824151281da7227f738b27f49a327eaa4827dea8827cebb1279784f2779c2c277193f2748bed272939f26d9b0a26ca1cb26c009f26bb0ee26aaa27269f0162677acd265f019264da69264b34d, 0x2cbe9422cb12cc2c8f8352c3dbe42c061822be322f2bd50792bd38992bcf9f52bcb1802bbc3502bab0f82b852e02b79c312b580c42b412bf2b1d94f2b002c22aca2312aa0b042a8a8202a7f12d2a622d32a5c27629e03c329d923f29cd21429b1b6d29878b92982b6329792a729359d1, 0x2fc3b342fa21dd2f40bc02f3abb32f369612f189ba2f049852f008692efdac82ef42122edc38d2ebca232eb9c122eada3d2e9db1e2e809f72e762ce2e12a4b2e0b4212df88542ded22c2debc022ddd3e72dcc9c52d9f8622d97abe2d7f0252d7328e2d681c02d419702cf827c2cdd183, 0x336cb673321bc233218b232f8bab32f5a5732db84032c68c2329f07c32798cd325d1b1322c939321785631f806a31f79a531df8ae31b4b32318729931799de316883c3142823311cb3d310aaf430dd99130cc12330cab0d30c740d30a236b307e2fc30700be3065af1304c8eb301211e, 0x37e21bc37a930c378ba25377a1973770b6f37612ba374986c36f39083678a94361b9eb35aab6935a135b35591d5352eba4350cbce34e240f34c7bff3499ac43483aae347fa45345a201342fb5a3425048342088334033e333eb8ff33e888833d516c33c63f233babcf33ba0a43371973, 0x3b6a0fb3b0e3983b0c1af3ae90343ae314b3aa98e73a982d63a841c83a6b8553a651db3a52bd639d115439ab09639a021f397e912396c4223962216394f08f39141bd390393038822ff387abb038779623871920386d9863869a82385c35f385c213385883f38389e73808a913807394, 0x3f32b473f0097c3ec78c13e9f2953e880b33e79b953e798da3e6d8c83e128953dd99993db53603d6916f3d478173cde34a3cdb1193cd79d83cd742d3cc8a3b3cc0b713cbd2c13c850bc3c4342a3c3038e3c1f0733bcc9a63bc80143ba73413b9fb913b9805a3b922a93b8308a3b76298, 0x4391138436b88c432495542fb30642d139e42cc42442c88ce42c5c0442c509742c333e42a0833428f32e425124f423d23341f7c1b41eebbd41cfbca41bba0b41a51ee4198a3c4146158412f11a411538440d0070405e072404c82d40432de403e1713fd80e23fc9ba23fafbe63f5c3eb, 0x470c28c46f040a46ccb9d46c232f46b2bbf46ae8c546993134615a7d46001ca45dd19545d51ab45b20a045a6a5145969c1455125d452aaf74520aa544df93644d80a144ca16444a5b804494852448db7444578af443b01044350fa44119fc440489243ebb7043c43c543c1b3843b992f, 0x499490b4981335497ebde495f97a49411cf48f88e348d90db489f29c4895387488f95c485087448429b64837af048358de482fa8b482e17f481fb83480c910480c43747f808247f0b3347c998d47c70d547943bb4763903475eafb47549794752397474a2894741bb947342aa473206f, 0x4d4a1964cd10014cc0a504cae2464c8e8ab4c89aac4c8807e4c3a1b74c24b7b4c079004bf130e4ba82054ba6c174b95bfe4b670ec4b5ebfc4b588214b3b2184b271944b1413d4afdb654ab3af54ab109a4a8dadc4a888444a832774a82bfa4a630494a5c8d34a3f0a84a3923949c41c4, 0x50b487550a4433509c9f4505215f5039b535033a524ffe3b54ffd4064fbb0b54fbab924f971334f5bbdb4f4d95a4f4d1374f45a224f1805f4f10b824f0634f4ef321d4eef2794edc9814eb93614e902cb4e872964e8334e4ddb1f84dc60114db5b0f4d7d01c4d7507f4d5b1aa4d4c2f9, 0x53fdbf853eaa8053d730553d62295395a4a538a2c9536fbf4536c3da536209b535d159532c9ce5328b395328a5e5314815530840052c52e452b9bd25256a7b523f87b521fb9b520bc1c51db87651d49a451d19d451d141d51b180551933e5518a16e5174b255141a5b511fc2550cda1e, 0x570217656f083156c421b56a417d569ab85569a92c566d8a35652866564d20055f897e55ec1e155df06855da15255c9a605579b81555f8005540228553d0d655112e5550925654e2b6e54d90d154d784c54ac8f654a922654a13ac549f29e548421554580e45450922542fb965417131, 0x5a39ac35a241725a0d40c59d694059ce03059b93aa59a0968598920c59819e359639ad59413e958e72fe58de8cb58d699c589aa62589032b587686058259e65818a2d58032b957da04357d243657b81c657b4c1057ae28157a3a5f57a2b265783317578195057581cd57331a9571021a, 0x5d709025d470945d4235d5d290045d033ec5cfc88b5ce70df5cc62f35cb03515c81a545c799bf5c708785c381465c2da415c1d0935c1b20d5c151575c10bd15bfd1fd5bef8a65beb93a5ba9b725ba78b15b988585b68a4c5b0eb465b0c13b5ae04265ad526f5a9f1065a9aabb5a5c9da, 0x61fba2161dabf16135a6760e410960e235260da81360921df6090b8f60742ef6066b5c605ebb6605336a60413c4602d8dd6026c11601b3285fd6b185fc201e5fba9495f9b9605f7700a5f39a075f258e55f229c75f022ca5ef184a5ec09f05eba89c5eaaa0e5e6b98e5dfb9f25da48f9, 0x65c29ec65b5b556599a7865653a86546b7665132436507081650602b64d78b7644393264373fd6432ada640f04d63f942e63c8b1d63c203e63af00b63a42b7639e408639a0d9638bab5637ebf3635c329632e1bb62f7c2b62d5af262d3bbc62b69d26293904628bad4623334261ffc23, 0x69adae1697280d69473e0691014168f1ab268a8315689d270688fb7d6885a53687612668751b0687324d68674286823219680bb3b67e60ca67c23ef67c226167b58b8677494467221d3671329b6709a0266e71b566b139366a40fc66722d0666b1536641a0a661d2a465e6a9f65de039, 0x6d682176d65b596d343206cfd9676ceaa6d6cc03c16cbf1ef6cb7b1f6c8c3d76c7d3a36c6b03d6c5e0e66c5036c6c2cab36c08af86b658c06b630bd6b459246b392a16b329f66ad03f56ab33126ab30456a9ca406a84b756a394096a2fb2d6a1aa7e69ee80e69debb469d3bdc69c2803, 0x715fab1715a9f17152b00712310570f309d70e437770b308d70afb3a706921c70599e27057ae87053bd47050aec6ffd15e6fe89d06fb984b6f979076f8fb166f8ca366f830276f0981d6eea14d6ebe9286e9ba9a6e643566e4941a6e218186e191156e140476dd52c76dd282c6d95a75, 0x74f42d574e9a4474d8b6874d3abd74c53a574b0aed74ac39c74a79b874642a07462232744f84e744ac13742019373ee43273ea12573e6290739e427737da4e734926a73149c272d6b1072d62d172c43d3727f8d871f5b3c71f0c3471e5b4371df9cc71b1036719919e719516571881c3, 0x78dc80978c70bb78b192778671ed780fa65780b82277dd9e077b21f9779385b777e0717777bbe7754bb2774f8bf773e91c773914c77372ee772f29276edb7a76c710d76b28cc76703c7766ea8776563a9764a8ba764805d763eb897613b0b760c36475ff14875c29e575728f0751f846, 0x7c279017c268a57be0ba17bd3b197b9ba837b7d16b7b5e2c57b323097b2ba9d7b0b1117b088297acc8ad7a960077a812207a6d15b7a2b1f37a1c9907a0998b79e228479b833079b190c79a53487990b317990abc796701a7952917793a366790cb3f78fa11f78e288678e0bb778df8d7, 0x7ff196d7fe0b8a7f7e0597e6e8e07e4d42f7e184207df59a07df0a6e7deb22e7d8ebcc7d868a77d723407d6b18f7d6041f7d502b87d4b2587d3a4147d329757d221e47ca40067c8a9457c6e1e97c608857c419c9]⟩

private def repPencil23 : Pencil_B1 := ⟨0x712019b4000d43a8d665123f6453764ff8, 0x3c2797d90e878813a4c688911856b8215e, [(43422, 0x5fe020000)], #[0x3e210a03adc1e038917203641f20343423033a09f03139360310871030831b02f001402e597702e138002bc0e202bb334027bb8b027717b025eb7a02293bc01febaa01e100101b427f01a7b12019ebc3017381701578b600d027c00b2bd600aa364009f232007aa27005a98b000d87b, 0x7858e107842bf0776326074a07507019d806f6c0e06a4a3d06932c7065d92e06530c50604b0205fd3e605efbd305cd34a05b9a7d05a42f105989da058e2f805410dd053802d05268ab04f48f904a5c18049f25b049b83b048c3d4045b8840449bf10411322040380b040024903e6a1f, 0xc05c220be52300baea710b3a0940ae50da0ab32200a940df0a7c4160a6fa120a6ba6c0a5b86e0a37a3709ffbf609b0913099030b097f9d3096d29e095096008e827a08c506c0889ab908683da085f150083f0fa0817a87080f0d2080005b07e1a3c07dda9107d4bdf079a80c0787348, 0xf22aca0f188cb0f0e33e0f0a3ab0edd8110eda9510ec82460eae8220eac1290e98aa40e783270e581ab0e489170e422420e299140df68040dcfa2d0d75a230d6db0a0d6a9440d191320d091a40d0734e0cf58080cc8ad10cb5b830c854020c7394c0c708b00c53b5e0c2d1f00c2babe, 0x12e9bd912d2bd112cd3ed12cba0012c223b12ad0d0128606a123890c1228b84121b33811e22d911a0409119ca9411772d41162be7110b98a10fc31910f29e710eb05a10e4a7810db04110c2b810ffa0780ff9ad20ff13a00fb842b0f799a30f788020f6fb2e0f5aad00f4f1780f47a2b, 0x16868c31677a221631215162f34c162b3ea15c11e6158511b15822f91576b731575095155fbfc14e512714e01b814ae9dc1498bb214880af147d0be146fb52146205f1445a7213fdb8213dca6013d01e213d00ba13b626d13a52c5138002c13643b6133f280131eb5b12ef1d112ee2ed, 0x19553331926bc7190293e18fc10118fa21418cb8ed18c443518af1de18960ae188891a18858d618678e718478d8180880e18001a217f399117eb25f17e134917cd16617bf0e317abc2a17ab0431781c2f177825217440f7174242e173aa02170ea1117062d816e2b24169f8cd169e0ee, 0x1dc392d1dc30f11d9a1151d53a9c1d512741d2b3851d23c311d180071d0e3c01cfa3161cdb33a1caa3061c7d1621c3cbdd1bcbbcc1bc18b11b9b1fe1b774341b5882b1b1c1851b0e00a1abc19b1a960b81a81b971a2fb611a242961a0c09319c014719b43f319a32c61994adb1984a5c, 0x20441c62020a1e1ff7a691fe0a581fd3aae1fb99bc1fb32f21fa8b131f948e01f679651f3f9cc1f26b041f1e3a61f0c9ea1eee37d1ee91b41ee7a5d1edb07e1ea913d1e960d11e930571e7727e1e49be51e4702a1e4319e1e323651e171211e0d2a91df62841def9c21dd63251dca372, 0x2446228241837b23e118923c8b7c23a79dd23778102376adc23733a3235c2dd234f181234684f2322283231aa86231788d22e339422dbb4b22b6b6922948182268432222d1be22079fc220196921bd8a421baa9521a395f217195421328f8212b429212123520ad1642071ae02062a33, 0x28353a227eb07d27c03d227c00e42768026275820d274698827312aa27302f727288852728025271f055271041b27038f527022bb26fa10d26823e025f534725cab3b25c21e425b592625850ec2553320253dbf4252d173251a97f25189ce24dd0bc24db8d3247f909246a0ce246035d, 0x2c1d3552c1323e2c1228a2bf612a2bd74132bc53682bb21422b992eb2b7f4332b52a662b4f8772b4eafd2b163102ad48db2ad01332ac495a2a753fb2a4e40c2a45b4629fdaad29dd95729c3371295cac0292b10429108a328bd2a028979c1288bbe328741b52871a7b28641982846000, 0x306303630481f5303f3de2fd020e2fcf08f2f802ec2f48b072f2f2e62efbb562edb9c42edab2b2ea3a032e61c062e3c03f2e343232dfb8fe2db7b392d9fa6e2d801992d5dc272d4d93f2d423312d2d2402d224192d0a1d92d0216f2cf108a2cda8582c53c362c4f0822c46b182c46aba, 0x33ed97133d306733d12c433c08893392b90338b91f33631b233443b1331f39532fe38832fd85932e226132d238732790863275aff326142032590a1322cb79321a3ec3212c2d31e405131c397531bd1ac31a3a0a314f8d4313f3a4313baf331240e9311db2d3107b5430e5a7930a9254, 0x378617c377e03a3763170374b14137468fb372c9df3709bdb36e8a6836b302736840aa367eb7e365b3173638aab3619861361718235c737f35b4b783594a3f358e98c3586919355813435429cd3532205350a3ac34ea40534c78c73467a2434560473435a93340a9d0340942434022e9, 0x3ba7bef3b8c0813b69a0b3b422fe3b30bf93b2d1b63b1caa73b180a53ade9a53ab7a533a9ebbf3a851933a720f63a6421d3a431c33a4098039f20eb39e4a21399d247396b088396a3e83945bc5391590238912a3388915c386fb62383505e382a39337db9ec37d001e37c71d437ae18e, 0x3f653d73f412483f3e0423f34b0f3eef01c3eeea823eca41f3eb78533eb304b3eac0373e9c3fd3e8a2b13e7401f3e698313e5d9e83e1db513dec2563d7cb413d7636e3d4009d3d2cc283d28a103cfa2fb3cbbb8d3caa2923ca00993c6311e3c3a9d63c290563c211683c150ef3bacc15, 0x42cf3cb42ad1674297ac142713014245bb54240c0842198b5420c87f41f624f41e701541e0b5041dd1c041c5c0741b481341ab0c9418c21a415d105410dbf240ca1f440c69ef40b014e4055a394027330401c9a73ffe8ad3ff61183fe1a343fd0a083fca9a63fb812b3f8b1ed3f750fc, 0x46990fd4660b9d46350974634376460d38a45f5b9f45c0bbd459641d455ea5045593894541939451ea6544d00904484a81446e39e445bafc444c1b344461ba4414bb943eb8a743e920c43d69f343b3398439a33c4390411437a98d437a1e343518d74330b14431b0cc430015942e20f2, 0x4b6e3f54b6d9614b42bb74b389454b2ea734a92b094a7fa164a7741a4a4ea4b4a3dbc149e2b0e49b2b1c499686f4971b6649719e149570f04954091494525e48ee8e64896396488fa2a488a3d8487c9c8482c2264818a6247fe9c747f9b4f47eb28c47e61164770ae346cf9bf46c91ad, 0x4e7bb354e719124e048a84dfd8234db02d34dacaa84dab9064d900c44d821484d79be24d40bf84d3ca904d39bca4d370f34d2fab64cf82af4ce71ae4cd11304ca79ee4c78af44c748834c733604c631954c4e2174c4093a4c2b99f4c242884c131cb4c0d3c94bc63cd4bc042c4b79375, 0x52a629f529d087529c2c95296a8f5256834523fa25523c14b523b29b522c24d51e610f51c515851b414d516129d515f95b515c003512f33750cf16350bb17e509828e5059b3d4ffc3594fae2384fab2764fab11d4f8d1f14f754104f5fab24f3f9f94f183214f0fac84eaea594ea200f, 0x55601d555360b755113c6550911c54efaef54e2b6a54d900554cf1e954cf16b54cf07954c83a554b22da545c84854522705450938544813b541f89a5419b6f5405068540333653dd9c553b213c5385299537b955536facc535905c5340009532914353191a852ef0e852c132a52aab8c, 0x5996bb459829fd59691ff59690c6591bb675919872591821358f538f58d035f58cb90e58a30c1586cc045859bd05840046580c88057b73c8579005d578029a573bbf7573b90857251bd56f583d56c62f056b43ff56468e5561626b55d309255c2c0355bf0de55b0bb855a28b45570386, 0x5d7c1e55d64b1a5d5e0525d550665d181765cd925a5cbf8cf5cb6b4d5c9aa185c8b88b5c6730d5c479375c0688c5c022855bcb9fa5b858495b6e06d5b691eb5b4e2cd5ac58bf5aa83115a7eb6d5a6d8765a6cba95a6981a5a460a95a2984a5a1441c59f4b5a59f201659be1b759a2120, 0x6144b2f60db1b060729aa60720dc6040a07602507c600099a5ffe9315fe21405faf4255fa79255f9b90b5f969355f9218f5f75b055f731f85f458385f3899c5f1e3b05eef3a15eda9bb5eb42cb5eb131f5eb01795e8d2d55e233585e200445e1e0ea5e0eb995dfbace5df11975d8babd, 0x664627765fb873656bb0865661fb64e322e64cb0f4647fbae646707463eea0163e7be463de9b163d8a6763beaa263a8060639f1b963478a2633ca0f633a16c633312c6322244631abb36313a2c630fbce627536b626f2e862430bd6231ac3622c8c26171257616f3cf6169b2c615a421, 0x6b54a416b4281b6b1d39b6b158286ac71466aaab456a8d1536a74ae46a6531e6a2baa16a201a169ef06969d0c0f697a0246921b746902a8b68f100668c706268b226a68a816a68970b3684c3fe680eaa66809b43674fad7674926f6747a4c671dae166e0a0966c425166c00bb66b33f0, 0x6fa30306f962436f8f4376f5582e6f3906b6f148706f1295e6efb0546e6ac0a6e67a196e5f0966e4a2896e210656dd92fa6dcf3036db12ee6d94af66d72a1b6d489226d1ab926ced02f6cdab426cb0b1d6c3335c6c008986be12066bd204d6bc415d6ba7b006ba523a6b84b3f6b57bbe, 0x740eae573bd8b973ad14f739836c7374a1c73473447345a36732481d731db8e72f782072ea2d672d7ab07275ba8726d8c0723b035722e974721b9af71fe99d71d69f6719d3dc718082971652b5714f1867144110710b1837104400708b94a707b03e70282f570071a96fbab536faab28, 0x771d9ca77199a076e3b0c76c09d776c092876b119476afabc76aea647628aac7612bc2760cb9c7606b5775ee1db75d1a9875a994975a68b275a1b9a759688e756a3e9755c3ee751f96e75061d274ed83274ec0d574e43bb74be1e0749f2b4749eba7749b92f747caa574258a0740f0ff, 0x7a8facf7a8e2637a5f04e7a0a3917a082ea7a03a4e79fea7579fb81279e834079cc01979c689b79b5c0b79ac89e7988412794b100791e1077914baf78fe23178e483378b736378b00d978af190788c99278840ac787f28d785d04077c8a5577c7ab777a1039778f16d774c329771f84c, 0x7d478217d211877d1003c7ce9c177ce0b777cc4a4a7cc089c7cb60c87c638ca7c628457c5f9527c3c0507c1f9037c16c267c013fa7bff3e17bfe2977beb0647bd19c97b8eae77b76a297b6eadf7b6e2de7b50bad7b41ab87b2fbd57b2a9cf7b1f0a67ad73ba7abcc307a9e00d7a9d07a, 0x7fffa047ff09117fbb3eb7fb89567f861237f429f77f2f9247f1a2e27f082457ecec017ec72b37ebcac27ea94147e5e0637e2a9967e0e3157e02bc47df8b327de417a7dc7a2f7d9f9847d9b17d7d60c0d7d4bb70]⟩

private def representatives : Array RepData_B1 := #[
  ⟨0, 1, 0x7fff80008000402007fff8080004000200, 0x7fff808000400020001003f805fc020002, repPencil0⟩,
  ⟨0, 4, 0x7fff80800040002007fff8080004000200, 0x7fff808000400020001000000800040002, repPencil1⟩,
  ⟨0, 2, 0x7fff808000004fe0101000080004000200, 0x7fff80800040000027f00bf80400040002, repPencil2⟩,
  ⟨0, 1, 0x1003fc01fefe010080800000000ff02, 0x80800000000ff027f00804040202ffff, repPencil3⟩,
  ⟨0, 1, 0x3fc0202fe01007f800000400ff02, 0x7f800000400ff02000000405fe04ffff, repPencil4⟩,
  ⟨0, 1, 0x1004040202fe010080808000400ff02, 0x80808000400ff027f00bfc09fe04ffff, repPencil5⟩,
  ⟨0, 1, 0x404020200000080800000000ff02, 0x7f80800040001017f00804040202ffff, repPencil6⟩,
  ⟨0, 1, 0x10040401fe0000007f800000400ff02, 0x808080000000101000000405fe04ffff, repPencil7⟩,
  ⟨0, 1, 0x1003fc0400ff020100003fc04000101, 0x100003fc040001017f00804040004ff00, repPencil8⟩,
  ⟨0, 2, 0x1003fc0000ff000100003fc0000ff02, 0x100003fc0000ff027f0080404000000ff, repPencil9⟩,
  ⟨0, 2, 0x1003fc0400ff020000004040000ff02, 0x100003fc0400010100003fc08000000ff, repPencil10⟩,
  ⟨0, 2, 0x4040400ff020100003fc0000ff02, 0x404040001017f0080404000000ff, repPencil11⟩,
  ⟨0, 1, 0x7f81003fc01feff0200000000000000002, 0x27f80004040202ff00, repPencil12⟩,
  ⟨0, 1, 0x80804040202ff0001000080004000000, 0x10000800040000007f813fc09fe0400ff, repPencil13⟩,
  ⟨0, 1, 0x80804040202ff0000000000000000002, 0x10000800040000007f80004040202ff00, repPencil14⟩,
  ⟨0, 1, 0x7fff803fc0202000000808000004000101, 0x7fbf8040000ff0200003fc080202ffff, repPencil15⟩,
  ⟨0, 1, 0x40402020000007f8080004000101, 0x80800000000ff027f00804040202ffff, repPencil16⟩,
  ⟨0, 1, 0x1000000000fe010080803fc01feff02, 0x800040000007f813fc09fe04ff00, repPencil17⟩,
  ⟨0, 1, 0x80004000000007f8040402020101, 0x10000000000000027f8000404020200ff, repPencil18⟩,
  ⟨0, 1, 0x400fe01007f803fc0202ff02, 0x10000800000000007f803fc080202ff00, repPencil19⟩,
  ⟨0, 1, 0x1008000400fe010080804040202ff02, 0x7f81004040202ff00, repPencil20⟩,
  ⟨0, 2, 0x7f81004040000fe01007f8040400000000, 0x1000000001fe01017f0080009fe04ff00, repPencil21⟩,
  ⟨0, 2, 0x80803fc0000fe010080803fc00000000, 0x80001fe0101000000001fe04ff00, repPencil22⟩,
  ⟨0, 1, 0x7f810040404000000007f8040404000002, 0x100000000202ff027f0080008020200ff, repPencil23⟩
]

private def cutTable : Array CutData_B1 := #[
  ⟨0, [], 0x7fff80008000402007fff8080004000200, 0x7fff808000400020001003f805fc020002, 0x8000000000001⟩,
  ⟨0, [4, 2], 0x1008000400fe0101000080004000002, 0x10000800040000027f00800080004ffff, 0x800000000000100⟩,
  ⟨0, [], 0x7fff80008000402007fff8080004000200, 0x7fff808000400020001003f805fc020002, 0x8000000000001⟩,
  ⟨0, [4, 2], 0x1008000400fe0101000080004000002, 0x10000800040000027f00800080004ffff, 0x800000000000100⟩,
  ⟨0, [], 0x7fff80008000402007fff8080004000200, 0x7fff808000400020001003f805fc020002, 0x8000000000001⟩,
  ⟨0, [4, 2], 0x1008000400fe0101000080004000002, 0x10000800040000027f00800080004ffff, 0x800000000000100⟩,
  ⟨1, [], 0x7fff80800040002007fff8080004000200, 0x7fff808000400020001000000800040002, 0x8000000000001⟩,
  ⟨1, [4, 2], 0x1000080004fe0101000080004000002, 0x10000800040000027f00bf805fc02ffff, 0x7f80402000000ff⟩,
  ⟨2, [], 0x7fff808000004fe0101000080004000200, 0x7fff80800040000027f00bf80400040002, 0x8000000000001⟩,
  ⟨2, [4, 2, 0, 4, 2, 0], 0x100008040002007fff8080004000002, 0x1000080004000200010000009fc02ffff, 0x800000000000100⟩,
  ⟨2, [0], 0x7fff800080400fe0101000080004000200, 0x7fff80800040000027f0080009fc020002, 0x8000000000001⟩,
  ⟨2, [4, 2, 0, 4, 2], 0x100800000402007fff8080004000002, 0x100008000400020001003f8040004ffff, 0x800000000000100⟩,
  ⟨2, [0], 0x7fff800080400fe0101000080004000200, 0x7fff80800040000027f0080009fc020002, 0x8000000000001⟩,
  ⟨2, [4, 2, 0, 4, 2], 0x100800000402007fff8080004000002, 0x100008000400020001003f8040004ffff, 0x800000000000100⟩,
  ⟨3, [], 0x1003fc01fefe010080800000000ff02, 0x80800000000ff027f00804040202ffff, 0x8000000000001⟩,
  ⟨3, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x40402020000007f8080004000101, 0x7f808000400010100003fc09fe040000, 0x7f808000000000100⟩,
  ⟨3, [3, 2, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x80800000000ff0201000040402020002, 0x10000404020200027f81000000000ff00, 0x80000000000000001⟩,
  ⟨3, [4, 2], 0x7f81008000400ff000000003fc01fe0000, 0x3fc01fe00007f8000008000400ff, 0x7f80800000000ff01⟩,
  ⟨4, [], 0x3fc0202fe01007f800000400ff02, 0x7f800000400ff02000000405fe04ffff, 0x8000000000001⟩,
  ⟨4, [4, 2, 0, 4, 2, 0], 0x10040401fe000000808080000000101, 0x8080800000001017f00bfc0802020000, 0x800000000000100⟩,
  ⟨4, [3, 2], 0x7f81000000400ff0200000040401fe0002, 0x40401fe00027f80000000004ff00, 0x800000000000100⟩,
  ⟨4, [4, 4, 0, 4, 2, 0], 0x80808000000ff000100003fc02020000, 0x100003fc020200007f8100008000000ff, 0x7f80800000000ff01⟩,
  ⟨4, [0], 0x40401fefe01007f808000000ff02, 0x7f808000000ff0200003fc080202ffff, 0x8000000000001⟩,
  ⟨4, [4, 2, 0, 4, 2], 0x1003fc0202000000808000004000101, 0x8080000040001017f0080405fe040000, 0x800000000000100⟩,
  ⟨4, [0, 3, 2], 0x7f81008000000ff020000003fc02020002, 0x3fc020200027f80000080000ff00, 0x800000000000100⟩,
  ⟨4, [4, 2, 0, 4, 4], 0x80800000400ff0001000040401fe0000, 0x1000040401fe00007f8100000000400ff, 0x7f80800000000ff01⟩,
  ⟨5, [], 0x1004040202fe010080808000400ff02, 0x80808000400ff027f00bfc09fe04ffff, 0x8000000000001⟩,
  ⟨5, [4, 4, 0, 3, 2], 0x80808000400ff020100003fc01fe0002, 0x100003fc01fe00027f81000080004ff00, 0x800000000000100⟩,
  ⟨6, [], 0x404020200000080800000000ff02, 0x7f80800040001017f00804040202ffff, 0x8000000000001⟩,
  ⟨6, [1, 0, 4, 2, 0, 1], 0x1003fc01fefe01007f8080004000101, 0x80800000000ff0200003fc09fe040000, 0x402000000⟩,
  ⟨6, [3, 2, 0, 3, 2], 0x7f81008000400ff0001000040402020002, 0x3fc01fe00007f81000000000ff00, 0x3fc0600000000⟩,
  ⟨6, [4, 2, 1, 0, 4, 4, 0, 1], 0x80800000000ff020000003fc01fe0000, 0x10000404020200027f8000008000400ff, 0x7f80800000000ff01⟩,
  ⟨7, [], 0x10040401fe0000007f800000400ff02, 0x808080000000101000000405fe04ffff, 0x8000000000001⟩,
  ⟨7, [1, 0, 4, 2, 0], 0x3fc0202fe0100808080000000101, 0x7f800000400ff027f00bfc0802020000, 0x402000000⟩,
  ⟨7, [0, 4, 4, 0], 0x80808000000ff0000000040401fe0002, 0x100003fc020200007f80000000004ff00, 0x4000002000000⟩,
  ⟨7, [4, 2, 0, 3, 2, 0], 0x7f81000000400ff020100003fc02020000, 0x40401fe00027f8100008000000ff, 0x40000020000⟩,
  ⟨7, [0], 0x1003fc02020000007f808000000ff02, 0x80800000400010100003fc080202ffff, 0x8000000000001⟩,
  ⟨7, [4, 2, 0, 4, 2], 0x40401fefe0100808000004000101, 0x7f808000000ff027f0080405fe040000, 0x800000000000100⟩,
  ⟨7, [4, 4, 0], 0x80800000400ff000000003fc02020002, 0x1000040401fe00007f80000080000ff00, 0x4000002000000⟩,
  ⟨7, [3, 2, 0, 4, 2], 0x7f81008000000ff0201000040401fe0000, 0x3fc020200027f8100000000400ff, 0x40000020000⟩,
  ⟨0, [4, 2], 0x3fc01fe00000080808000400ff02, 0x7f80000000001017f00bfc09fe04ffff, 0x8080405fe040101⟩,
  ⟨0, [4, 2], 0x1004040202fe01007f8000000000101, 0x80808000400ff0200000040402020000, 0x80bfc0001fe0101⟩,
  ⟨0, [4, 2], 0x7f81000000000ff000100003fc01fe0002, 0x404020200007f81000080004ff00, 0x7fbfc0001fe00ff⟩,
  ⟨0, [4, 2], 0x80808000400ff0200000040402020000, 0x100003fc01fe00027f8000000000000ff, 0x7f80405fe0400ff⟩,
  ⟨3, [], 0x1003fc01fefe010080800000000ff02, 0x80800000000ff027f00804040202ffff, 0x8000000000001⟩,
  ⟨3, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x40402020000007f8080004000101, 0x7f808000400010100003fc09fe040000, 0x7f808000000000100⟩,
  ⟨4, [], 0x3fc0202fe01007f800000400ff02, 0x7f800000400ff02000000405fe04ffff, 0x8000000000001⟩,
  ⟨4, [4, 2, 0, 4, 2, 0], 0x10040401fe000000808080000000101, 0x8080800000001017f00bfc0802020000, 0x800000000000100⟩,
  ⟨3, [3, 2, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x80800000000ff0201000040402020002, 0x10000404020200027f81000000000ff00, 0x80000000000000001⟩,
  ⟨3, [4, 2], 0x7f81008000400ff000000003fc01fe0000, 0x3fc01fe00007f8000008000400ff, 0x7f80800000000ff01⟩,
  ⟨4, [3, 2], 0x7f81000000400ff0200000040401fe0002, 0x40401fe00027f80000000004ff00, 0x800000000000100⟩,
  ⟨4, [4, 4, 0, 4, 2, 0], 0x80808000000ff000100003fc02020000, 0x100003fc020200007f8100008000000ff, 0x7f80800000000ff01⟩,
  ⟨4, [0], 0x40401fefe01007f808000000ff02, 0x7f808000000ff0200003fc080202ffff, 0x8000000000001⟩,
  ⟨4, [4, 2, 0, 4, 2], 0x1003fc0202000000808000004000101, 0x8080000040001017f0080405fe040000, 0x800000000000100⟩,
  ⟨5, [], 0x1004040202fe010080808000400ff02, 0x80808000400ff027f00bfc09fe04ffff, 0x8000000000001⟩,
  ⟨4, [0, 3, 2], 0x7f81008000000ff020000003fc02020002, 0x3fc020200027f80000080000ff00, 0x800000000000100⟩,
  ⟨4, [4, 2, 0, 4, 4], 0x80800000400ff0001000040401fe0000, 0x1000040401fe00007f8100000000400ff, 0x7f80800000000ff01⟩,
  ⟨5, [4, 4, 0, 3, 2], 0x80808000400ff020100003fc01fe0002, 0x100003fc01fe00027f81000080004ff00, 0x800000000000100⟩,
  ⟨6, [], 0x404020200000080800000000ff02, 0x7f80800040001017f00804040202ffff, 0x8000000000001⟩,
  ⟨6, [1, 0, 4, 2, 0, 1], 0x1003fc01fefe01007f8080004000101, 0x80800000000ff0200003fc09fe040000, 0x402000000⟩,
  ⟨7, [], 0x10040401fe0000007f800000400ff02, 0x808080000000101000000405fe04ffff, 0x8000000000001⟩,
  ⟨7, [1, 0, 4, 2, 0], 0x3fc0202fe0100808080000000101, 0x7f800000400ff027f00bfc0802020000, 0x402000000⟩,
  ⟨6, [3, 2, 0, 3, 2], 0x7f81008000400ff0001000040402020002, 0x3fc01fe00007f81000000000ff00, 0x3fc0600000000⟩,
  ⟨6, [4, 2, 1, 0, 4, 4, 0, 1], 0x80800000000ff020000003fc01fe0000, 0x10000404020200027f8000008000400ff, 0x7f80800000000ff01⟩,
  ⟨7, [0, 4, 4, 0], 0x80808000000ff0000000040401fe0002, 0x100003fc020200007f80000000004ff00, 0x4000002000000⟩,
  ⟨7, [4, 2, 0, 3, 2, 0], 0x7f81000000400ff020100003fc02020000, 0x40401fe00027f8100008000000ff, 0x40000020000⟩,
  ⟨7, [0], 0x1003fc02020000007f808000000ff02, 0x80800000400010100003fc080202ffff, 0x8000000000001⟩,
  ⟨7, [4, 2, 0, 4, 2], 0x40401fefe0100808000004000101, 0x7f808000000ff027f0080405fe040000, 0x800000000000100⟩,
  ⟨0, [4, 2], 0x3fc01fe00000080808000400ff02, 0x7f80000000001017f00bfc09fe04ffff, 0x8080405fe040101⟩,
  ⟨0, [4, 2], 0x1004040202fe01007f8000000000101, 0x80808000400ff0200000040402020000, 0x80bfc0001fe0101⟩,
  ⟨7, [4, 4, 0], 0x80800000400ff000000003fc02020002, 0x1000040401fe00007f80000080000ff00, 0x4000002000000⟩,
  ⟨7, [3, 2, 0, 4, 2], 0x7f81008000000ff0201000040401fe0000, 0x3fc020200027f8100000000400ff, 0x40000020000⟩,
  ⟨0, [4, 2], 0x7f81000000000ff000100003fc01fe0002, 0x404020200007f81000080004ff00, 0x7fbfc0001fe00ff⟩,
  ⟨0, [4, 2], 0x80808000400ff0200000040402020000, 0x100003fc01fe00027f8000000000000ff, 0x7f80405fe0400ff⟩,
  ⟨8, [], 0x1003fc0400ff020100003fc04000101, 0x100003fc040001017f00804040004ff00, 0x8000000000001⟩,
  ⟨8, [2, 0, 4, 2, 0], 0x7f81008000202fe0100808080002020002, 0x8080800020200027f8000009fe04ffff, 0x800000000000100⟩,
  ⟨8, [4, 2, 0, 4, 2, 0], 0x808080001fefe01007f8080001fe0002, 0x7f8080001fe00027f81000080202ffff, 0x800000000000100⟩,
  ⟨8, [4], 0x1004040400ff000100004040400ff02, 0x100004040400ff027f00bfc08000400ff, 0x800000000000100⟩,
  ⟨9, [], 0x1003fc0000ff000100003fc0000ff02, 0x100003fc0000ff027f0080404000000ff, 0x8000000000001⟩,
  ⟨9, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1, 0], 0x4040400ff0200000040404000101, 0x4040400010100003fc080004ff00, 0x7f808000000000100⟩,
  ⟨9, [2, 0, 3, 2, 0], 0x80800000202fe01007f8000002020002, 0x7f80000020200027f8100001fe04ffff, 0x800000000000100⟩,
  ⟨9, [4, 4, 2, 1, 0, 3, 2, 0, 1], 0x7f810080001fe000000808080001fe0000, 0x808080001fe00007f800000802020000, 0x80000000000ff01⟩,
  ⟨9, [4, 2, 0, 4, 2, 0], 0x7f810000001fefe0100808000001fe0002, 0x808000001fe00027f80000000202ffff, 0x800000000000100⟩,
  ⟨9, [3, 2, 0, 4, 4, 1, 0, 3, 2, 0, 1, 0], 0x808080002020000007f8080002020000, 0x7f80800020200007f8100009fe040000, 0x7f808000000000100⟩,
  ⟨9, [3, 0, 4, 2, 1, 0, 3, 2, 0, 1, 0], 0x3fc0400ff000000003fc0400ff02, 0x3fc0400ff02000000404000400ff, 0x8000000010000⟩,
  ⟨9, [4, 0, 4, 4, 0], 0x1004040000ff0201000040400000101, 0x10000404000001017f00bfc080000ff00, 0x7f80800000000ff01⟩,
  ⟨10, [], 0x1003fc0400ff020000004040000ff02, 0x100003fc0400010100003fc08000000ff, 0x8000000000001⟩,
  ⟨10, [1, 0, 4, 2, 0, 1], 0x4040000ff000100003fc04000101, 0x4040000ff027f00804040004ff00, 0x402000000⟩,
  ⟨10, [2, 0, 4, 2, 1, 0, 3, 2, 0, 1, 0], 0x808000001fe000000808080002020002, 0x7f8000001fe00007f8000009fe04ffff, 0x40200000000⟩,
  ⟨10, [4, 4, 2, 0, 4, 4, 0], 0x7f81008000202fe01007f8000001fe0000, 0x8080800020200027f810000002020000, 0x4000002000000⟩,
  ⟨10, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 0x7f810000002020000007f8080001fe0002, 0x8080000020200007f81000080202ffff, 0x40200000000⟩,
  ⟨10, [4, 2, 0, 4, 2, 0], 0x808080001fefe0100808000002020000, 0x7f8080001fe00027f8000001fe040000, 0x800000000000100⟩,
  ⟨10, [4, 1, 0, 3, 2, 0, 1], 0x3fc0000ff020100004040400ff02, 0x3fc000001017f00bfc08000400ff, 0x40200000000⟩,
  ⟨10, [3, 0, 3, 2, 0], 0x1004040400ff000000003fc00000101, 0x100004040400ff020000004040000ff00, 0x3fc0600000000⟩,
  ⟨11, [], 0x4040400ff020100003fc0000ff02, 0x404040001017f0080404000000ff, 0x8000000000001⟩,
  ⟨11, [1, 0, 4, 2, 0, 1], 0x1003fc0000ff0000000040404000101, 0x100003fc0000ff0200003fc080004ff00, 0x402000000⟩,
  ⟨11, [4, 4, 2, 1, 0, 4, 2, 0, 1], 0x7f810080001fe0000007f8000002020002, 0x808080001fe00007f8100001fe04ffff, 0x7f808000000000100⟩,
  ⟨11, [4, 4, 2], 0x80800000202fe0100808080001fe0000, 0x7f80000020200027f800000802020000, 0x4000002000000⟩,
  ⟨11, [4, 2, 0, 4, 2, 0], 0x80808000202000000808000001fe0002, 0x7f80800020200007f80000000202ffff, 0x800000000000100⟩,
  ⟨11, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 0x7f810000001fefe01007f8080002020000, 0x808000001fe00027f8100009fe040000, 0x40200000000⟩,
  ⟨11, [3, 0, 4, 2, 0], 0x1004040000ff020000003fc0400ff02, 0x1000040400000101000000404000400ff, 0x40000020000⟩,
  ⟨11, [3, 0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 0x3fc0400ff0001000040400000101, 0x3fc0400ff027f00bfc080000ff00, 0x80000000000000001⟩,
  ⟨3, [], 0x1003fc01fefe010080800000000ff02, 0x80800000000ff027f00804040202ffff, 0x8000000000001⟩,
  ⟨3, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x40402020000007f8080004000101, 0x7f808000400010100003fc09fe040000, 0x7f808000000000100⟩,
  ⟨4, [], 0x3fc0202fe01007f800000400ff02, 0x7f800000400ff02000000405fe04ffff, 0x8000000000001⟩,
  ⟨4, [4, 2, 0, 4, 2, 0], 0x10040401fe000000808080000000101, 0x8080800000001017f00bfc0802020000, 0x800000000000100⟩,
  ⟨4, [0], 0x40401fefe01007f808000000ff02, 0x7f808000000ff0200003fc080202ffff, 0x8000000000001⟩,
  ⟨4, [4, 2, 0, 4, 2], 0x1003fc0202000000808000004000101, 0x8080000040001017f0080405fe040000, 0x800000000000100⟩,
  ⟨5, [], 0x1004040202fe010080808000400ff02, 0x80808000400ff027f00bfc09fe04ffff, 0x8000000000001⟩,
  ⟨3, [3, 2, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x80800000000ff0201000040402020002, 0x10000404020200027f81000000000ff00, 0x80000000000000001⟩,
  ⟨3, [4, 2], 0x7f81008000400ff000000003fc01fe0000, 0x3fc01fe00007f8000008000400ff, 0x7f80800000000ff01⟩,
  ⟨4, [3, 2], 0x7f81000000400ff0200000040401fe0002, 0x40401fe00027f80000000004ff00, 0x800000000000100⟩,
  ⟨4, [4, 4, 0, 4, 2, 0], 0x80808000000ff000100003fc02020000, 0x100003fc020200007f8100008000000ff, 0x7f80800000000ff01⟩,
  ⟨4, [0, 3, 2], 0x7f81008000000ff020000003fc02020002, 0x3fc020200027f80000080000ff00, 0x800000000000100⟩,
  ⟨4, [4, 2, 0, 4, 4], 0x80800000400ff0001000040401fe0000, 0x1000040401fe00007f8100000000400ff, 0x7f80800000000ff01⟩,
  ⟨5, [4, 4, 0, 3, 2], 0x80808000400ff020100003fc01fe0002, 0x100003fc01fe00027f81000080004ff00, 0x800000000000100⟩,
  ⟨6, [], 0x404020200000080800000000ff02, 0x7f80800040001017f00804040202ffff, 0x8000000000001⟩,
  ⟨6, [1, 0, 4, 2, 0, 1], 0x1003fc01fefe01007f8080004000101, 0x80800000000ff0200003fc09fe040000, 0x402000000⟩,
  ⟨7, [], 0x10040401fe0000007f800000400ff02, 0x808080000000101000000405fe04ffff, 0x8000000000001⟩,
  ⟨7, [1, 0, 4, 2, 0], 0x3fc0202fe0100808080000000101, 0x7f800000400ff027f00bfc0802020000, 0x402000000⟩,
  ⟨7, [0], 0x1003fc02020000007f808000000ff02, 0x80800000400010100003fc080202ffff, 0x8000000000001⟩,
  ⟨7, [4, 2, 0, 4, 2], 0x40401fefe0100808000004000101, 0x7f808000000ff027f0080405fe040000, 0x800000000000100⟩,
  ⟨0, [4, 2], 0x3fc01fe00000080808000400ff02, 0x7f80000000001017f00bfc09fe04ffff, 0x8080405fe040101⟩,
  ⟨0, [4, 2], 0x1004040202fe01007f8000000000101, 0x80808000400ff0200000040402020000, 0x80bfc0001fe0101⟩,
  ⟨6, [3, 2, 0, 3, 2], 0x7f81008000400ff0001000040402020002, 0x3fc01fe00007f81000000000ff00, 0x3fc0600000000⟩,
  ⟨6, [4, 2, 1, 0, 4, 4, 0, 1], 0x80800000000ff020000003fc01fe0000, 0x10000404020200027f8000008000400ff, 0x7f80800000000ff01⟩,
  ⟨7, [0, 4, 4, 0], 0x80808000000ff0000000040401fe0002, 0x100003fc020200007f80000000004ff00, 0x4000002000000⟩,
  ⟨7, [4, 2, 0, 3, 2, 0], 0x7f81000000400ff020100003fc02020000, 0x40401fe00027f8100008000000ff, 0x40000020000⟩,
  ⟨7, [4, 4, 0], 0x80800000400ff000000003fc02020002, 0x1000040401fe00007f80000080000ff00, 0x4000002000000⟩,
  ⟨7, [3, 2, 0, 4, 2], 0x7f81008000000ff0201000040401fe0000, 0x3fc020200027f8100000000400ff, 0x40000020000⟩,
  ⟨0, [4, 2], 0x7f81000000000ff000100003fc01fe0002, 0x404020200007f81000080004ff00, 0x7fbfc0001fe00ff⟩,
  ⟨0, [4, 2], 0x80808000400ff0200000040402020000, 0x100003fc01fe00027f8000000000000ff, 0x7f80405fe0400ff⟩,
  ⟨8, [0], 0x10080001feff0201000080001fe0101, 0x1000080001fe01017f00800080202ff00, 0x8000000000001⟩,
  ⟨8, [4, 2, 0, 2], 0x7f81004040400fe0100808040404000002, 0x8080404040000027f803fc080004ffff, 0x800000000000100⟩,
  ⟨9, [0], 0x10000001feff0001000000001feff02, 0x1000000001feff027f0080000020200ff, 0x8000000000001⟩,
  ⟨9, [3, 2, 0, 4, 4, 1, 0, 3, 2, 0, 1], 0x8000202ff0200000080002020101, 0x80002020101000000009fe04ff00, 0x7f808000000000100⟩,
  ⟨9, [3, 2, 0, 2], 0x80804040000fe01007f8040400000002, 0x7f80404000000027f813fc080000ffff, 0x800000000000100⟩,
  ⟨9, [0, 4, 4, 2, 1, 0, 3, 2, 0, 1], 0x7f81003fc040000000080803fc04000000, 0x80803fc040000007f800040400040000, 0x80000000000ff01⟩,
  ⟨8, [4, 2, 0, 4, 2], 0x80803fc0400fe01007f803fc04000002, 0x7f803fc040000027f81004040004ffff, 0x800000000000100⟩,
  ⟨8, [0, 4], 0x1008000202ff000100008000202ff02, 0x100008000202ff027f0080009fe0400ff, 0x800000000000100⟩,
  ⟨9, [4, 2, 0, 4, 2], 0x7f81003fc0000fe010080803fc00000002, 0x80803fc000000027f80004040000ffff, 0x800000000000100⟩,
  ⟨9, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x808040404000000007f8040404000000, 0x7f80404040000007f813fc0800040000, 0x7f808000000000100⟩,
  ⟨9, [4, 2, 0, 3, 1, 0, 3, 2, 0, 1], 0x80001feff0000000080001feff02, 0x80001feff02000000008020200ff, 0x8000000010000⟩,
  ⟨9, [4, 4, 0, 4], 0x1000000202ff0201000000002020101, 0x10000000020201017f0080001fe04ff00, 0x7f80800000000ff01⟩,
  ⟨10, [0], 0x10080001feff020000000000202ff02, 0x1000080001fe0101000000001fe0400ff, 0x8000000000001⟩,
  ⟨10, [1, 0, 4, 2, 0, 1, 0], 0x202ff0001000080001fe0101, 0x202ff027f00800080202ff00, 0x402000000⟩,
  ⟨10, [4, 2, 0, 2, 1, 0, 3, 2, 0, 1], 0x80803fc0000000000808040404000002, 0x7f803fc000000007f803fc080004ffff, 0x40200000000⟩,
  ⟨10, [4, 4, 0, 4, 4, 2], 0x7f81004040400fe01007f803fc00000000, 0x8080404040000027f810040400000000, 0x4000002000000⟩,
  ⟨11, [0], 0x8000202ff0201000000001feff02, 0x800020201017f0080000020200ff, 0x8000000000001⟩,
  ⟨11, [1, 0, 4, 2, 0, 1, 0], 0x10000001feff0000000080002020101, 0x1000000001feff02000000009fe04ff00, 0x402000000⟩,
  ⟨11, [0, 4, 4, 2, 1, 0, 4, 2, 0, 1], 0x7f81003fc04000000007f8040400000002, 0x80803fc040000007f813fc080000ffff, 0x7f808000000000100⟩,
  ⟨11, [0, 4, 4, 2], 0x80804040000fe010080803fc04000000, 0x7f80404000000027f800040400040000, 0x4000002000000⟩,
  ⟨10, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x7f810040400000000007f803fc04000002, 0x8080404000000007f81004040004ffff, 0x40200000000⟩,
  ⟨10, [4, 2, 0, 4, 2], 0x80803fc0400fe0100808040400000000, 0x7f803fc040000027f803fc0800000000, 0x800000000000100⟩,
  ⟨10, [0, 4, 1, 0, 3, 2, 0, 1], 0x1feff020100008000202ff02, 0x1fe01017f0080009fe0400ff, 0x40200000000⟩,
  ⟨10, [3, 2, 0, 3], 0x1008000202ff0000000000001fe0101, 0x100008000202ff020000000000202ff00, 0x3fc0600000000⟩,
  ⟨11, [4, 2, 0, 4, 2], 0x8080404040000000080803fc00000002, 0x7f80404040000007f80004040000ffff, 0x800000000000100⟩,
  ⟨11, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x7f81003fc0000fe01007f8040404000000, 0x80803fc000000027f813fc0800040000, 0x40200000000⟩,
  ⟨11, [4, 2, 0, 3], 0x1000000202ff0200000080001feff02, 0x1000000002020101000000008020200ff, 0x40000020000⟩,
  ⟨11, [4, 2, 0, 3, 1, 0, 4, 2, 0, 1], 0x80001feff0001000000002020101, 0x80001feff027f0080001fe04ff00, 0x80000000000000001⟩,
  ⟨8, [0], 0x10080001feff0201000080001fe0101, 0x1000080001fe01017f00800080202ff00, 0x8000000000001⟩,
  ⟨9, [0], 0x10000001feff0001000000001feff02, 0x1000000001feff027f0080000020200ff, 0x8000000000001⟩,
  ⟨9, [3, 2, 0, 4, 4, 1, 0, 3, 2, 0, 1], 0x8000202ff0200000080002020101, 0x80002020101000000009fe04ff00, 0x7f808000000000100⟩,
  ⟨8, [4, 2, 0, 2], 0x7f81004040400fe0100808040404000002, 0x8080404040000027f803fc080004ffff, 0x800000000000100⟩,
  ⟨9, [3, 2, 0, 2], 0x80804040000fe01007f8040400000002, 0x7f80404000000027f813fc080000ffff, 0x800000000000100⟩,
  ⟨9, [0, 4, 4, 2, 1, 0, 3, 2, 0, 1], 0x7f81003fc040000000080803fc04000000, 0x80803fc040000007f800040400040000, 0x80000000000ff01⟩,
  ⟨8, [4, 2, 0, 4, 2], 0x80803fc0400fe01007f803fc04000002, 0x7f803fc040000027f81004040004ffff, 0x800000000000100⟩,
  ⟨9, [4, 2, 0, 4, 2], 0x7f81003fc0000fe010080803fc00000002, 0x80803fc000000027f80004040000ffff, 0x800000000000100⟩,
  ⟨9, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x808040404000000007f8040404000000, 0x7f80404040000007f813fc0800040000, 0x7f808000000000100⟩,
  ⟨8, [0, 4], 0x1008000202ff000100008000202ff02, 0x100008000202ff027f0080009fe0400ff, 0x800000000000100⟩,
  ⟨9, [4, 2, 0, 3, 1, 0, 3, 2, 0, 1], 0x80001feff0000000080001feff02, 0x80001feff02000000008020200ff, 0x8000000010000⟩,
  ⟨9, [4, 4, 0, 4], 0x1000000202ff0201000000002020101, 0x10000000020201017f0080001fe04ff00, 0x7f80800000000ff01⟩,
  ⟨10, [0], 0x10080001feff020000000000202ff02, 0x1000080001fe0101000000001fe0400ff, 0x8000000000001⟩,
  ⟨10, [1, 0, 4, 2, 0, 1, 0], 0x202ff0001000080001fe0101, 0x202ff027f00800080202ff00, 0x402000000⟩,
  ⟨11, [0], 0x8000202ff0201000000001feff02, 0x800020201017f0080000020200ff, 0x8000000000001⟩,
  ⟨11, [1, 0, 4, 2, 0, 1, 0], 0x10000001feff0000000080002020101, 0x1000000001feff02000000009fe04ff00, 0x402000000⟩,
  ⟨10, [4, 2, 0, 2, 1, 0, 3, 2, 0, 1], 0x80803fc0000000000808040404000002, 0x7f803fc000000007f803fc080004ffff, 0x40200000000⟩,
  ⟨10, [4, 4, 0, 4, 4, 2], 0x7f81004040400fe01007f803fc00000000, 0x8080404040000027f810040400000000, 0x4000002000000⟩,
  ⟨11, [0, 4, 4, 2, 1, 0, 4, 2, 0, 1], 0x7f81003fc04000000007f8040400000002, 0x80803fc040000007f813fc080000ffff, 0x7f808000000000100⟩,
  ⟨11, [0, 4, 4, 2], 0x80804040000fe010080803fc04000000, 0x7f80404000000027f800040400040000, 0x4000002000000⟩,
  ⟨10, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x7f810040400000000007f803fc04000002, 0x8080404000000007f81004040004ffff, 0x40200000000⟩,
  ⟨10, [4, 2, 0, 4, 2], 0x80803fc0400fe0100808040400000000, 0x7f803fc040000027f803fc0800000000, 0x800000000000100⟩,
  ⟨11, [4, 2, 0, 4, 2], 0x8080404040000000080803fc00000002, 0x7f80404040000007f80004040000ffff, 0x800000000000100⟩,
  ⟨11, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x7f81003fc0000fe01007f8040404000000, 0x80803fc000000027f813fc0800040000, 0x40200000000⟩,
  ⟨10, [0, 4, 1, 0, 3, 2, 0, 1], 0x1feff020100008000202ff02, 0x1fe01017f0080009fe0400ff, 0x40200000000⟩,
  ⟨10, [3, 2, 0, 3], 0x1008000202ff0000000000001fe0101, 0x100008000202ff020000000000202ff00, 0x3fc0600000000⟩,
  ⟨11, [4, 2, 0, 3], 0x1000000202ff0200000080001feff02, 0x1000000002020101000000008020200ff, 0x40000020000⟩,
  ⟨11, [4, 2, 0, 3, 1, 0, 4, 2, 0, 1], 0x80001feff0001000000002020101, 0x80001feff027f0080001fe04ff00, 0x80000000000000001⟩,
  ⟨12, [], 0x7f81003fc01feff0200000000000000002, 0x27f80004040202ff00, 0x8000000000001⟩,
  ⟨13, [], 0x80804040202ff0001000080004000000, 0x10000800040000007f813fc09fe0400ff, 0x8000000000001⟩,
  ⟨12, [4, 4, 2, 0, 4, 4, 2, 1, 0, 3, 2, 0, 1], 0x1000000000000000808040402020101, 0x8080404020201017f008000000000000, 0x80000000000ff01⟩,
  ⟨13, [4, 4, 2, 0, 4, 4, 2, 1, 0, 3, 2, 0, 1], 0x8000400fe01007f803fc01feff02, 0x7f803fc01feff020000000080004ffff, 0x7f808000000000100⟩,
  ⟨12, [3, 2, 0, 4, 4, 1, 0, 3, 2, 0, 1], 0x4000000007f8040401fe0101, 0x7f8040401fe010100000000000040000, 0x7f808000000000100⟩,
  ⟨13, [3, 2, 0, 4, 4, 1, 0, 3, 2, 0, 1], 0x1008000000fe010080803fc0202ff02, 0x80803fc0202ff027f00800080000ffff, 0x7f808000000000100⟩,
  ⟨13, [4, 0, 2], 0x80803fc0202ff0201000000004000002, 0x10000000040000027f8100405fe04ff00, 0x800000000000100⟩,
  ⟨12, [4, 0, 2], 0x7f810040401feff0000000080000000000, 0x800000000007f803fc08020200ff, 0x7f80800000000ff01⟩,
  ⟨12, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x80000000000007f803fc02020101, 0x7f803fc0202010100000000800000000, 0x7f808000000000100⟩,
  ⟨13, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x1000000400fe0100808040401feff02, 0x808040401feff027f00800000004ffff, 0x7f808000000000100⟩,
  ⟨13, [2, 0, 4], 0x808040401feff0201000080000000002, 0x10000800000000027f813fc080202ff00, 0x800000000000100⟩,
  ⟨12, [2, 0, 4], 0x7f81003fc0202ff0000000000004000000, 0x40000007f8000405fe0400ff, 0x7f80800000000ff01⟩,
  ⟨13, [4, 2, 0, 4, 2], 0x7f81004040202ff0200000080004000002, 0x800040000027f803fc09fe04ff00, 0x800000000000100⟩,
  ⟨12, [4, 2, 0, 4, 2], 0x80803fc01feff0001000000000000000, 0x10000000000000007f8100404020200ff, 0x800000000000100⟩,
  ⟨13, [3, 0, 3, 1, 0, 3, 2, 0, 1], 0x100800040000000080803fc01fe0101, 0x80803fc01fe01017f008000800040000, 0x8000000010000⟩,
  ⟨12, [3, 0, 3, 1, 0, 3, 2, 0, 1], 0xfe01007f804040202ff02, 0x7f804040202ff020000000000000ffff, 0x80000000000000001⟩,
  ⟨14, [], 0x80804040202ff0000000000000000002, 0x10000800040000007f80004040202ff00, 0x8000000000001⟩,
  ⟨14, [1, 0, 4, 2, 0, 1], 0x7f81003fc01feff0201000080004000000, 0x27f813fc09fe0400ff, 0x402000000⟩,
  ⟨14, [4, 4, 2, 0, 4, 4, 2], 0x8000400fe0100808040402020101, 0x7f803fc01feff027f008000000000000, 0x4000002000000⟩,
  ⟨14, [4, 4, 2, 0, 4, 4, 2, 1, 0, 4, 2, 0, 1], 0x10000000000000007f803fc01feff02, 0x8080404020201010000000080004ffff, 0x7f808000000000100⟩,
  ⟨14, [3, 2, 0, 4, 4, 1, 0, 4, 4, 0, 1], 0x1008000000fe01007f8040401fe0101, 0x80803fc0202ff0200000000000040000, 0x5fe020000⟩,
  ⟨14, [3, 2, 0, 4, 4, 1, 0, 3, 2, 0, 1], 0x40000000080803fc0202ff02, 0x7f8040401fe01017f00800080000ffff, 0x7f808000000000100⟩,
  ⟨14, [4, 0, 2, 1, 0, 3, 2, 0, 1], 0x7f810040401feff0001000000004000002, 0x800000000007f8100405fe04ff00, 0x40200000000⟩,
  ⟨14, [4, 0, 2, 1, 0, 4, 4, 0, 1], 0x80803fc0202ff0200000080000000000, 0x10000000040000027f803fc08020200ff, 0x7f80800000000ff01⟩,
  ⟨14, [4, 4, 0, 3, 2, 1, 0, 4, 4, 0, 1], 0x1000000400fe01007f803fc02020101, 0x808040401feff0200000000800000000, 0x5fe020000⟩,
  ⟨14, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x8000000000000808040401feff02, 0x7f803fc020201017f00800000004ffff, 0x7f808000000000100⟩,
  ⟨14, [2, 0, 4, 1, 0, 3, 2, 0, 1], 0x7f81003fc0202ff0001000080000000002, 0x40000007f813fc080202ff00, 0x40200000000⟩,
  ⟨14, [2, 0, 4, 1, 0, 4, 4, 0, 1], 0x808040401feff0200000000004000000, 0x10000800000000027f8000405fe0400ff, 0x7f80800000000ff01⟩,
  ⟨14, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x80803fc01feff0000000080004000002, 0x10000000000000007f803fc09fe04ff00, 0x40200000000⟩,
  ⟨14, [4, 2, 0, 4, 2], 0x7f81004040202ff0201000000000000000, 0x800040000027f8100404020200ff, 0x800000000000100⟩,
  ⟨14, [3, 0, 3, 1, 0, 4, 2, 0, 1], 0xfe010080803fc01fe0101, 0x7f804040202ff027f008000800040000, 0x8000000010000⟩,
  ⟨14, [3, 0, 3], 0x10080004000000007f804040202ff02, 0x80803fc01fe01010000000000000ffff, 0x3fc0600000000⟩,
  ⟨15, [], 0x7fff803fc0202000000808000004000101, 0x7fbf8040000ff0200003fc080202ffff, 0x8000000000001⟩,
  ⟨15, [4, 2, 0, 4, 2, 0], 0x40401fe0200007f808000000ff02, 0x8080001fc0201017f0080405fe040000, 0x800000000000100⟩,
  ⟨15, [0], 0x7fff8040401fe000000808080000000101, 0x7f80001fc02ff02000000405fe04ffff, 0x8000000000001⟩,
  ⟨15, [4, 2, 0, 4, 2], 0x3fc02020200007f800000400ff02, 0x80bf804000001017f00bfc0802020000, 0x800000000000100⟩,
  ⟨16, [], 0x40402020000007f8080004000101, 0x80800000000ff027f00804040202ffff, 0x8000000000001⟩,
  ⟨16, [4, 2, 1, 0, 4, 2, 0, 1], 0x7fff803fc01fe02000080800000000ff02, 0x7fbf805fc02010100003fc09fe040000, 0x800000000000100⟩,
  ⟨15, [1, 0], 0x7fff8040402020200007f8000000000101, 0x7f80000000001017f00bfc09fe04ffff, 0x8000000000001⟩,
  ⟨15, [4, 2, 1, 0, 4, 2], 0x3fc01fe00000080808000400ff02, 0x80bf805fc02ff0200000040402020000, 0x800000000000100⟩,
  ⟨16, [1], 0x40401fe020000808000004000101, 0x8080001fc02010100003fc080202ffff, 0x8000000000001⟩,
  ⟨16, [4, 2, 0, 4, 2, 0, 1], 0x7fff803fc02020000007f808000000ff02, 0x7fbf8040000ff027f0080405fe040000, 0x800000000000100⟩,
  ⟨16, [0, 1], 0x3fc0202020000808080000000101, 0x80bf80400000101000000405fe04ffff, 0x8000000000001⟩,
  ⟨16, [4, 2, 0, 4, 2, 1], 0x7fff8040401fe0000007f800000400ff02, 0x7f80001fc02ff027f00bfc0802020000, 0x800000000000100⟩,
  ⟨15, [3, 2, 0, 4, 2, 0], 0x7f80000000400010101000040401fe0000, 0x3fc09fe0000027f80000080000ff00, 0x40200000000⟩,
  ⟨15, [4, 4], 0x7f80800000000ff0000003fc02020002, 0x1003fc01fe0400007f8100000000400ff, 0x40001fe020000⟩,
  ⟨15, [4, 2, 0, 3, 2], 0x7f8000800000001010100003fc02020000, 0x3fc01fe0400027f80000000004ff00, 0x40200000000⟩,
  ⟨15, [0, 4, 4], 0x7f80000040000ff00000040401fe0002, 0x1003fc09fe0000007f8100008000000ff, 0x40001fe020000⟩,
  ⟨16, [1, 0, 3, 2, 0, 1], 0x7f80800040001010000003fc01fe0000, 0x1003fc01fe0000027f81000000000ff00, 0x80000000000ff01⟩,
  ⟨16, [3, 2, 0, 3, 2], 0x7f8000000000000ff01000040402020002, 0x3fc09fe0400007f8000008000400ff, 0x3fc0400020000⟩,
  ⟨15, [4, 2, 1, 0, 3, 2], 0x7f8000800040000ff00000040402020000, 0x3fc01fe0000007f81000080004ff00, 0x40200000000⟩,
  ⟨15, [1, 0, 4, 4], 0x7f80000000001010100003fc01fe0002, 0x1003fc09fe0400027f8000000000000ff, 0x40001fe020000⟩,
  ⟨16, [0, 3, 2, 0, 1], 0x7f80800000000ff01000040401fe0000, 0x1003fc01fe0400007f80000080000ff00, 0x80000000000ff01⟩,
  ⟨16, [3, 2, 1, 0, 3, 2], 0x7f8000000040001010000003fc02020002, 0x3fc09fe0000027f8100000000400ff, 0x3fc0400020000⟩,
  ⟨16, [3, 2, 0, 1], 0x7f80000040000ff0100003fc02020000, 0x1003fc09fe0000007f80000000004ff00, 0x80000000000ff01⟩,
  ⟨16, [4, 4, 0, 4, 2, 1], 0x7f80008000000010100000040401fe0002, 0x3fc01fe0400027f8100008000000ff, 0x7f808000000000100⟩,
  ⟨17, [], 0x1000000000fe010080803fc01feff02, 0x800040000007f813fc09fe04ff00, 0x8000000000001⟩,
  ⟨18, [], 0x80004000000007f8040402020101, 0x10000000000000027f8000404020200ff, 0x8000000000001⟩,
  ⟨18, [4, 2, 1, 0, 2, 0, 1], 0x80804040202ff0201000000000000002, 0x80803fc01feff0200000000800040000, 0x800000000000100⟩,
  ⟨17, [4, 2, 1, 0, 2, 0, 1], 0x7f81003fc01feff0000000080004000000, 0x7f80404020201017f00800000000ffff, 0x7f80800000000ff01⟩,
  ⟨19, [], 0x400fe01007f803fc0202ff02, 0x10000800000000007f803fc080202ff00, 0x8000000000001⟩,
  ⟨19, [4, 2, 0, 4, 2, 0], 0x1008000000000000808040401fe0101, 0x40000027f8100405fe0400ff, 0x800000000000100⟩,
  ⟨19, [3, 2, 1, 0, 2, 0, 1], 0x7f810040401feff0200000000004000002, 0x7f803fc0202ff027f008000800000000, 0x800000000000100⟩,
  ⟨19, [4, 4, 0, 4, 2, 1, 0, 2, 0, 1, 0], 0x80803fc0202ff0001000080000000000, 0x808040401fe01010000000000004ffff, 0x7f80800000000ff01⟩,
  ⟨19, [0], 0x8000000fe01007f8040401feff02, 0x10000000040000007f8000405fe04ff00, 0x8000000000001⟩,
  ⟨19, [4, 2, 0, 4, 2], 0x100000040000000080803fc02020101, 0x800000000027f813fc08020200ff, 0x800000000000100⟩,
  ⟨19, [0, 3, 2, 1, 0, 2, 0, 1], 0x7f81003fc0202ff0200000080000000002, 0x7f8040401feff027f008000000040000, 0x800000000000100⟩,
  ⟨19, [4, 4, 1, 0, 4, 4, 2, 0, 1, 0], 0x808040401feff0001000000004000000, 0x80803fc020201010000000080000ffff, 0x4000002000000⟩,
  ⟨20, [], 0x1008000400fe010080804040202ff02, 0x7f81004040202ff00, 0x8000000000001⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 4, 4, 0, 1], 0x7f803fc01fe0101, 0x10000800040000027f803fc09fe0400ff, 0x5fe020000⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 2, 0, 1], 0x80803fc01feff0201000080004000002, 0x80804040202ff0200000000000000000, 0x800000000000100⟩,
  ⟨20, [1, 0, 4, 4, 2, 0, 1], 0x7f81004040202ff0000000000000000000, 0x7f803fc01fe01017f00800080004ffff, 0x4000002000000⟩,
  ⟨18, [1, 0, 4, 2, 0, 1], 0x7f81003fc01feff0001000000000000002, 0x7f804040202010100000000800040000, 0x402000000⟩,
  ⟨17, [1, 0, 4, 2, 0, 1], 0x80804040202ff0200000080004000000, 0x80803fc01feff027f00800000000ffff, 0x402000000⟩,
  ⟨18, [4, 2, 1, 0, 4, 0, 1], 0x800040000000080803fc01feff02, 0x10000000000000027f813fc09fe04ff00, 0x40200000000⟩,
  ⟨17, [4, 2, 1, 0, 4, 0, 1], 0x1000000000fe01007f8040402020101, 0x800040000007f8000404020200ff, 0x3fc0400020000⟩,
  ⟨19, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 0x80803fc0202ff0000000000004000002, 0x808040401fe01017f008000800000000, 0x40200000000⟩,
  ⟨19, [1, 0, 4, 2, 0, 1], 0x7f810040401feff0201000080000000000, 0x7f803fc0202ff020000000000004ffff, 0x402000000⟩,
  ⟨19, [3, 2, 1, 0, 4, 0, 1], 0x10080000000000007f803fc0202ff02, 0x40000027f803fc080202ff00, 0x40200000000⟩,
  ⟨19, [0, 4, 4, 1, 0, 3, 0, 1, 0], 0x400fe0100808040401fe0101, 0x10000800000000007f8100405fe0400ff, 0x80000000000ff01⟩,
  ⟨19, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x808040401feff0000000080000000002, 0x80803fc020201017f008000000040000, 0x40200000000⟩,
  ⟨19, [1, 0, 4, 2, 0, 1, 0], 0x7f81003fc0202ff0201000000004000000, 0x7f8040401feff020000000080000ffff, 0x402000000⟩,
  ⟨19, [0, 3, 2, 1, 0, 4, 0, 1], 0x10000004000000007f8040401feff02, 0x800000000027f8000405fe04ff00, 0x40200000000⟩,
  ⟨19, [4, 4, 1, 0, 3, 0, 1, 0], 0x8000000fe010080803fc02020101, 0x10000000040000007f813fc08020200ff, 0x80000000000ff01⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x7f81004040202ff0001000080004000002, 0x7f803fc01fe010100000000000000000, 0x7f808000000000100⟩,
  ⟨20, [1, 0, 4, 2, 0, 1], 0x80803fc01feff0200000000000000000, 0x80804040202ff027f00800080004ffff, 0x402000000⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 4, 0, 1], 0x80804040202ff02, 0x10000800040000027f81004040202ff00, 0x40200000000⟩,
  ⟨20, [1, 0, 3, 0, 1], 0x1008000400fe01007f803fc01fe0101, 0x7f803fc09fe0400ff, 0x80000000000ff01⟩,
  ⟨17, [], 0x1000000000fe010080803fc01feff02, 0x800040000007f813fc09fe04ff00, 0x8000000000001⟩,
  ⟨18, [], 0x80004000000007f8040402020101, 0x10000000000000027f8000404020200ff, 0x8000000000001⟩,
  ⟨19, [], 0x400fe01007f803fc0202ff02, 0x10000800000000007f803fc080202ff00, 0x8000000000001⟩,
  ⟨19, [4, 2, 0, 4, 2, 0], 0x1008000000000000808040401fe0101, 0x40000027f8100405fe0400ff, 0x800000000000100⟩,
  ⟨18, [4, 2, 1, 0, 2, 0, 1], 0x80804040202ff0201000000000000002, 0x80803fc01feff0200000000800040000, 0x800000000000100⟩,
  ⟨17, [4, 2, 1, 0, 2, 0, 1], 0x7f81003fc01feff0000000080004000000, 0x7f80404020201017f00800000000ffff, 0x7f80800000000ff01⟩,
  ⟨19, [3, 2, 1, 0, 2, 0, 1], 0x7f810040401feff0200000000004000002, 0x7f803fc0202ff027f008000800000000, 0x800000000000100⟩,
  ⟨19, [4, 4, 0, 4, 2, 1, 0, 2, 0, 1, 0], 0x80803fc0202ff0001000080000000000, 0x808040401fe01010000000000004ffff, 0x7f80800000000ff01⟩,
  ⟨19, [0], 0x8000000fe01007f8040401feff02, 0x10000000040000007f8000405fe04ff00, 0x8000000000001⟩,
  ⟨19, [4, 2, 0, 4, 2], 0x100000040000000080803fc02020101, 0x800000000027f813fc08020200ff, 0x800000000000100⟩,
  ⟨20, [], 0x1008000400fe010080804040202ff02, 0x7f81004040202ff00, 0x8000000000001⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 4, 4, 0, 1], 0x7f803fc01fe0101, 0x10000800040000027f803fc09fe0400ff, 0x5fe020000⟩,
  ⟨19, [0, 3, 2, 1, 0, 2, 0, 1], 0x7f81003fc0202ff0200000080000000002, 0x7f8040401feff027f008000000040000, 0x800000000000100⟩,
  ⟨19, [4, 4, 1, 0, 4, 4, 2, 0, 1, 0], 0x808040401feff0001000000004000000, 0x80803fc020201010000000080000ffff, 0x4000002000000⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 2, 0, 1], 0x80803fc01feff0201000080004000002, 0x80804040202ff0200000000000000000, 0x800000000000100⟩,
  ⟨20, [1, 0, 4, 4, 2, 0, 1], 0x7f81004040202ff0000000000000000000, 0x7f803fc01fe01017f00800080004ffff, 0x4000002000000⟩,
  ⟨18, [1, 0, 4, 2, 0, 1], 0x7f81003fc01feff0001000000000000002, 0x7f804040202010100000000800040000, 0x402000000⟩,
  ⟨17, [1, 0, 4, 2, 0, 1], 0x80804040202ff0200000080004000000, 0x80803fc01feff027f00800000000ffff, 0x402000000⟩,
  ⟨19, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 0x80803fc0202ff0000000000004000002, 0x808040401fe01017f008000800000000, 0x40200000000⟩,
  ⟨19, [1, 0, 4, 2, 0, 1], 0x7f810040401feff0201000080000000000, 0x7f803fc0202ff020000000000004ffff, 0x402000000⟩,
  ⟨18, [4, 2, 1, 0, 4, 0, 1], 0x800040000000080803fc01feff02, 0x10000000000000027f813fc09fe04ff00, 0x40200000000⟩,
  ⟨17, [4, 2, 1, 0, 4, 0, 1], 0x1000000000fe01007f8040402020101, 0x800040000007f8000404020200ff, 0x3fc0400020000⟩,
  ⟨19, [3, 2, 1, 0, 4, 0, 1], 0x10080000000000007f803fc0202ff02, 0x40000027f803fc080202ff00, 0x40200000000⟩,
  ⟨19, [0, 4, 4, 1, 0, 3, 0, 1, 0], 0x400fe0100808040401fe0101, 0x10000800000000007f8100405fe0400ff, 0x80000000000ff01⟩,
  ⟨19, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x808040401feff0000000080000000002, 0x80803fc020201017f008000000040000, 0x40200000000⟩,
  ⟨19, [1, 0, 4, 2, 0, 1, 0], 0x7f81003fc0202ff0201000000004000000, 0x7f8040401feff020000000080000ffff, 0x402000000⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x7f81004040202ff0001000080004000002, 0x7f803fc01fe010100000000000000000, 0x7f808000000000100⟩,
  ⟨20, [1, 0, 4, 2, 0, 1], 0x80803fc01feff0200000000000000000, 0x80804040202ff027f00800080004ffff, 0x402000000⟩,
  ⟨19, [0, 3, 2, 1, 0, 4, 0, 1], 0x10000004000000007f8040401feff02, 0x800000000027f8000405fe04ff00, 0x40200000000⟩,
  ⟨19, [4, 4, 1, 0, 3, 0, 1, 0], 0x8000000fe010080803fc02020101, 0x10000000040000007f813fc08020200ff, 0x80000000000ff01⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 4, 0, 1], 0x80804040202ff02, 0x10000800040000027f81004040202ff00, 0x40200000000⟩,
  ⟨20, [1, 0, 3, 0, 1], 0x1008000400fe01007f803fc01fe0101, 0x7f803fc09fe0400ff, 0x80000000000ff01⟩,
  ⟨21, [], 0x7f81004040000fe01007f8040400000000, 0x1000000001fe01017f0080009fe04ff00, 0x8000000000001⟩,
  ⟨21, [4, 4, 0, 3, 2, 1, 0, 4, 4, 0, 1, 0], 0x80803fc040000000080803fc04000002, 0x8000202ff02000000000020200ff, 0x5fe020000⟩,
  ⟨21, [4, 4, 2, 0, 4, 4, 1, 0, 4, 4, 2, 0, 1, 0], 0x1008000202ff020000008000202ff02, 0x7f80404000000007f810040400040000, 0x4000002000000⟩,
  ⟨21, [2, 0, 4, 2, 1, 0, 2, 0, 1, 0], 0x1feff0001000000001fe0101, 0x80803fc040000027f803fc080000ffff, 0x7f80800000000ff01⟩,
  ⟨21, [3, 2, 0, 4, 4, 1, 0, 4, 4, 0, 1, 0], 0x80001feff0201000080001feff02, 0x8080404040000007f800040400000000, 0x5fe020000⟩,
  ⟨21, [4, 2, 0, 4, 2, 0], 0x1000000202ff0000000000002020101, 0x7f803fc000000027f813fc080004ffff, 0x800000000000100⟩,
  ⟨21, [3, 0, 3, 2, 1, 0, 4, 4, 2, 0, 1, 0], 0x80804040400fe0100808040404000000, 0x20201010000000080202ff00, 0x3fc0600000000⟩,
  ⟨21, [4, 1, 0, 2, 0, 1], 0x7f81003fc00000000007f803fc00000002, 0x1000080001feff027f0080001fe0400ff, 0x7f80800000000ff01⟩,
  ⟨22, [], 0x80803fc0000fe010080803fc00000000, 0x80001fe0101000000001fe04ff00, 0x8000000000001⟩,
  ⟨23, [], 0x7f810040404000000007f8040404000002, 0x100000000202ff027f0080008020200ff, 0x8000000000001⟩,
  ⟨22, [3, 1, 0, 3, 1], 0x202ff020100000000202ff02, 0x80803fc000000007f803fc0800040000, 0x3fc0600000000⟩,
  ⟨23, [2, 0, 3, 2, 1, 0, 2, 0, 1, 0], 0x10080001feff0000000080001fe0101, 0x7f80404040000027f81004040000ffff, 0x7f80800000000ff01⟩,
  ⟨22, [4, 2, 0, 4, 2, 0], 0x10000001feff0200000000001feff02, 0x7f803fc040000007f813fc0800000000, 0x800000000000100⟩,
  ⟨23, [4, 2, 0, 4, 2, 0], 0x8000202ff0001000080002020101, 0x8080404000000027f80004040004ffff, 0x800000000000100⟩,
  ⟨23, [4, 0, 4, 4, 1, 0, 2, 0, 1, 0], 0x7f81003fc0400fe01007f803fc04000000, 0x10000800020201017f00800000202ff00, 0x800000000000100⟩,
  ⟨22, [2, 0, 4, 4, 1, 0, 4], 0x80804040000000000808040400000002, 0x1feff02000000009fe0400ff, 0x7f80800000000ff01⟩,
  ⟨21, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1, 0], 0x1feff000000008000202ff02, 0x80803fc040000027f810040400040000, 0x7f808000000000100⟩,
  ⟨21, [1, 0, 4, 2, 0, 1], 0x1008000202ff0201000000001fe0101, 0x7f80404000000007f803fc080000ffff, 0x402000000⟩,
  ⟨21, [4, 4, 2, 0, 4, 4, 1, 0, 3, 0, 1, 0], 0x80803fc04000000007f8040400000000, 0x8000202ff027f0080009fe04ff00, 0x80000000000ff01⟩,
  ⟨21, [2, 0, 4, 2, 1, 0, 4, 0, 1, 0], 0x7f81004040000fe010080803fc04000002, 0x1000000001fe0101000000000020200ff, 0x3fc0400020000⟩,
  ⟨21, [3, 2, 0, 4, 4, 1, 0, 3, 2, 0, 1, 0], 0x7f81003fc0000000000808040404000000, 0x1000080001feff020000000080202ff00, 0x7f808000000000100⟩,
  ⟨21, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 0x80804040400fe01007f803fc00000002, 0x20201017f0080001fe0400ff, 0x40200000000⟩,
  ⟨21, [4, 1, 0, 4, 0, 1], 0x1000000202ff0001000080001feff02, 0x7f803fc000000027f800040400000000, 0x3fc0400020000⟩,
  ⟨21, [3, 0, 3, 2, 1, 0, 3, 0, 1, 0], 0x80001feff0200000000002020101, 0x8080404040000007f813fc080004ffff, 0x80000000000000001⟩,
  ⟨23, [1, 0, 4, 2, 0, 1], 0x10080001feff000100000000202ff02, 0x7f80404040000027f803fc0800040000, 0x402000000⟩,
  ⟨22, [1, 0, 4, 2, 0, 1], 0x202ff0200000080001fe0101, 0x80803fc000000007f81004040000ffff, 0x402000000⟩,
  ⟨22, [3, 1, 0, 4, 4, 2, 1], 0x7f8100404040000000080803fc00000000, 0x100000000202ff02000000001fe04ff00, 0x80000000000ff01⟩,
  ⟨23, [4, 4, 2, 1, 0, 3, 0, 1], 0x80803fc0000fe01007f8040404000002, 0x80001fe01017f0080008020200ff, 0x7f808000000000100⟩,
  ⟨22, [0, 4, 4, 1, 0], 0x808040400000000007f803fc04000000, 0x1feff027f00800000202ff00, 0x8000000010000⟩,
  ⟨23, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 0x7f81003fc0400fe0100808040400000002, 0x1000080002020101000000009fe0400ff, 0x40200000000⟩,
  ⟨22, [2, 0, 4, 4, 1, 0, 2], 0x8000202ff0000000000001feff02, 0x8080404000000027f813fc0800000000, 0x40001fe020000⟩,
  ⟨23, [4, 0, 4, 4, 1, 0, 4, 0, 1, 0], 0x10000001feff0201000080002020101, 0x7f803fc040000007f80004040004ffff, 0x40200000000⟩,
  ⟨17, [], 0x1000000000fe010080803fc01feff02, 0x800040000007f813fc09fe04ff00, 0x8000000000001⟩,
  ⟨18, [], 0x80004000000007f8040402020101, 0x10000000000000027f8000404020200ff, 0x8000000000001⟩,
  ⟨19, [], 0x400fe01007f803fc0202ff02, 0x10000800000000007f803fc080202ff00, 0x8000000000001⟩,
  ⟨19, [4, 2, 0, 4, 2, 0], 0x1008000000000000808040401fe0101, 0x40000027f8100405fe0400ff, 0x800000000000100⟩,
  ⟨19, [0], 0x8000000fe01007f8040401feff02, 0x10000000040000007f8000405fe04ff00, 0x8000000000001⟩,
  ⟨19, [4, 2, 0, 4, 2], 0x100000040000000080803fc02020101, 0x800000000027f813fc08020200ff, 0x800000000000100⟩,
  ⟨20, [], 0x1008000400fe010080804040202ff02, 0x7f81004040202ff00, 0x8000000000001⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 4, 4, 0, 1], 0x7f803fc01fe0101, 0x10000800040000027f803fc09fe0400ff, 0x5fe020000⟩,
  ⟨18, [4, 2, 1, 0, 2, 0, 1], 0x80804040202ff0201000000000000002, 0x80803fc01feff0200000000800040000, 0x800000000000100⟩,
  ⟨17, [4, 2, 1, 0, 2, 0, 1], 0x7f81003fc01feff0000000080004000000, 0x7f80404020201017f00800000000ffff, 0x7f80800000000ff01⟩,
  ⟨19, [3, 2, 1, 0, 2, 0, 1], 0x7f810040401feff0200000000004000002, 0x7f803fc0202ff027f008000800000000, 0x800000000000100⟩,
  ⟨19, [4, 4, 0, 4, 2, 1, 0, 2, 0, 1, 0], 0x80803fc0202ff0001000080000000000, 0x808040401fe01010000000000004ffff, 0x7f80800000000ff01⟩,
  ⟨19, [0, 3, 2, 1, 0, 2, 0, 1], 0x7f81003fc0202ff0200000080000000002, 0x7f8040401feff027f008000000040000, 0x800000000000100⟩,
  ⟨19, [4, 4, 1, 0, 4, 4, 2, 0, 1, 0], 0x808040401feff0001000000004000000, 0x80803fc020201010000000080000ffff, 0x4000002000000⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 2, 0, 1], 0x80803fc01feff0201000080004000002, 0x80804040202ff0200000000000000000, 0x800000000000100⟩,
  ⟨20, [1, 0, 4, 4, 2, 0, 1], 0x7f81004040202ff0000000000000000000, 0x7f803fc01fe01017f00800080004ffff, 0x4000002000000⟩,
  ⟨18, [1, 0, 4, 2, 0, 1], 0x7f81003fc01feff0001000000000000002, 0x7f804040202010100000000800040000, 0x402000000⟩,
  ⟨17, [1, 0, 4, 2, 0, 1], 0x80804040202ff0200000080004000000, 0x80803fc01feff027f00800000000ffff, 0x402000000⟩,
  ⟨19, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1, 0], 0x80803fc0202ff0000000000004000002, 0x808040401fe01017f008000800000000, 0x40200000000⟩,
  ⟨19, [1, 0, 4, 2, 0, 1], 0x7f810040401feff0201000080000000000, 0x7f803fc0202ff020000000000004ffff, 0x402000000⟩,
  ⟨19, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x808040401feff0000000080000000002, 0x80803fc020201017f008000000040000, 0x40200000000⟩,
  ⟨19, [1, 0, 4, 2, 0, 1, 0], 0x7f81003fc0202ff0201000000004000000, 0x7f8040401feff020000000080000ffff, 0x402000000⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x7f81004040202ff0001000080004000002, 0x7f803fc01fe010100000000000000000, 0x7f808000000000100⟩,
  ⟨20, [1, 0, 4, 2, 0, 1], 0x80803fc01feff0200000000000000000, 0x80804040202ff027f00800080004ffff, 0x402000000⟩,
  ⟨18, [4, 2, 1, 0, 4, 0, 1], 0x800040000000080803fc01feff02, 0x10000000000000027f813fc09fe04ff00, 0x40200000000⟩,
  ⟨17, [4, 2, 1, 0, 4, 0, 1], 0x1000000000fe01007f8040402020101, 0x800040000007f8000404020200ff, 0x3fc0400020000⟩,
  ⟨19, [3, 2, 1, 0, 4, 0, 1], 0x10080000000000007f803fc0202ff02, 0x40000027f803fc080202ff00, 0x40200000000⟩,
  ⟨19, [0, 4, 4, 1, 0, 3, 0, 1, 0], 0x400fe0100808040401fe0101, 0x10000800000000007f8100405fe0400ff, 0x80000000000ff01⟩,
  ⟨19, [0, 3, 2, 1, 0, 4, 0, 1], 0x10000004000000007f8040401feff02, 0x800000000027f8000405fe04ff00, 0x40200000000⟩,
  ⟨19, [4, 4, 1, 0, 3, 0, 1, 0], 0x8000000fe010080803fc02020101, 0x10000000040000007f813fc08020200ff, 0x80000000000ff01⟩,
  ⟨20, [4, 4, 0, 3, 2, 1, 0, 4, 0, 1], 0x80804040202ff02, 0x10000800040000027f81004040202ff00, 0x40200000000⟩,
  ⟨20, [1, 0, 3, 0, 1], 0x1008000400fe01007f803fc01fe0101, 0x7f803fc09fe0400ff, 0x80000000000ff01⟩,
  ⟨21, [0], 0x7f81000000202fe01007f8000002020000, 0x100003fc000001017f00bfc080004ff00, 0x8000000000001⟩,
  ⟨21, [3, 2, 0, 4, 4, 1, 0, 4, 4, 0, 1], 0x808080001fe000000808080001fe0002, 0x4040400ff02000000404000000ff, 0x5fe020000⟩,
  ⟨21, [4, 4, 0, 4, 4, 2, 1, 0, 4, 4, 2, 0, 1], 0x1004040400ff020000004040400ff02, 0x7f80000020200007f810000802020000, 0x4000002000000⟩,
  ⟨21, [4, 2, 0, 2, 1, 0, 2, 0, 1], 0x3fc0000ff000100003fc00000101, 0x808080001fe00027f8000001fe04ffff, 0x7f80800000000ff01⟩,
  ⟨22, [0], 0x808000001fefe0100808000001fe0000, 0x3fc0400010100003fc080000ff00, 0x8000000000001⟩,
  ⟨23, [0], 0x7f810080002020000007f8080002020002, 0x100004040000ff027f0080404000400ff, 0x8000000000001⟩,
  ⟨22, [0, 3, 1, 0, 3, 1], 0x4040000ff020100004040000ff02, 0x808000001fe00007f8000009fe040000, 0x3fc0600000000⟩,
  ⟨23, [3, 2, 0, 2, 1, 0, 2, 0, 1], 0x1003fc0400ff000000003fc04000101, 0x7f80800020200027f81000000202ffff, 0x7f80800000000ff01⟩,
  ⟨21, [4, 4, 0, 3, 2, 1, 0, 4, 4, 0, 1], 0x3fc0400ff020100003fc0400ff02, 0x8080800020200007f800000002020000, 0x5fe020000⟩,
  ⟨21, [4, 2, 0, 4, 2], 0x1004040000ff0000000040400000101, 0x7f8000001fe00027f8100009fe04ffff, 0x800000000000100⟩,
  ⟨21, [3, 2, 0, 3, 1, 0, 4, 4, 2, 0, 1], 0x80808000202fe0100808080002020000, 0x404000001010000004040004ff00, 0x3fc0600000000⟩,
  ⟨21, [0, 4, 1, 0, 2, 0, 1], 0x7f810000001fe0000007f8000001fe0002, 0x100003fc0400ff027f00bfc08000000ff, 0x7f80800000000ff01⟩,
  ⟨22, [4, 2, 0, 4, 2], 0x1003fc0000ff020000003fc0000ff02, 0x7f8080001fe00007f8100001fe040000, 0x800000000000100⟩,
  ⟨23, [4, 2, 0, 4, 2], 0x4040400ff0001000040404000101, 0x8080000020200027f80000080202ffff, 0x800000000000100⟩,
  ⟨23, [4, 4, 0, 4, 1, 0, 2, 0, 1], 0x7f810080001fefe01007f8080001fe0000, 0x10000404040001017f00804040000ff00, 0x800000000000100⟩,
  ⟨22, [4, 4, 0, 2, 1, 0, 4, 1], 0x80800000202000000808000002020002, 0x3fc0000ff0200003fc08000400ff, 0x7f80800000000ff01⟩,
  ⟨21, [3, 2, 0, 4, 4, 1, 0, 3, 2, 0, 1], 0x3fc0000ff000000004040400ff02, 0x808080001fe00027f810000802020000, 0x7f808000000000100⟩,
  ⟨21, [1, 0, 4, 2, 0, 1, 0], 0x1004040400ff020100003fc00000101, 0x7f80000020200007f8000001fe04ffff, 0x402000000⟩,
  ⟨21, [4, 4, 0, 4, 4, 2, 1, 0, 3, 0, 1], 0x808080001fe0000007f8000002020000, 0x4040400ff027f00bfc080004ff00, 0x80000000000ff01⟩,
  ⟨21, [4, 2, 0, 2, 1, 0, 4, 0, 1], 0x7f81000000202fe0100808080001fe0002, 0x100003fc00000101000000404000000ff, 0x3fc0400020000⟩,
  ⟨23, [1, 0, 4, 2, 0, 1, 0], 0x1003fc0400ff000100004040000ff02, 0x7f80800020200027f8000009fe040000, 0x402000000⟩,
  ⟨22, [1, 0, 4, 2, 0, 1, 0], 0x4040000ff020000003fc04000101, 0x808000001fe00007f81000000202ffff, 0x402000000⟩,
  ⟨22, [3, 2, 0, 4, 1, 0, 2, 1], 0x7f81008000202000000808000001fe0000, 0x100004040000ff0200003fc080000ff00, 0x40200000000⟩,
  ⟨23, [3, 2, 0, 2, 1, 0, 4, 0, 1], 0x808000001fefe01007f8080002020002, 0x3fc040001017f0080404000400ff, 0x3fc0400020000⟩,
  ⟨21, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x7f810000001fe000000808080002020000, 0x100003fc0400ff020000004040004ff00, 0x7f808000000000100⟩,
  ⟨21, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x80808000202fe01007f8000001fe0002, 0x404000001017f00bfc08000000ff, 0x40200000000⟩,
  ⟨21, [0, 4, 1, 0, 4, 0, 1], 0x1004040000ff000100003fc0400ff02, 0x7f8000001fe00027f800000002020000, 0x3fc0400020000⟩,
  ⟨21, [3, 2, 0, 3, 1, 0, 3, 0, 1], 0x3fc0400ff0200000040400000101, 0x8080800020200007f8100009fe04ffff, 0x80000000000000001⟩,
  ⟨22, [4, 4, 1, 0], 0x808000002020000007f8080001fe0000, 0x3fc0000ff027f00804040000ff00, 0x8000000010000⟩,
  ⟨23, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x7f810080001fefe0100808000002020002, 0x100004040400010100003fc08000400ff, 0x40200000000⟩,
  ⟨22, [4, 4, 0, 2, 1, 0, 2, 1], 0x4040400ff000000003fc0000ff02, 0x8080000020200027f8100001fe040000, 0x40001fe020000⟩,
  ⟨23, [4, 4, 0, 4, 1, 0, 4, 0, 1], 0x1003fc0000ff0201000040404000101, 0x7f8080001fe00007f80000080202ffff, 0x40200000000⟩,
  ⟨21, [0], 0x7f81000000202fe01007f8000002020000, 0x100003fc000001017f00bfc080004ff00, 0x8000000000001⟩,
  ⟨21, [3, 2, 0, 4, 4, 1, 0, 4, 4, 0, 1], 0x808080001fe000000808080001fe0002, 0x4040400ff02000000404000000ff, 0x5fe020000⟩,
  ⟨22, [0], 0x808000001fefe0100808000001fe0000, 0x3fc0400010100003fc080000ff00, 0x8000000000001⟩,
  ⟨23, [0], 0x7f810080002020000007f8080002020002, 0x100004040000ff027f0080404000400ff, 0x8000000000001⟩,
  ⟨21, [4, 4, 0, 4, 4, 2, 1, 0, 4, 4, 2, 0, 1], 0x1004040400ff020000004040400ff02, 0x7f80000020200007f810000802020000, 0x4000002000000⟩,
  ⟨21, [4, 2, 0, 2, 1, 0, 2, 0, 1], 0x3fc0000ff000100003fc00000101, 0x808080001fe00027f8000001fe04ffff, 0x7f80800000000ff01⟩,
  ⟨22, [0, 3, 1, 0, 3, 1], 0x4040000ff020100004040000ff02, 0x808000001fe00007f8000009fe040000, 0x3fc0600000000⟩,
  ⟨23, [3, 2, 0, 2, 1, 0, 2, 0, 1], 0x1003fc0400ff000000003fc04000101, 0x7f80800020200027f81000000202ffff, 0x7f80800000000ff01⟩,
  ⟨21, [4, 4, 0, 3, 2, 1, 0, 4, 4, 0, 1], 0x3fc0400ff020100003fc0400ff02, 0x8080800020200007f800000002020000, 0x5fe020000⟩,
  ⟨21, [4, 2, 0, 4, 2], 0x1004040000ff0000000040400000101, 0x7f8000001fe00027f8100009fe04ffff, 0x800000000000100⟩,
  ⟨22, [4, 2, 0, 4, 2], 0x1003fc0000ff020000003fc0000ff02, 0x7f8080001fe00007f8100001fe040000, 0x800000000000100⟩,
  ⟨23, [4, 2, 0, 4, 2], 0x4040400ff0001000040404000101, 0x8080000020200027f80000080202ffff, 0x800000000000100⟩,
  ⟨21, [3, 2, 0, 3, 1, 0, 4, 4, 2, 0, 1], 0x80808000202fe0100808080002020000, 0x404000001010000004040004ff00, 0x3fc0600000000⟩,
  ⟨21, [0, 4, 1, 0, 2, 0, 1], 0x7f810000001fe0000007f8000001fe0002, 0x100003fc0400ff027f00bfc08000000ff, 0x7f80800000000ff01⟩,
  ⟨23, [4, 4, 0, 4, 1, 0, 2, 0, 1], 0x7f810080001fefe01007f8080001fe0000, 0x10000404040001017f00804040000ff00, 0x800000000000100⟩,
  ⟨22, [4, 4, 0, 2, 1, 0, 4, 1], 0x80800000202000000808000002020002, 0x3fc0000ff0200003fc08000400ff, 0x7f80800000000ff01⟩,
  ⟨21, [3, 2, 0, 4, 4, 1, 0, 3, 2, 0, 1], 0x3fc0000ff000000004040400ff02, 0x808080001fe00027f810000802020000, 0x7f808000000000100⟩,
  ⟨21, [1, 0, 4, 2, 0, 1, 0], 0x1004040400ff020100003fc00000101, 0x7f80000020200007f8000001fe04ffff, 0x402000000⟩,
  ⟨23, [1, 0, 4, 2, 0, 1, 0], 0x1003fc0400ff000100004040000ff02, 0x7f80800020200027f8000009fe040000, 0x402000000⟩,
  ⟨22, [1, 0, 4, 2, 0, 1, 0], 0x4040000ff020000003fc04000101, 0x808000001fe00007f81000000202ffff, 0x402000000⟩,
  ⟨21, [4, 4, 0, 4, 4, 2, 1, 0, 3, 0, 1], 0x808080001fe0000007f8000002020000, 0x4040400ff027f00bfc080004ff00, 0x80000000000ff01⟩,
  ⟨21, [4, 2, 0, 2, 1, 0, 4, 0, 1], 0x7f81000000202fe0100808080001fe0002, 0x100003fc00000101000000404000000ff, 0x3fc0400020000⟩,
  ⟨22, [3, 2, 0, 4, 1, 0, 2, 1], 0x7f81008000202000000808000001fe0000, 0x100004040000ff0200003fc080000ff00, 0x40200000000⟩,
  ⟨23, [3, 2, 0, 2, 1, 0, 4, 0, 1], 0x808000001fefe01007f8080002020002, 0x3fc040001017f0080404000400ff, 0x3fc0400020000⟩,
  ⟨21, [4, 4, 0, 3, 2, 1, 0, 3, 2, 0, 1], 0x7f810000001fe000000808080002020000, 0x100003fc0400ff020000004040004ff00, 0x7f808000000000100⟩,
  ⟨21, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x80808000202fe01007f8000001fe0002, 0x404000001017f00bfc08000000ff, 0x40200000000⟩,
  ⟨22, [4, 4, 1, 0], 0x808000002020000007f8080001fe0000, 0x3fc0000ff027f00804040000ff00, 0x8000000010000⟩,
  ⟨23, [4, 2, 0, 4, 2, 1, 0, 4, 2, 0, 1], 0x7f810080001fefe0100808000002020002, 0x100004040400010100003fc08000400ff, 0x40200000000⟩,
  ⟨21, [0, 4, 1, 0, 4, 0, 1], 0x1004040000ff000100003fc0400ff02, 0x7f8000001fe00027f800000002020000, 0x3fc0400020000⟩,
  ⟨21, [3, 2, 0, 3, 1, 0, 3, 0, 1], 0x3fc0400ff0200000040400000101, 0x8080800020200007f8100009fe04ffff, 0x80000000000000001⟩,
  ⟨22, [4, 4, 0, 2, 1, 0, 2, 1], 0x4040400ff000000003fc0000ff02, 0x8080000020200027f8100001fe040000, 0x40001fe020000⟩,
  ⟨23, [4, 4, 0, 4, 1, 0, 4, 0, 1], 0x1003fc0000ff0201000040404000101, 0x7f8080001fe00007f80000080202ffff, 0x40200000000⟩
]

private def cutWords : Array Nat := #[
  0x201000166e0e4e062d0e0d052b0d0b03270b0700a4088400620842002108010,
  0x391019102810081017100610351015102410041033101310221002103110111,
  0x61204120602040203f101f102e100e103d101d102c100c103b101b102a100a1,
  0x7a205a206920492068204820572076205620452064204420732053207220522,
  0x2430043003301230113020307f205f207e205e206d204d206c204c207b205b2,
  0x2c300c302b300b303a301a30393019302830083027300730363016303530153,
  0x9540b44094408340a2408240a1408140a04080402f300f303e301e303d301d3,
  0xbd409d40bc409c40ab408b40aa408a40a9408940a84088409740b6409640b54,
  0x275007503650165005501450335013502250025011502050bf409f40be409e4,
  0x2f500f503e501e502d500d503c501c503b501b502a500a50395019502850085,
  0x696049606860486067604760466075605560546073605360526061604160606,
  0x31701170207000706f604f606e604e607d605d607c605c607b605b607a605a6,
  0x397019702870087037701770267006702570057034701470237003703270127,
  0xe280c280e180c1803f701f702e700e702d700d703c701c702b700b703a701a7,
  0xfc80dc80fb80db80fa80da80f980d980e680c680e580c580e480c480e380c38,
  0x359015902490049033901390229002903190119020900090fe80de80fd80dd8,
  0x2d900d903c901c902b900b903a901a902990099038901890379017902690069,
  0x65a045a064a044a073a053a072a052a061a041a060a040a02f900f903e901e9,
  0x7da05da07ca05ca06ba04ba06aa04aa079a059a078a058a077a057a076a056a,
  0x35b015b024b004b023b003b032b012b031b011b020b000b06fa04fa06ea04ea,
  0x2db00db03cb01cb03bb01bb02ab00ab029b009b038b018b027b007b036b016b,
  0xb5c095c0b4c094c0a3c083c0a2c082c0a1c081c0a0c080c03fb01fb02eb00eb,
  0xadc08dc0acc08cc0bbc09bc0bac09ac0b9c099c0b8c098c0b7c097c0b6c096c,
  0x25d005d034d014d033d013d022d002d031d011d020d000d0afc08fc0aec08ec,
  0x3dd01dd02cd00cd02bd00bd03ad01ad029d009d038d018d027d007d036d016d,
  0x75e055e074e054e073e053e072e052e061e041e060e040e03fd01fd02ed00ed,
  0x6de04de06ce04ce06be04be06ae04ae079e059e078e058e067e047e066e046e,
  0x7fe05fe07ee05ee
]

private def finalBasePencil : Pencil_B1 := ⟨0xdb3b9904883466cc0f3b38a3022847bd14e7e95f18f8d6d5e36d8a22f99d59ece6f, 0x5fd738d68b75ce60913fd0fe14a59a8027232e34bf07bf6887b45838fd29b91c1e41, [], #[0x7ee40167da68057af30067271009721c013700d012694181c661f804653b01559dd80a596201f4dec00c4dd481148e6003459e818304301b2ef880b2e8600729a1814238200120198101db500f1b7f80018f3019150801714ca8020f2a81d0f1300e09d301a037a81e0319008002300d]⟩

private def finalPencils : Array Pencil_B1 := #[
  ⟨0x1ab6b3b8cd01494c77e44b5a91071c8b4c7206b92e11f62daa663c5176e16c46ca94, 0x13117654d7de157d406d3c9a96b167a2d7f3e16cc4a9c07ede28460231ca46afd9f, [(13762, 0x20000)], #[0x76ab81d620c81e5d8b0175cda80756d9814566580c5604803556800e49c280d47b1004400d8113edf00b3ba00163ad480538a8813352480a328700631d881831d300931ca8191e7781b1e1b8121ae10021ae10011ae100012c380f0f280150e950080dd781a0b9b81001d801c]⟩,
  ⟨0x131a947a1fdb43fc86c2494508ba7a3f11101f8d4594b2a000365cc2285db786cb27, 0x2b482794d60e2d0e8453632c644b761bee31578fbddd8cadb2e62219cca8c5607057, [(9671, 0x20000)], #[0x7c5080a7b248097a5281975ab8176c748066aa30106a2a01561ec81860b18145dd00114dee01346cd0034353007434b80c418581d415201b3fd98053a6501239de804385a80b252c008207681c202180f1ec201a1a85816150480d12e380212e380112e3800124001e0ef500e]⟩,
  ⟨0x6a48316d561e888f7781b38c9cf352535d47b03ded5ef1273626550ad43410ecd490, 0xf9322c916d74b20153d30be01833c90390872a9decff78ccd3602204db985141f26, [(70, 0x20000)], #[0x7c348187a5a80a790a0127867016776000d74e30146ec481d6b388176a1500965df811609c8045a2980754b280b490f81541c001e3c71013376e0033075808280080f263481a213a00e1de900c171281c15e48190af7805071001b013b8060093010002300200230010023000]⟩,
  ⟨0x54a6b967c6fa6db6e1633b81fcc3eec2064acc1162931fed035478bb0501df764c57, 0x46ea3d364865ac7084f678e640c6f4dbbc134c1f8c19bf6792f39afba2dc6090d373, [(707, 0x20000)], #[0x7f1501e7b0c809762e8166ff70036e8c0186e2701367ef01a5c5080d5ad381c5a01819587c808569701453fd8154a7c81d492800c451f81b3c1d80b36c180431688172eea00a1e818111da480e1a2e007197800f18588050a0480609ab81003f9812016180201618010161800]⟩,
  ⟨0x565a2c2f8ba5847c0788e3840cc1f899a060a314219d33c6a192e6294fd49e861989, 0x3917be3351de44cdc70573eac87f645b4165771e3d0499491895aa2340cc0e68e79a, [(15006, 0x1)], #[0x76df816724400f71840036b9081e695281263f700c5a91002572980152a200b515f01b4e7400047a10143faf0183d7d0073a2680e38cb01d38a28093820819358d013339801126e100d1d4f0061d4f0051d4f0041cae80a1c6001c1c5f817180881012ac008081601503ba01a]⟩,
  ⟨0x1d13283994052416c3480807255dd680a6162532ab80962a8980be23c6643542506f, 0x111928c995688980610751094c4900b71b40ab805519590f0db3e6f289d9b5488b35, [(3075, 0x1)], #[0x746480c728f80871b10106f2d0176c428196090816606b80e5ebd81d5c00003581100a4ff90124cd801449c780f3957001371081a34cf81332e98182e3101c299401122e080b21a101b1d8481e1ba100213e081512d280d0a6a807060180606018050601804036d00902d2000]⟩,
  ⟨0x771139dcdec14deda21db108d5476e0e390dbe9ef05ce4c94de4b9398a75cee664fd, 0x58503bc2d366493e24c14147205618480872b0a2f3cda08956265f4131edde1626fb, [(63244, 0x1)], #[0x7c2c00d7b860067b860057b86004797e01076ff0166ee20176cf881864fc01b61bf01a599181c570400b523d8124b1f80049d780e496601e488300745ca81d430600f3e5300836a60112b878012ae5003285600226a20151ff08191a3000917d600a0eaa0130a9a00c0695814]⟩,
  ⟨0x96ea3cccb4a8430c7a4b8bed1c3f8ad4e00288c0e9ab709bc350a49da3864e2cda6, 0x70833e6a40386be1970238e62dff3c4214228cabdbde8de521833d932749500ea0f2, [(2678, 0x1)], #[0x79d8010740501271d001567ee81362f9008572e0144ece00f4d6701d4b2380d452f0034268000415d0193fe700738ae80a33a680932a201a31e70022b8880e2b29817255701124ad80b2262816222301b216900117bb01e0f1d80c0e6201c083a818053b006053b005053b004]⟩,
  ⟨0x198e09f8d47e6154c640c893e0f2520e9f186233294e3c63032434b1703965181b9b, 0x2b6c16ec00f2274cf15e1b65e1a3dc09d57d13059290b620e2e47083e1c08cd85187, [(12545, 0x1)], #[0x7dae80e7a0501c6af200d60970065ebb8135cb581950ad01a491080f47ce00447ae0163f7d8143b9201d3b7b8052c3481e2b0c8122ab181529d081028b001b20ee8021fd380718ab817188080a18808091880808125f0180cc4000090580308bb80c062481105b400b057d001]⟩,
  ⟨0x90e90d34a800f02531af17ee82edceee7042790bf86d5c041350a800151b4a80534, 0x12db325d826dc076c647517b09764e7e027a3485e88fec835b97207248504d0ebc5f, [(3566, 0x1)], #[0x7cf780377c401e77ba81771c301c70d281a6f488136e088076ddd818679280f5872810525b002508f0144f7e8154be381b498000e410d0113b6c01636b900b2d4e81d26f400424fa806243a8191e20800181101213da80d131480509d600106f700a06f700906f700805a900c]⟩,
  ⟨0x6bd2b844543ccfd1b4cb63aab5858493ce15f88ed7c48e80b2e25b628798298618b8, 0x1020b8554a902e5b546751b4fd0d985eb924cf1f14dff761e72267415204596e0404, [(21969, 0x1)], #[0x7c6d012730a81b6e660176bc2015659900b60a3805533a80f50cf0114dd0003484001c46ac01441fa010415f00040c6813381e80d32190182ae880a2ae88092ae880820920191fa201a1c8300c1a8181e1a0681d17d900e166500715dd004128d8060f090020c880160451801]⟩,
  ⟨0x6d63234b0553831290f888bd218a14f82537fc1378cb7b875112465a6f59760ca9d1, 0x8231a7a837c8c82b3a4620475d0f495084c98859ed1a1e5c265b6738f94ead42cca, [(26028, 0x1)], #[0x7f280177db700177aa011748801d6fa0819655e807620f00c5f7f81b5f400055c5b81e5c31802585401855f681c4bd900d409f8063d8f80332d600a32d600932d600830078152d850142481010236080f200501a1d63004131201612220000fc28120f8e8130e8c80b025a80e]⟩,
  ⟨0x4a92202bca57031bd513535b5563bafe1850571fcb8ffb6e0e16722299296d6045c9, 0x4f7ea6ea8e882e046174e2ba1ca7cafb357b8b0ac6190786f780fdd9141477908977, [(51310, 0x1)], #[0x7e270007bfe00a79d1011769c8036d9c016686201466dd812643700e643700d643700c640a00160fa80b564081b51af015507581c47e400f46b4008461a813411200537c4817370c81836e5809249e01d208301e1c8d01a1c208071ab0806187680414e60100df60190163002]⟩,
  ⟨0xfbf18515e2081777404f02c484caaaea94e298fdf931b0ebde448c1fc91262235e5, 0x3d2c3de6dd82034c2235ca208970b892d22e72abb2c7a6edf751f1a87b80663a9919, [(34500, 0x1)], #[0x7e3c01b6f2d0026e6f0035e21801539900f512701a4f27817436200e436200d436200c40b500a3e630063db90103b5101d399d00938ee00733ee000335401e32f10132a418082a340162a1101224ea01523d381121170141bb8004197080b16748180f4e8050e7781901da01c]⟩,
  ⟨0x236b05728501ee5eb5a80241a0f998182d43619a89ded7496aa72f58c03423a697bb, 0x60503d98cf46ab4e229c9169c84232e8b469573a1b977caf8bb5a710a7b9487efd8d, [(33635, 0x1)], #[0x7c3a0197a7001c780700f75ea01e73f481a71b2814642e81762650165c228095ae000456ed81b50e801d4e528084cde80a494f80641b180e41b180d41b180c3f948053cb18183b25011320880330050002da88152d818021fe90071e23813167a8010e2981202ef80b01b5810]⟩,
  ⟨0x1eb914bb4fb44900d04f9b32ad95322de91af6235a819d831250638127a1fa065ef5, 0x1fa48d7d5e73c47fc308694e3942102e9447119d1952b10c7b27ddc9c271af52acf1, [(63396, 0x1)], #[0x7fa001b7e600147bd200e7bd200d7bd200c7b2b801751700374fb0046a5e81d68e780a638600062e38065d978055bf100f556e8124e3c0194b7d0094938802481e81c306e0072fdd81a2b88818269181322cb01122158151c0080b14ba0080f7e8100e6e01603a001e01a3017]⟩,
  ⟨0x68c38add91a5e16881722b59950e7a42c527bb00afdbd98d1bc2c3d068ac55c20b95, 0x30c7262357da655a20684841c1e08277ff0faaa9ad4cd54f2f8527bad4f99200417d, [(33773, 0x1)], #[0x738a00770678186ec200f6dcc8066d7801e6652813637680c61f300a6146005606f816558881552d78004f5980e46e280141f681241f681141f681041f001d36b5019359580833208032a8e01c2a708021f4380b1ddb8171c3e01a12c280411ca00d0ff5014074901b073a009]⟩,
  ⟨0x23f0af2d7fb407116913185a416902dd353959f165967cdad3379ca5e0993244c18, 0x7384164eca91af4f4372180c150d2c0df057e6ad0382fb8bd6f0f4901e182d06eb01, [(23881, 0x1)], #[0x764201673f20156b9181b6a4700264a50135d6780c57f980147d380644fe009449701942a20073dc200f39650183817008307f01e2ea48122ea48112ea48102bbe0172b2f01c2aa680a1b218030cf880b0bd080d0aa2805090a000080681d062f81a0526004020a80e0126014]⟩,
  ⟨0x72348e361f42e999778ff013f898ea07845f4bbaa58d284f1fe3f61866148af2651b, 0x2e41000e1acf4c36434480701df8c293ed62411c2a51ea868900277bbe68116e3970, [(50712, 0x1)], #[0x7cba8047a1c81d7879008785601376348156ff901e6cd680e634401a630c012630c011630c01062410035c0c80248fc818433b81942be8073fc501c392000036cf00132d680b31a08162fc880c2d4b8062bc801b2b0400d2a4000a16a380f120a01407d10050420809028e817]⟩,
  ⟨0x3abd21f68a2d289d329da10a7dc3ccbaf8530f94ad55ffab3ad54b5373f0252a38e5, 0x508835b6995d8bdf603978ddb17c94ee3401e13fed0ebb02ef901463c4cdb7649218, [(14170, 0x1)], #[0x7f4980c7ea4002757b805697880d696800765d88016560000612300a5ea98085e0a00e5c7901c5681013530c80952988154511806407a0143bea01e36f201a2d7c01927dd80f26130041bad0121bad0111bad010179c01716c6003136081d0eac81804be00b034281b02e6816]⟩,
  ⟨0x10b282a45e6a6f57521deacd2d6da0feda65098f13c996c598c14671f634fad89f3f, 0x243db0b1d291aefff4bcc98ec4ff52ce0c7dafa381538a095f47c14845ad74480b77, [(35150, 0x1)], #[0x7eba8017bfd00275bb01270238096e368136ccf8076796810652a0085c9d81d5c4b01b59ee806541a81751f58034fbb0044daf800499200b488280c45fe00f44a701644a701544a7014411a00e3ef00193d8500a3d4100535ac81e359201c2f1400d2778818273b0110e4f01a]⟩,
  ⟨0x68270f2686e40248b6d482aa7de8b4b75852463b738c356a1f12ea530d0caba23704, 0x229436b0ddccc3d2e13400a03c6dfc566671aa099d1e2528e79577f08ba570a8164a, [(41679, 0x1)], #[0x7be080574530076ecf81768f281b68ab813629c80e61b4010603a80351678165167815516781450e781d4e7480b4c3300148dd8194659011451680a3fbd0043e8681e391b80634720182dcd009285181a1a7401c1a2a008161c00c137980d128a80211cb000086900f00c1812]⟩,
  ⟨0x6ca806f8db8a0ecb71fa08a044c58c26f13a37215645022a4770828b842098e2d22b, 0x7d3332f547c729bfd361296c404faaf1c44c6693ac4b620fa3d7ec33a068677ca6eb, [(33119, 0x1)], #[0x7f910007b14801780b80e721181d6fec00c6ef88126d2881b69dc80d638a802624c0105f328065c1d8075843808517181150e781840ff81340c681c40af81640af81540af8143e6b80b355e80a2f2180423f68031fd201e1cff805192e01a171a8171550009153a00f003f819]⟩,
  ⟨0x9481ff43338ceed55d5b53acc98c0fe465a99b54dd4584151250eb72edb40a9dcb, 0x7f1209a24852016c16c4c15bacda6879dc6f5116779d55457896f0e354a5da4423b2, [(56462, 0x1)], #[0x7b0f0096e470166e470156e47014676781a5dfa0035df20175bd88115bab01b531981352c100a524180d4c9801e449f80b429e80640240103ff401c3e820043dd9807371580532e80082f4380e267980023de8181ba781915e70020dc480f0c9181d07e3012045f80c0223801]⟩,
  ⟨0x3e4c1993dd84cfccd6d3128630abb6f6db1759aa898215a693542759cda1b93c306c, 0x4473adbad88b074191657336b8d444e10c7722a577cf9d2188b3ef595c497d6cefc6, [(28057, 0x1)], #[0x7f7180d64a480164998055bfd0145ba780b5a4681c576d807569e81252d20114da181e48d780f47e880236cc81a36cc81936cc8182fab0102a3b804295780628fa01323cd8032129816207500e1fc180a1f8081b1bdc80c1a1780813dd01707a4815053700003b8809015c81d]⟩,
  ⟨0xef1b5870254e233558338b4ed49c847400137072950674ebbd7d33a69014a76f99d, 0x2d1227bbc61d6e3467693b1ddcd82e92b30760ba5b58c36a0f77bf11184d366ee594, [(39779, 0x1)], #[0x7d7d012748e81c731c80e6f5781067cf016618c817504f0094db181a4db18194db1818445e811412181d403300d3f4281e3d240073a3a006394900c371c8082b23803291e80024df8131ff48021fa100f198380a15c1005145281b123500108bd80b05d601403fe804020d815]⟩,
  ⟨0x705330958cde0f09b1d26345cda9be64e1405a3537cd12893a07d192faac62e893b6, 0x7fde39520999871e53d0e323b02b1026721e81056218916f69a327fbea28def4fe59, [(61916, 0x1)], #[0x78ee01a78ee01978ee018764381d759001474c680d6ff98136fd201e66b70025cdf817596a81252c1804508881b4e180003cc901637e2810318e8092c1e00c29588081d380061b9b00f171780714a500e136700311b681511b6011076f01c069180b02c900a026400100e0005]⟩,
  ⟨0xb092b0dd0e2c24045aeaab1a0566c70a921b20d7551e7842e62e92835a0e5d00dc6, 0x67423d4f84c7cd460483393b4c34985030310112f982a86e0335a6837830a80afcba, [(11743, 0x1)], #[0x7f1d81b7ef181e7bed00078fb00a77ef80d676d01d5cee013507a0075077808479580646b0816437f0013e6c814381e81c36d7012354500b335281531a980c2fd480e272e004220f0172145803176200916ef81a16ef81916ef81815c30100cba8110b6b005060880f052c002]⟩,
  ⟨0x3234062dcb15446517cb10de84b8ca525856d4afc48f57e8c827fff006790596f222, 0x63449d38878b0998d78e50a2c5b2e8e2e30e8f17ecc686cdcbd4c9c8b1e81478df9e, [(44091, 0x1)], #[0x7dc880279f0804738f80a722b0186d0e8146b8a8196b248136438817636f00f5f1a8105c31808561d81e561d81d561d81c508b80c46d000b450b0013eb500e3b76809391e006362181b2f478112f4301222a780d21c681a20758161e450071ae181519c600308d900504b6800]⟩,
  ⟨0x63899448fbb0a2ae79e1b82ece08cfe425f7fb93d188fea72a1df10b51924d65c06, 0x50b0aec20f5d4cb59223428375f17af0ef08f89f229483cdf3c11b69d3c43426e420, [(13204, 0x1)], #[0x751c80f6cdd81168f0806615881359a001a5368815510881750b98024e1200846db80d439d00e40a08123faa80b3ce181935b5810333f00733140142f5c8032df801b2c978012c6080029ec0051eb301819ca01e19ca01d19ca01c107080a0f9a0160eec8040a49809003d80c]⟩,
  ⟨0x23c9859c10842d096742e9b4d562200b7d05bea3618bbc2a256522b2fec40ffcb501, 0xf16b80394a9a6c052af2244fc35f4b5525aa91a99d51c0f8e254960f5c51530b222, [(36294, 0x1)], #[0x793c81074de80e713d007704c8066a7980a5581005556c8145344004531c00d51fe81b50a081946e301e46e301d46e301c402f0033eca81639a3801392980b363201531df01a31aa00f2a98012281081123750131ff60081faa00c1c728181502017124580008390020646809]⟩,
  ⟨0x33db80e51db7ed3a86f978be6865381e4f2771141582aa2b410153c3f579137811fb, 0x5c7f0fd90328495a978538f2948c6ee8d2688c3f0f9bf9045a721ee22b697ed0c6a9, [(17982, 0x1)], #[0x7faa00a795700678f3808718681767fd0135fc501a5e5a810586400c53a980b50180034e568054e2700d482901442fb807403780439ae80f371d011366701b31758152ef78192d7800026f701625f1809231f01e231f01d231f01c1ec980219e000e168d818160a0120d2a001]⟩
]

private def chartTable : Array (Nat × List Nat) := #[
  (0, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (0, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (0, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (0, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (0, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (0, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (0, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (0, [16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16]),
  (0, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16]), (0, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16]),
  (0, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16]), (0, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16]),
  (0, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16]), (0, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16]),
  (0, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16]), (0, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0]),
  (1, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]), (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]),
  (1, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16]),
  (1, [16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16]), (1, [16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16]),
  (1, [16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16]), (1, [16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16]), (1, [16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16]),
  (1, [16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16]), (1, [16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16]),
  (1, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]), (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]),
  (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16]),
  (1, [16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16]), (1, [16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16]),
  (1, [16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16]), (1, [16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16]),
  (2, [0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16]), (2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3]),
  (2, [0, 16, 2, 16, 16, 1, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [0, 16, 16, 3, 16, 1, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3]), (2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16]),
  (2, [0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3]),
  (2, [0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16]),
  (2, [0, 16, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 3]), (2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 1, 16, 16]),
  (2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16, 1, 16, 16]), (2, [0, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 2, 16]),
  (2, [16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3]), (2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16]),
  (2, [16, 1, 16, 3, 0, 16, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [16, 1, 2, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16]), (2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3]),
  (2, [16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3]), (2, [16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16]),
  (2, [16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16]), (2, [16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16]),
  (2, [16, 16, 16, 16, 0, 16, 2, 16, 16, 1, 16, 3, 16, 16, 16, 16]), (2, [16, 16, 2, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3]),
  (2, [16, 16, 16, 3, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16]), (2, [16, 16, 16, 16, 0, 16, 16, 3, 16, 1, 2, 16, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3]),
  (2, [16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 2, 16, 16, 1, 16, 3]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 1, 2, 16]),
  (2, [16, 16, 2, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 1, 16, 16]), (2, [16, 16, 16, 3, 16, 16, 2, 16, 0, 16, 16, 16, 16, 1, 16, 16]),
  (2, [16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16]), (2, [16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16]),
  (2, [16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16]), (2, [16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3]),
  (2, [16, 16, 16, 16, 16, 1, 16, 3, 0, 16, 2, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 3, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16]),
  (2, [16, 16, 2, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 16, 16, 1, 2, 16, 0, 16, 16, 3, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16]), (2, [16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 3, 0, 16, 2, 16]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 2, 16, 0, 16, 16, 3]),
  (2, [16, 16, 16, 3, 16, 16, 2, 16, 16, 1, 16, 16, 0, 16, 16, 16]), (2, [16, 16, 2, 16, 16, 16, 16, 3, 16, 1, 16, 16, 0, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16]), (2, [16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3]), (2, [16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16]),
  (2, [16, 1, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 2, 16]), (2, [16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 0, 16, 16, 16]),
  (2, [16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 0, 16, 16, 16]), (2, [16, 1, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 3]),
  (1, [0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]), (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]),
  (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]), (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]), (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]),
  (1, [16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]), (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 16, 16, 16, 1, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 16, 16, 16, 1, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 0, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 0, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16]),
  (2, [0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16]), (2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3]),
  (2, [0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [0, 16, 16, 1, 16, 3, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3]), (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16]),
  (2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 16, 16, 3]),
  (2, [0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 1, 16, 16, 16, 16, 2, 16]),
  (2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3]), (2, [0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 3, 16, 16]),
  (2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 2, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16]),
  (2, [16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3]), (2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16]),
  (2, [16, 1, 0, 16, 16, 3, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [16, 1, 0, 16, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16]), (2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3]),
  (2, [16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3]), (2, [16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16]),
  (2, [16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16]), (2, [16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16]),
  (2, [16, 16, 0, 16, 16, 16, 2, 16, 16, 1, 16, 16, 16, 3, 16, 16]), (2, [16, 16, 0, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3]),
  (2, [16, 16, 0, 16, 16, 3, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16]), (2, [16, 16, 0, 16, 16, 16, 16, 3, 16, 1, 16, 16, 2, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3]),
  (2, [16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 3, 2, 16]),
  (2, [16, 16, 16, 16, 2, 16, 16, 3, 0, 16, 16, 1, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 3, 2, 16, 0, 16, 16, 1, 16, 16, 16, 16]),
  (2, [16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16]), (2, [16, 1, 16, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 16, 2, 16]),
  (2, [16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16]), (2, [16, 1, 16, 16, 16, 16, 2, 16, 0, 16, 16, 16, 16, 16, 16, 3]),
  (2, [16, 16, 16, 1, 16, 16, 16, 3, 0, 16, 16, 16, 2, 16, 16, 16]), (2, [16, 16, 16, 1, 16, 3, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16]),
  (2, [16, 16, 16, 1, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 1, 16, 16, 2, 16, 0, 16, 16, 16, 16, 3, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 16, 3, 2, 16]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 0, 16, 2, 16, 16, 3]),
  (2, [16, 16, 16, 16, 16, 3, 2, 16, 16, 1, 0, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 2, 16, 16, 3, 16, 1, 0, 16, 16, 16, 16, 16]),
  (2, [16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16]), (2, [16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16]),
  (2, [16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16]),
  (2, [16, 1, 16, 16, 16, 3, 16, 16, 16, 16, 0, 16, 16, 16, 2, 16]), (2, [16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 0, 16, 2, 16, 16, 16]),
  (2, [16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 0, 16, 16, 3, 16, 16]), (2, [16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3]),
  (2, [0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [0, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16]), (2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3]),
  (2, [0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [0, 16, 16, 1, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3]), (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16]),
  (2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16]), (2, [0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3]),
  (2, [0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 2, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 1, 16, 16, 2, 16, 16]),
  (2, [0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3]), (2, [0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16]),
  (2, [0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 2, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 16, 1, 16, 2, 16, 16]),
  (2, [16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [16, 0, 16, 1, 2, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3]), (2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16]),
  (2, [16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16]), (2, [16, 0, 1, 16, 2, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16]), (2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3]),
  (2, [16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3]), (2, [16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16]),
  (2, [16, 0, 16, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 2, 16, 16]), (2, [16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 1, 2, 16, 16, 16]),
  (2, [16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16]), (2, [16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3]),
  (2, [16, 0, 16, 16, 16, 16, 3, 16, 16, 16, 1, 16, 16, 2, 16, 16]), (2, [16, 0, 16, 16, 16, 16, 16, 3, 16, 16, 1, 16, 2, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 3]),
  (2, [16, 16, 16, 16, 2, 16, 3, 16, 0, 16, 1, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 2, 16, 3, 0, 16, 1, 16, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 2, 3, 16]),
  (2, [16, 16, 16, 16, 2, 16, 16, 3, 0, 16, 16, 1, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 2, 3, 16, 0, 16, 16, 1, 16, 16, 16, 16]),
  (2, [16, 16, 1, 16, 16, 16, 3, 16, 0, 16, 16, 16, 2, 16, 16, 16]), (2, [16, 16, 1, 16, 16, 16, 16, 3, 0, 16, 16, 16, 16, 2, 16, 16]),
  (2, [16, 16, 1, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3, 16]), (2, [16, 16, 1, 16, 16, 2, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3]),
  (2, [16, 16, 16, 1, 16, 16, 16, 3, 0, 16, 16, 16, 2, 16, 16, 16]), (2, [16, 16, 16, 1, 16, 16, 3, 16, 0, 16, 16, 16, 16, 2, 16, 16]),
  (2, [16, 16, 16, 1, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 1, 16, 2, 16, 16, 0, 16, 16, 16, 16, 16, 3, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 2, 16, 3, 16]),
  (2, [16, 16, 16, 16, 16, 2, 16, 3, 16, 0, 16, 1, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 2, 16, 3, 16, 16, 0, 16, 1, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16]), (2, [16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 2, 16, 16, 3]),
  (2, [16, 16, 16, 16, 16, 2, 3, 16, 16, 0, 1, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 2, 16, 16, 3, 16, 0, 1, 16, 16, 16, 16, 16]),
  (2, [16, 16, 16, 1, 16, 16, 16, 3, 16, 0, 16, 16, 16, 2, 16, 16]), (2, [16, 16, 16, 1, 16, 16, 3, 16, 16, 0, 16, 16, 2, 16, 16, 16]),
  (2, [16, 16, 16, 1, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 1, 2, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16]),
  (2, [16, 16, 1, 16, 16, 16, 3, 16, 16, 0, 16, 16, 16, 2, 16, 16]), (2, [16, 16, 1, 16, 16, 16, 16, 3, 16, 0, 16, 16, 2, 16, 16, 16]),
  (2, [16, 16, 1, 16, 16, 2, 16, 16, 16, 0, 16, 16, 16, 16, 3, 16]), (2, [16, 16, 1, 16, 2, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 3]),
  (3, [0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16, 16, 16, 16, 16]), (3, [0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 4, 5, 6, 7]),
  (3, [0, 1, 16, 16, 4, 5, 16, 16, 16, 16, 2, 3, 16, 16, 6, 7]), (3, [0, 1, 16, 16, 16, 16, 6, 7, 16, 16, 2, 3, 4, 5, 16, 16]),
  (3, [0, 16, 2, 16, 4, 16, 6, 16, 16, 1, 16, 3, 16, 5, 16, 7]), (3, [0, 16, 2, 16, 16, 5, 16, 7, 16, 1, 16, 3, 4, 16, 6, 16]),
  (3, [0, 16, 16, 3, 4, 16, 16, 7, 16, 1, 2, 16, 16, 5, 6, 16]), (3, [0, 16, 16, 3, 16, 5, 6, 16, 16, 1, 2, 16, 4, 16, 16, 7]),
  (3, [16, 16, 16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 4, 5, 6, 7]), (3, [16, 16, 16, 16, 4, 5, 6, 7, 0, 1, 2, 3, 16, 16, 16, 16]),
  (3, [16, 16, 2, 3, 16, 16, 6, 7, 0, 1, 16, 16, 4, 5, 16, 16]), (3, [16, 16, 2, 3, 4, 5, 16, 16, 0, 1, 16, 16, 16, 16, 6, 7]),
  (3, [16, 1, 16, 3, 16, 5, 16, 7, 0, 16, 2, 16, 4, 16, 6, 16]), (3, [16, 1, 16, 3, 4, 16, 6, 16, 0, 16, 2, 16, 16, 5, 16, 7]),
  (3, [16, 1, 2, 16, 16, 5, 6, 16, 0, 16, 16, 3, 4, 16, 16, 7]), (3, [16, 1, 2, 16, 4, 16, 16, 7, 0, 16, 16, 3, 16, 5, 6, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]),
  (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]), (1, [0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16]), (1, [16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]), (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]),
  (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]), (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]),
  (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]), (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]),
  (1, [16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]), (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]), (1, [16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]),
  (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]), (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]), (1, [16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]),
  (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]),
  (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16, 16]), (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1, 16]), (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1]),
  (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 1]), (1, [16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 1, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 1, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16]),
  (1, [16, 16, 16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16]), (1, [16, 16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16]),
  (2, [0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16]), (2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16]),
  (2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16]), (2, [0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3]),
  (2, [0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16]), (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16, 16, 16]),
  (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3]), (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16]),
  (2, [0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16]), (2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3]),
  (2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16]),
  (2, [0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3]), (2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16]),
  (2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 2, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 3, 16, 16, 16, 16, 2, 16]),
  (2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16]), (2, [16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16]),
  (2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3]), (2, [16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16]),
  (2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16, 16, 16]), (2, [16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16]),
  (2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 2, 16]), (2, [16, 1, 0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3]),
  (2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3]), (2, [16, 16, 0, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 3, 16, 16]),
  (2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16]), (2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 3, 16, 16, 2, 16, 16, 16]),
  (2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16]), (2, [16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3]),
  (2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 3, 16, 16, 16, 16, 2, 16]), (2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16]),
  (2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16]), (2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3]),
  (2, [16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3]), (2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 3, 2, 16]),
  (2, [16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 3, 2, 16, 16, 16, 16, 16]),
  (2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16, 16]), (2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16]),
  (2, [16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16]), (2, [16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3]),
  (2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16]), (2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 3, 16, 16, 16, 16, 2, 16]),
  (2, [16, 16, 16, 1, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3]), (2, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 3, 16, 16]),
  (2, [16, 16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16]), (2, [16, 16, 16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 2, 16, 16, 3]),
  (2, [16, 16, 16, 16, 16, 1, 0, 16, 16, 3, 2, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 1, 0, 16, 2, 16, 16, 3, 16, 16, 16, 16]),
  (2, [16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16]), (2, [16, 16, 16, 1, 16, 16, 0, 16, 16, 3, 16, 16, 2, 16, 16, 16]),
  (2, [16, 16, 16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 1, 16, 16, 0, 16, 2, 16, 16, 16, 16, 3, 16, 16]),
  (2, [16, 1, 16, 16, 16, 16, 0, 16, 16, 3, 16, 16, 16, 16, 2, 16]), (2, [16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 16, 3, 2, 16, 16, 16]),
  (2, [16, 1, 16, 16, 16, 16, 0, 16, 16, 16, 2, 16, 16, 3, 16, 16]), (2, [16, 1, 16, 16, 16, 16, 0, 16, 2, 16, 16, 16, 16, 16, 16, 3]),
  (2, [0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16]), (2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16]),
  (2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16]), (2, [0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3]),
  (2, [0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16]), (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16]),
  (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3]), (2, [0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16]),
  (2, [0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3, 16]), (2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3]),
  (2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 2, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3, 16, 2, 16, 16]),
  (2, [0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3]), (2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16]),
  (2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 2, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16, 16, 2, 16, 16]),
  (2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16]), (2, [16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16, 16, 16]),
  (2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3]), (2, [16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16]),
  (2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16, 16, 16]), (2, [16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16, 16]),
  (2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 16]), (2, [16, 0, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3]),
  (2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3]), (2, [16, 0, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 3, 16]),
  (2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 2, 16, 16]), (2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 3, 16, 2, 16, 16, 16]),
  (2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16]), (2, [16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 16, 3]),
  (2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 3, 16, 16, 2, 16, 16]), (2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 3, 2, 16, 16, 16]),
  (2, [16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16]), (2, [16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3]),
  (2, [16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3]), (2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16]),
  (2, [16, 16, 16, 16, 0, 16, 16, 1, 2, 16, 16, 3, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 0, 16, 16, 1, 16, 2, 3, 16, 16, 16, 16, 16]),
  (2, [16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16, 16]), (2, [16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16]),
  (2, [16, 16, 1, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16]), (2, [16, 16, 1, 16, 0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3]),
  (2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16]), (2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16]),
  (2, [16, 16, 16, 1, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 1, 0, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16]),
  (2, [16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3]), (2, [16, 16, 16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16]),
  (2, [16, 16, 16, 16, 16, 0, 16, 1, 16, 2, 16, 3, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 0, 16, 1, 2, 16, 3, 16, 16, 16, 16, 16]),
  (2, [16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16]), (2, [16, 16, 16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3]),
  (2, [16, 16, 16, 16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 16]), (2, [16, 16, 16, 16, 16, 0, 1, 16, 2, 16, 16, 3, 16, 16, 16, 16]),
  (2, [16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 16, 3, 16, 2, 16, 16]), (2, [16, 16, 16, 1, 16, 0, 16, 16, 16, 16, 3, 16, 2, 16, 16, 16]),
  (2, [16, 16, 16, 1, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 1, 16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16]),
  (2, [16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 3, 16, 16, 2, 16, 16]), (2, [16, 16, 1, 16, 16, 0, 16, 16, 16, 16, 16, 3, 2, 16, 16, 16]),
  (2, [16, 16, 1, 16, 16, 0, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16]), (2, [16, 16, 1, 16, 16, 0, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3]),
  (3, [0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7, 16, 16, 16, 16]), (3, [0, 1, 2, 3, 16, 16, 16, 16, 16, 16, 16, 16, 4, 5, 6, 7]),
  (3, [0, 1, 16, 16, 16, 16, 2, 3, 4, 5, 16, 16, 16, 16, 6, 7]), (3, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 6, 7, 4, 5, 16, 16]),
  (3, [0, 16, 2, 16, 16, 1, 16, 3, 4, 16, 6, 16, 16, 5, 16, 7]), (3, [0, 16, 2, 16, 16, 1, 16, 3, 16, 5, 16, 7, 4, 16, 6, 16]),
  (3, [0, 16, 16, 3, 16, 1, 2, 16, 4, 16, 16, 7, 16, 5, 6, 16]), (3, [0, 16, 16, 3, 16, 1, 2, 16, 16, 5, 6, 16, 4, 16, 16, 7]),
  (3, [16, 16, 16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7]), (3, [16, 16, 16, 16, 0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16]),
  (3, [16, 16, 2, 3, 0, 1, 16, 16, 16, 16, 6, 7, 4, 5, 16, 16]), (3, [16, 16, 2, 3, 0, 1, 16, 16, 4, 5, 16, 16, 16, 16, 6, 7]),
  (3, [16, 1, 16, 3, 0, 16, 2, 16, 16, 5, 16, 7, 4, 16, 6, 16]), (3, [16, 1, 16, 3, 0, 16, 2, 16, 4, 16, 6, 16, 16, 5, 16, 7]),
  (3, [16, 1, 2, 16, 0, 16, 16, 3, 16, 5, 6, 16, 4, 16, 16, 7]), (3, [16, 1, 2, 16, 0, 16, 16, 3, 4, 16, 16, 7, 16, 5, 6, 16]),
  (2, [0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16, 16]), (2, [0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16]),
  (2, [0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16]), (2, [0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3]),
  (2, [0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16]), (2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16]),
  (2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3]), (2, [0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16]),
  (2, [0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3, 16]), (2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3]),
  (2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 3, 16, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16]),
  (2, [0, 16, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 16, 3]), (2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16]),
  (2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16]), (2, [0, 16, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 3, 16, 16, 16]),
  (2, [16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16, 16]), (2, [16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16, 16, 16]),
  (2, [16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 3]), (2, [16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3, 16]),
  (2, [16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16, 16]), (2, [16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16, 16]),
  (2, [16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16]), (2, [16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3]),
  (2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 3]), (2, [16, 0, 16, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 16, 3, 16]),
  (2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 3, 16, 16]), (2, [16, 0, 16, 16, 16, 16, 16, 1, 16, 16, 2, 16, 3, 16, 16, 16]),
  (2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3, 16]), (2, [16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 16, 16, 16, 16, 3]),
  (2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 16, 2, 3, 16, 16, 16]), (2, [16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16, 16]),
  (2, [16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3, 16]), (2, [16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 3]),
  (2, [16, 16, 0, 16, 16, 16, 1, 16, 2, 16, 16, 16, 3, 16, 16, 16]), (2, [16, 16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16, 16]),
  (2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 3]), (2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 3, 16]),
  (2, [16, 16, 0, 16, 16, 16, 16, 1, 2, 16, 16, 16, 16, 3, 16, 16]), (2, [16, 16, 0, 16, 16, 16, 16, 1, 16, 2, 16, 16, 3, 16, 16, 16]),
  (2, [16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16]), (2, [16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16]),
  (2, [16, 16, 0, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16]), (2, [16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3]),
  (2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16]), (2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16]),
  (2, [16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3]), (2, [16, 16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16]),
  (2, [16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 3]), (2, [16, 16, 16, 0, 16, 16, 16, 1, 16, 16, 2, 16, 16, 16, 3, 16]),
  (2, [16, 16, 16, 0, 16, 16, 16, 1, 16, 2, 16, 16, 16, 3, 16, 16]), (2, [16, 16, 16, 0, 16, 16, 16, 1, 2, 16, 16, 16, 3, 16, 16, 16]),
  (2, [16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 16, 2, 16, 16, 3, 16]), (2, [16, 16, 16, 0, 16, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 3]),
  (2, [16, 16, 16, 0, 16, 16, 1, 16, 16, 2, 16, 16, 3, 16, 16, 16]), (2, [16, 16, 16, 0, 16, 16, 1, 16, 2, 16, 16, 16, 16, 3, 16, 16]),
  (2, [16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 16, 2, 16, 3, 16, 16]), (2, [16, 16, 16, 0, 16, 1, 16, 16, 16, 16, 2, 16, 3, 16, 16, 16]),
  (2, [16, 16, 16, 0, 16, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 3]), (2, [16, 16, 16, 0, 16, 1, 16, 16, 2, 16, 16, 16, 16, 16, 3, 16]),
  (2, [16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 16, 2, 3, 16, 16, 16]), (2, [16, 16, 16, 0, 1, 16, 16, 16, 16, 16, 2, 16, 16, 3, 16, 16]),
  (2, [16, 16, 16, 0, 1, 16, 16, 16, 16, 2, 16, 16, 16, 16, 3, 16]), (2, [16, 16, 16, 0, 1, 16, 16, 16, 2, 16, 16, 16, 16, 16, 16, 3]),
  (3, [0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7, 16, 16]), (3, [0, 1, 16, 16, 2, 3, 16, 16, 16, 16, 4, 5, 16, 16, 6, 7]),
  (3, [0, 1, 16, 16, 16, 16, 2, 3, 4, 5, 16, 16, 16, 16, 6, 7]), (3, [0, 1, 16, 16, 16, 16, 2, 3, 16, 16, 4, 5, 6, 7, 16, 16]),
  (3, [0, 16, 16, 1, 2, 16, 16, 3, 4, 16, 16, 5, 6, 16, 16, 7]), (3, [0, 16, 16, 1, 2, 16, 16, 3, 16, 5, 4, 16, 16, 7, 6, 16]),
  (3, [0, 16, 16, 1, 16, 3, 2, 16, 4, 16, 16, 5, 16, 7, 6, 16]), (3, [0, 16, 16, 1, 16, 3, 2, 16, 16, 5, 4, 16, 6, 16, 16, 7]),
  (3, [16, 16, 0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7]), (3, [16, 16, 0, 1, 16, 16, 2, 3, 4, 5, 16, 16, 6, 7, 16, 16]),
  (3, [16, 16, 0, 1, 2, 3, 16, 16, 16, 16, 4, 5, 6, 7, 16, 16]), (3, [16, 16, 0, 1, 2, 3, 16, 16, 4, 5, 16, 16, 16, 16, 6, 7]),
  (3, [16, 1, 0, 16, 16, 3, 2, 16, 16, 5, 4, 16, 16, 7, 6, 16]), (3, [16, 1, 0, 16, 16, 3, 2, 16, 4, 16, 16, 5, 6, 16, 16, 7]),
  (3, [16, 1, 0, 16, 2, 16, 16, 3, 16, 5, 4, 16, 6, 16, 16, 7]), (3, [16, 1, 0, 16, 2, 16, 16, 3, 4, 16, 16, 5, 16, 7, 6, 16]),
  (3, [0, 16, 1, 16, 2, 16, 3, 16, 4, 16, 5, 16, 6, 16, 7, 16]), (3, [0, 16, 1, 16, 2, 16, 3, 16, 16, 4, 16, 5, 16, 6, 16, 7]),
  (3, [0, 16, 1, 16, 16, 2, 16, 3, 4, 16, 5, 16, 16, 6, 16, 7]), (3, [0, 16, 1, 16, 16, 2, 16, 3, 16, 4, 16, 5, 6, 16, 7, 16]),
  (3, [0, 16, 16, 1, 2, 16, 16, 3, 4, 16, 16, 5, 6, 16, 16, 7]), (3, [0, 16, 16, 1, 2, 16, 16, 3, 16, 4, 5, 16, 16, 6, 7, 16]),
  (3, [0, 16, 16, 1, 16, 2, 3, 16, 4, 16, 16, 5, 16, 6, 7, 16]), (3, [0, 16, 16, 1, 16, 2, 3, 16, 16, 4, 5, 16, 6, 16, 16, 7]),
  (3, [16, 0, 16, 1, 16, 2, 16, 3, 16, 4, 16, 5, 16, 6, 16, 7]), (3, [16, 0, 16, 1, 16, 2, 16, 3, 4, 16, 5, 16, 6, 16, 7, 16]),
  (3, [16, 0, 16, 1, 2, 16, 3, 16, 16, 4, 16, 5, 6, 16, 7, 16]), (3, [16, 0, 16, 1, 2, 16, 3, 16, 4, 16, 5, 16, 16, 6, 16, 7]),
  (3, [16, 0, 1, 16, 16, 2, 3, 16, 16, 4, 5, 16, 16, 6, 7, 16]), (3, [16, 0, 1, 16, 16, 2, 3, 16, 4, 16, 16, 5, 6, 16, 16, 7]),
  (3, [16, 0, 1, 16, 2, 16, 16, 3, 16, 4, 5, 16, 6, 16, 16, 7]), (3, [16, 0, 1, 16, 2, 16, 16, 3, 4, 16, 16, 5, 16, 6, 7, 16]),
  (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
]

private def pruningWitnesses : Array (Array Nat) := #[
  #[0x0],
  #[0x1],
  #[0x0],
  #[0x1],
  #[0x0],
  #[0x1],
  #[0x0],
  #[0x1],
  #[0x0],
  #[0x1],
  #[0x0],
  #[0x1],
  #[0x0],
  #[0x1],
  #[0x0],
  #[0x1],
  #[0x10080402],
  #[0x20100804],
  #[0x10080402],
  #[0x40201008],
  #[0x10080402],
  #[0x20100804],
  #[0x10080402],
  #[0xfffffffff],
  #[0x180c0603],
  #[0x20100804],
  #[0x180c0603],
  #[0x48241209],
  #[0x180c0603],
  #[0x20100804],
  #[0x180c0603],
  #[0xfffffffff],
  #[0x10080402],
  #[0x28140a05],
  #[0x10080402],
  #[0x40201008],
  #[0x10080402],
  #[0x28140a05],
  #[0x10080402],
  #[0xfffffffff],
  #[0x180c0603],
  #[0x28140a05],
  #[0x180c0603],
  #[0x48241209],
  #[0x180c0603],
  #[0x28140a05],
  #[0x180c0603],
  #[0xfffffffff],
  #[0x10080402],
  #[0x20100804],
  #[0x10080402],
  #[0x48241209],
  #[0x10080402],
  #[0x20100804],
  #[0x10080402],
  #[0xfffffffff],
  #[0x180c0603],
  #[0x20100804],
  #[0x180c0603],
  #[0x40201008],
  #[0x180c0603],
  #[0x20100804],
  #[0x180c0603],
  #[0xfffffffff],
  #[0x10080402],
  #[0x28140a05],
  #[0x10080402],
  #[0x48241209],
  #[0x10080402],
  #[0x28140a05],
  #[0x10080402],
  #[0xfffffffff],
  #[0x180c0603],
  #[0x28140a05],
  #[0x180c0603],
  #[0x40201008],
  #[0x180c0603],
  #[0x28140a05],
  #[0x180c0603],
  #[0xfffffffff],
  #[0x0],
  #[0x20100804],
  #[0x0],
  #[0x40201008],
  #[0x0],
  #[0x20100804],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x20100804],
  #[0x8040201],
  #[0x48241209],
  #[0x8040201],
  #[0x20100804],
  #[0x8040201],
  #[0xfffffffff],
  #[0x0],
  #[0x28140a05],
  #[0x0],
  #[0x40201008],
  #[0x0],
  #[0x28140a05],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x28140a05],
  #[0x8040201],
  #[0x48241209],
  #[0x8040201],
  #[0x28140a05],
  #[0x8040201],
  #[0xfffffffff],
  #[0x0],
  #[0x20100804],
  #[0x0],
  #[0x48241209],
  #[0x0],
  #[0x20100804],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x20100804],
  #[0x8040201],
  #[0x40201008],
  #[0x8040201],
  #[0x20100804],
  #[0x8040201],
  #[0xfffffffff],
  #[0x0],
  #[0x28140a05],
  #[0x0],
  #[0x48241209],
  #[0x0],
  #[0x28140a05],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x28140a05],
  #[0x8040201],
  #[0x40201008],
  #[0x8040201],
  #[0x28140a05],
  #[0x8040201],
  #[0xfffffffff],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x6030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a12],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x42a112e8b42a112e8b42a112e8b42a112e8b, 0x4421d12864421d12864421d12864421d1286],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x51a8d46a35028140a059acd66b354aa552a9, 0x5229148a45128944a252a954aa550a8542a1],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x68341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a12],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x42a11149442a11149442a11149442a111494, 0x4421d12864421d12864421d12864421d1286],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x51a8d46a35028140a0532994ca6572b95cae, 0x5229148a45128944a252a954aa550a8542a1],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x68341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a12],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x42a112c8b42a112c8b42a112c8b42a112c8b, 0x4421d12864421d12864421d12864421d1286],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x51a8d46a35028140a0592c964b254aa552a9, 0x5229148a45128944a252a954aa550a8542a1],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x6030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a12],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x42a11149542a11149542a11149542a111495, 0x4421d12864421d12864421d12864421d1286],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x51a8d46a35028140a0532994ca657abd5eaf, 0x5229148a45128944a252a954aa550a8542a1],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x0],
  #[0x10080402],
  #[0x0],
  #[0x40201008],
  #[0x0],
  #[0x10080402],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x10080402],
  #[0x8040201],
  #[0x48241209],
  #[0x8040201],
  #[0x10080402],
  #[0x8040201],
  #[0xfffffffff],
  #[0x0],
  #[0x180c0603],
  #[0x0],
  #[0x48241209],
  #[0x0],
  #[0x180c0603],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x180c0603],
  #[0x8040201],
  #[0x40201008],
  #[0x8040201],
  #[0x180c0603],
  #[0x8040201],
  #[0xfffffffff],
  #[0x0],
  #[0x10080402],
  #[0x0],
  #[0x48241209],
  #[0x0],
  #[0x10080402],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x10080402],
  #[0x8040201],
  #[0x40201008],
  #[0x8040201],
  #[0x10080402],
  #[0x8040201],
  #[0xfffffffff],
  #[0x0],
  #[0x180c0603],
  #[0x0],
  #[0x40201008],
  #[0x0],
  #[0x180c0603],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x180c0603],
  #[0x8040201],
  #[0x48241209],
  #[0x8040201],
  #[0x180c0603],
  #[0x8040201],
  #[0xfffffffff],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x6030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a12],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x25928c24d25928c24d25928c24d25928c24d, 0x2813ca24e2813ca24e2813ca24e2813ca24e],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x51a8d46a35028140a059acd66b354aa552a9, 0x5229148a45128944a252a954aa550a8542a1],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x369b4da6d3399cce67371b8dc6e33198cc66, 0x379bcde6f349a4d269381c0e070341a0d068],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x68341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa84828130a84828130a84828130a8482813],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x25928985e25928985e25928985e25928985e, 0x2813ca24e2813ca24e2813ca24e2813ca24e],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x532994ca65028140a051a8d46a3572b95cae, 0x52a954aa55128944a25229148a450a8542a1],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x369b4da6d3399cce67371b8dc6e33198cc66, 0x379bcde6f349a4d269381c0e070341a0d068],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x68341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a12],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x25928c04d25928c04d25928c04d25928c04d, 0x2813ca24e2813ca24e2813ca24e2813ca24e],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x51a8d46a35028140a0592c964b254aa552a9, 0x5229148a45128944a252a954aa550a8542a1],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x369b4da6d3399cce67371b8dc6e33198cc66, 0x379bcde6f349a4d269381c0e070341a0d068],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x6030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa84828130a84828130a84828130a8482813],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x25928985f25928985f25928985f25928985f, 0x2813ca24e2813ca24e2813ca24e2813ca24e],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x532994ca65028140a051a8d46a357abd5eaf, 0x52a954aa55128944a25229148a450a8542a1],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x369b4da6d3399cce67371b8dc6e33198cc66, 0x379bcde6f349a4d269381c0e070341a0d068],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x0, 0x0],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x0, 0x0],
  #[0x180b4622c180b4622c180b4622c180b4622c, 0x190bc662e190bc662e190bc662e190bc662e],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x25928c24d25928c24d25928c24d25928c24d, 0x2813ca24e2813ca24e2813ca24e2813ca24e],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x0, 0x0],
  #[0x42a150a854221108844ba5d2e9745a2d168b, 0x44221108843a1d0e8744a251289432190c86],
  #[0x0, 0x0],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x369b4da6d3399cce67371b8dc6e33198cc66, 0x379bcde6f349a4d269381c0e070341a0d068],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x180b4622c180b4622c180b4622c180b4622c, 0x198b8642f198b8642f198b8642f198b8642f],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x26128965e26128965e26128965e26128965e, 0x2893ca04e2893ca04e2893ca04e2893ca04e],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x45229148a42211088442a150a854a2512894, 0x44a25128943a1d0e87442211088432190c86],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x369b4da6d3399cce67371b8dc6e33198cc66, 0x381c0e070341a0d068379bcde6f349a4d269],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x0, 0x0],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x0, 0x0],
  #[0x180b4622c180b4622c180b4622c180b4622c, 0x190bc662e190bc662e190bc662e190bc662e],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x25928c04d25928c04d25928c04d25928c04d, 0x2813ca24e2813ca24e2813ca24e2813ca24e],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x0, 0x0],
  #[0x42a150a854221108844b2592c9645a2d168b, 0x44221108843a1d0e8744a251289432190c86],
  #[0x0, 0x0],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x369b4da6d3399cce67371b8dc6e33198cc66, 0x379bcde6f349a4d269381c0e070341a0d068],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x180b4622c180b4622c180b4622c180b4622c, 0x198b8642f198b8642f198b8642f198b8642f],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x26128965f26128965f26128965f26128965f, 0x2893ca04e2893ca04e2893ca04e2893ca04e],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x45229148a42211088442a150a854aa552a95, 0x44a25128943a1d0e87442211088432190c86],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x369b4da6d3399cce67371b8dc6e33198cc66, 0x381c0e070341a0d068379bcde6f349a4d269],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a0d8a4561a],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a],
  #[0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c],
  #[0x180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e, 0x180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e, 0x1b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d06834, 0x1c8e472392190c86432391c8e471b0d86c361c8e472392190c86432391c8e471b0d86c361c8e472392190c86432391c8e471b0d86c361c8e472392190c86432391c8e471b0d86c36, 0x1b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d06834, 0x1c8e472392190c86432391c8e471b0d86c361c8e472392190c86432391c8e471b0d86c361c8e472392190c86432391c8e471b0d86c361c8e472392190c86432391c8e471b0d86c36],
  #[0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a],
  #[0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008],
  #[0x2f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c664, 0x3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f, 0x2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e, 0x271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455, 0x2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e, 0x271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455, 0x2f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c664, 0x3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a0d8a0541a],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a0d880441a],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a0d8904c1a],
  #[0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d],
  #[0x180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e, 0x180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e, 0x1b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d06834, 0x1c8e47239211088442231188c461b0d86c361c8e47239211088442231188c461b0d86c361c8e47239211088442231188c461b0d86c361c8e47239211088442231188c461b0d86c36, 0x1b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d068341b8dc6e371a8d46a351c0e070381a0d06834, 0x1c8e47239211088442231188c461b0d86c361c8e47239211088442231188c461b0d86c361c8e47239211088442231188c461b0d86c361c8e47239211088442231188c461b0d86c36],
  #[0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b],
  #[0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209],
  #[0x2f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c465, 0x3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e, 0x2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e, 0x271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455, 0x2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e, 0x271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455, 0x2f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c465, 0x3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e],
  #[0x0],
  #[0x10080402],
  #[0x0],
  #[0x20100804],
  #[0x0],
  #[0x10080402],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x10080402],
  #[0x8040201],
  #[0x20100804],
  #[0x8040201],
  #[0x10080402],
  #[0x8040201],
  #[0xfffffffff],
  #[0x0],
  #[0x180c0603],
  #[0x0],
  #[0x20100804],
  #[0x0],
  #[0x180c0603],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x180c0603],
  #[0x8040201],
  #[0x20100804],
  #[0x8040201],
  #[0x180c0603],
  #[0x8040201],
  #[0xfffffffff],
  #[0x0],
  #[0x10080402],
  #[0x0],
  #[0x28140a05],
  #[0x0],
  #[0x10080402],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x10080402],
  #[0x8040201],
  #[0x28140a05],
  #[0x8040201],
  #[0x10080402],
  #[0x8040201],
  #[0xfffffffff],
  #[0x0],
  #[0x180c0603],
  #[0x0],
  #[0x28140a05],
  #[0x0],
  #[0x180c0603],
  #[0x0],
  #[0xfffffffff],
  #[0x8040201],
  #[0x180c0603],
  #[0x8040201],
  #[0x28140a05],
  #[0x8040201],
  #[0x180c0603],
  #[0x8040201],
  #[0xfffffffff],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a12],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x25928c24d25928c24d25928c24d25928c24d, 0x2813ca24e2813ca24e2813ca24e2813ca24e],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x42a112e8b42a112e8b42a112e8b42a112e8b, 0x4421d12864421d12864421d12864421d1286],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x5f2f57ebc5f2f57ebc5f2f57ebc5f2f57ebc, 0x673359ecc673359ecc673359ecc673359ecc],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa84828130a84828130a84828130a8482813],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x25928985e25928985e25928985e25928985e, 0x2813ca24e2813ca24e2813ca24e2813ca24e],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x42a112c8b42a112c8b42a112c8b42a112c8b, 0x44a19108744a19108744a19108744a191087],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x5f2f57ebc5f2f57ebc5f2f57ebc5f2f57ebc, 0x673359ecc673359ecc673359ecc673359ecc],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a12],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x25928c04d25928c04d25928c04d25928c04d, 0x28938a04f28938a04f28938a04f28938a04f],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x42a11149442a11149442a11149442a111494, 0x4421d12864421d12864421d12864421d1286],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x5f2f57ebc5f2f57ebc5f2f57ebc5f2f57ebc, 0x673359ecc673359ecc673359ecc673359ecc],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x803c220e0803c220e0803c220e0803c220e, 0xa84828130a84828130a84828130a8482813],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x25928985f25928985f25928985f25928985f, 0x28938a04f28938a04f28938a04f28938a04f],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x42a11149542a11149542a11149542a111495, 0x44a19108744a19108744a19108744a191087],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x5f2f57ebc5f2f57ebc5f2f57ebc5f2f57ebc, 0x673359ecc673359ecc673359ecc673359ecc],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x0, 0x0],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x0, 0x0],
  #[0x180b4622c180b4622c180b4622c180b4622c, 0x190bc662e190bc662e190bc662e190bc662e],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x25928c24d25928c24d25928c24d25928c24d, 0x2813ca24e2813ca24e2813ca24e2813ca24e],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x0, 0x0],
  #[0x51a8166a951a8166a951a8166a951a8166a9, 0x522894aa1522894aa1522894aa1522894aa1],
  #[0x0, 0x0],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x5f2f57ebc5f2f57ebc5f2f57ebc5f2f57ebc, 0x673359ecc673359ecc673359ecc673359ecc],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x180b4622c180b4622c180b4622c180b4622c, 0x198b8642f198b8642f198b8642f198b8642f],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x20100804020100804020100804020100804, 0x20100804020100804020100804020100804],
  #[0x26128965e26128965e26128965e26128965e, 0x2893ca04e2893ca04e2893ca04e2893ca04e],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x51a8164a951a8164a951a8164a951a8164a9, 0x52a8548a252a8548a252a8548a252a8548a2],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x5faf57cbc5faf57cbc5faf57cbc5faf57cbc, 0x67b359ccc67b359ccc67b359ccc67b359ccc],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x0, 0x0],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x0, 0x0],
  #[0x180b4622c180b4622c180b4622c180b4622c, 0x190bc662e190bc662e190bc662e190bc662e],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x25928c04d25928c04d25928c04d25928c04d, 0x28938a04f28938a04f28938a04f28938a04f],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x0, 0x0],
  #[0x51a814cae51a814cae51a814cae51a814cae, 0x522894aa1522894aa1522894aa1522894aa1],
  #[0x0, 0x0],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x5f2f57ebc5f2f57ebc5f2f57ebc5f2f57ebc, 0x673359ecc673359ecc673359ecc673359ecc],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x180b4622c180b4622c180b4622c180b4622c, 0x198b8642f198b8642f198b8642f198b8642f],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x28140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05],
  #[0x26128965f26128965f26128965f26128965f, 0x28138a24f28138a24f28138a24f28138a24f],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x51a814caf51a814caf51a814caf51a814caf, 0x52a8548a252a8548a252a8548a252a8548a2],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x5faf57cbc5faf57cbc5faf57cbc5faf57cbc, 0x67b359ccc67b359ccc67b359ccc67b359ccc],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x20100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804, 0x20100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804, 0x20100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804, 0x20100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804, 0x20100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804, 0x20100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804, 0x20100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804, 0x20100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a0d884461a],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620],
  #[0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c],
  #[0x180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e, 0x180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e, 0x1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a, 0x2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c, 0x1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a, 0x2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c],
  #[0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a],
  #[0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06],
  #[0x2f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c664, 0x3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f, 0x279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654, 0x2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f, 0x279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654, 0x2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f, 0x2f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c6642f9849a4c31990964a26930be6125928c664, 0x3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f3212c94632617cc24d2518cc84b30934985f],
  #[0x28140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05, 0x28140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c8583017, 0x110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c85830170c8583017, 0x110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620110683620],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620],
  #[0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d],
  #[0x180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e, 0x180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c180c06030168b45a2d188c46231160b0582c, 0x190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e190c86432178bc5e2f198cc6633170b85c2e, 0x1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a, 0x2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c, 0x1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a1f0f87c3e1d8ec763b1f8fc7e3f1d0e8743a, 0x2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c2010080401e8f47a3d2090482411e0f0783c],
  #[0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b],
  #[0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07],
  #[0x2f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c465, 0x3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e, 0x271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455, 0x2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e, 0x271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455271409e5129154a654279449c5029950a455, 0x2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e2a94ca85228938a04f2a148aa532813ca24e, 0x2f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c4652f1809a4c31194964a26930bc6025928c465, 0x3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e3292c946226178c04d25188ca4b30134985e],
  #[0x0, 0x0],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x0, 0x0],
  #[0x3699cdc663699cdc663699cdc663699cdc66, 0x379a4e068379a4e068379a4e068379a4e068],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x42a112e8b42a112e8b42a112e8b42a112e8b, 0x4421d12864421d12864421d12864421d1286],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x0, 0x0],
  #[0x51a8166a951a8166a951a8166a951a8166a9, 0x522894aa1522894aa1522894aa1522894aa1],
  #[0x0, 0x0],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x5f2f57ebc5f2f57ebc5f2f57ebc5f2f57ebc, 0x673359ecc673359ecc673359ecc673359ecc],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x3699cdc663699cdc663699cdc663699cdc66, 0x381a0de69381a0de69381a0de69381a0de69],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x10080402010080402010080402010080402, 0x10080402010080402010080402010080402],
  #[0x452110a94452110a94452110a94452110a94, 0x44a1d108644a1d108644a1d108644a1d1086],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x51a8164a951a8164a951a8164a951a8164a9, 0x52a8548a252a8548a252a8548a252a8548a2],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x5faf57cbc5faf57cbc5faf57cbc5faf57cbc, 0x67b359ccc67b359ccc67b359ccc67b359ccc],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x0, 0x0],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x0, 0x0],
  #[0x3699cdc663699cdc663699cdc663699cdc66, 0x379a4e068379a4e068379a4e068379a4e068],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x42a112c8b42a112c8b42a112c8b42a112c8b, 0x44a19108744a19108744a19108744a191087],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x0, 0x0],
  #[0x5328146ae5328146ae5328146ae5328146ae, 0x52a8948a152a8948a152a8948a152a8948a1],
  #[0x0, 0x0],
  #[0x381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e07],
  #[0x5f2f57ebc5f2f57ebc5f2f57ebc5f2f57ebc, 0x673359ecc673359ecc673359ecc673359ecc],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x48241209048241209048241209048241209, 0x48241209048241209048241209048241209],
  #[0x5028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x3699cdc663699cdc663699cdc663699cdc66, 0x381a0de69381a0de69381a0de69381a0de69],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c0603],
  #[0x452110a95452110a95452110a95452110a95, 0x442191287442191287442191287442191287],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x5328146af5328146af5328146af5328146af, 0x522854aa2522854aa2522854aa2522854aa2],
  #[0x8040201008040201008040201008040201, 0x8040201008040201008040201008040201],
  #[0x30180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06],
  #[0x5faf57cbc5faf57cbc5faf57cbc5faf57cbc, 0x67b359ccc67b359ccc67b359ccc67b359ccc],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x40201008040201008040201008040201008, 0x40201008040201008040201008040201008],
  #[0x582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b],
  #[0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402, 0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402, 0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402, 0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402, 0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402, 0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402, 0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402, 0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xd8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xd8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a0d8944e1a],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620],
  #[0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c, 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c],
  #[0x25928da4d25928ce4d25928dc4d25928cc4d25928da4d25928ce4d25928dc4d25928cc4d25928da4d25928ce4d25928dc4d25928cc4d25928da4d25928ce4d25928dc4d25928cc4d, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x2c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb256, 0x3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e, 0x25928f84d25928ea4d25928fa4d25928e84d25928f84d25928ea4d25928fa4d25928e84d25928f84d25928ea4d25928fa4d25928e84d25928f84d25928ea4d25928fa4d25928e84d, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x2c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb256, 0x3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e],
  #[0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008],
  #[0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06],
  #[0x25928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c664, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x29154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a654, 0x2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d, 0x25928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c66425928c664, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x29154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a65429154a654, 0x2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d2617cc24d],
  #[0x180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603, 0x180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xa84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a8482813, 0x130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xa84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a8482813, 0x130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624130683624],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a8482813, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a84828130a8482813, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421118804421],
  #[0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d, 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d],
  #[0x25928986d25928986725928986e25928986625928986d25928986725928986e25928986625928986d25928986725928986e25928986625928986d25928986725928986e259289866, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x2c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb256, 0x3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e, 0x25928987c25928987525928987d25928987425928987c25928987525928987d25928987425928987c25928987525928987d25928987425928987c25928987525928987d259289874, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x2c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb256, 0x3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e],
  #[0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209],
  #[0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07],
  #[0x25928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c465, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x29950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a455, 0x30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e, 0x25928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c46525928c465, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x29950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a45529950a455, 0x30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e30134985e],
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  #[0x180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c, 0x1b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d47034, 0x190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e, 0x1c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e36, 0x180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c, 0x1b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d47034, 0x190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e, 0x1c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e361c90c8e36],
  #[0x180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c, 0x190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e, 0x1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a, 0x200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c, 0x180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c, 0x190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e190bc662e, 0x1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a, 0x200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c200f4823c],
  #[0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a, 0x5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a],
  #[0x25928da4d25928ce4d25928dc4d25928cc4d25928da4d25928ce4d25928dc4d25928cc4d25928da4d25928ce4d25928dc4d25928cc4d25928da4d25928ce4d25928dc4d25928cc4d, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x2c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb256, 0x3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e, 0x25928f84d25928ea4d25928fa4d25928e84d25928f84d25928ea4d25928fa4d25928e84d25928f84d25928ea4d25928fa4d25928e84d25928f84d25928ea4d25928fa4d25928e84d, 0x2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e2813ca24e, 0x2c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb2562c15cb256, 0x3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e3017cc25e],
  #[0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008, 0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008],
  #[0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06, 0x30180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06],
  #[0x26128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c264, 0x2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e, 0x28154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a254, 0x2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d, 0x26128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c26426128c264, 0x2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e, 0x28154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a25428154a254, 0x2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d2597cc64d],
  #[0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201, 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201, 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201, 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201, 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201, 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201, 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201, 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201],
  #[0x180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c, 0x1b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d47034, 0x198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f, 0x230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242, 0x180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c, 0x1b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d470341b8d47034, 0x198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f, 0x230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242230d87242],
  #[0x180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c, 0x198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f, 0x1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a, 0x208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d, 0x180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c180b4622c, 0x198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f198b8642f, 0x1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a1f0ec7e3a, 0x208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d208f0803d],
  #[0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b, 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b0582c160b],
  #[0x26128966d26128966726128966e26128966626128966d26128966726128966e26128966626128966d26128966726128966e26128966626128966d26128966726128966e261289666, 0x2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e, 0x2c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb056, 0x3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e, 0x26128967c26128967526128967d26128967426128967c26128967526128967d26128967426128967c26128967526128967d26128967426128967c26128967526128967d261289674, 0x2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e2893ca04e, 0x2c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb0562c95cb056, 0x3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e3097cc05e],
  #[0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209, 0x48241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209048241209],
  #[0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07],
  #[0x26128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c065, 0x2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e, 0x28950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a055, 0x31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e, 0x26128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c06526128c065, 0x2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e2913ca64e, 0x28950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a05528950a055, 0x31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e31134965e],
  #[0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8e4721a0d9cce61a0d9cce61a0d8d86c1a0d8e4721a0daf17c1a0db01861a0d8d86c1a0d8e4721a0db118e1a0db25961a0d8d86c1a0d8e4721a0d9b0d81a0d9b0d81a0d8d86c1a0d8e4721a0d9cce61a0d9cce61a0d8d86c1a0d8e4721a0daf17c1a0db01861a0d8d86c1a0d8e4721a0db118e1a0db25961a0d8d86c1a0d8e4721a0d9b0d81a0d9b0d81a0d8d86c1a0d8e4721a0d9cce61a0d9cce61a0d8d86c1a0d8e4721a0daf17c1a0db01861a0d8d86c1a0d8e4721a0db118e1a0db25961a0d8d86c1a0d8e4721a0d9b0d81a0d9b0d81a0d8d86c1a0d8e4721a0d9cce61a0d9cce61a0d8d86c1a0d8e4721a0daf17c1a0db01861a0d8d86c1a0d8e4721a0db118e1a0db25961a0d8d86c1a0d8e4721a0d9b0d81a0d9b0d81a0d8d86c1a, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24, 0x150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24, 0x150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24, 0x150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24, 0x150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a0d8c8641a0d8bc5e1a0d8cc661a0d8b85c1a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd8e4721a0da09041a0da09041a0d8d86c1a0d8e4721a0d9ecf61a0d9ecf61a0d8d86c1a0d8e4721a0da0d061a0da0d061a0d8d86c1a0d8e4721a0d9e8f41a0d9e8f41a0d8d86c1a0d8e4721a0da09041a0da09041a0d8d86c1a0d8e4721a0d9ecf61a0d9ecf61a0d8d86c1a0d8e4721a0da0d061a0da0d061a0d8d86c1a0d8e4721a0d9e8f41a0d9e8f41a0d8d86c1a0d8e4721a0da09041a0da09041a0d8d86c1a0d8e4721a0d9ecf61a0d9ecf61a0d8d86c1a0d8e4721a0da0d061a0da0d061a0d8d86c1a0d8e4721a0d9e8f41a0d9e8f41a0d8d86c1a0d8e4721a0da09041a0da09041a0d8d86c1a0d8e4721a0d9ecf61a0d9ecf61a0d8d86c1a0d8e4721a0da0d061a0da0d061a0d8d86c1a0d8e4721a0d9e8f41a0d9e8f41a0d8d86c1a, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24, 0x150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24, 0x150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a0d900801a0d8f47a1a0d904821a0d8f0781a, 0x803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e0803c220e, 0xa04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a120a04c2a12, 0xc05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c32160c05c3216, 0xd920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a0d920901a0d9148a1a0d924921a0d910881a, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24, 0x150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628, 0xf0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c0f0743e1c, 0x110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620110844620, 0x130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24130944e24, 0x150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628150a45628]
]

private def mainColumnWords : Array Nat := #[
  0x800000004000201000000804000200ff018000004000200010000800040002000001,
  0x800000400020001000080004000200000100803fc05fe0200017f808000400030000
]


private def mainCols : Fin 2 → Vec 4 :=
  decodedCols mainColumnWords[0]! mainColumnWords[1]!

private def targetCols := branchColumns (256 : F) (1 : Fin 9)

private def cutCode (i : ℕ) : ℕ :=
  read cutWords[i / 16]! 16 (i % 16)

private def cuts : Finset (Cut 3) :=
  ((List.range 436).map fun i => decodeCut (cutCode i)).toFinset

private theorem point_xor4 : ∀ i j : Fin 16,
    point (n := 4) (i.val ^^^ j.val) = point i.val + point j.val := by decide +kernel

private theorem point_xor_lt : ∀ i j : Fin 16, i.val ^^^ j.val < 16 := by decide +kernel

private theorem factor_correct : ∀ (m i : Fin 16) (p : Fin 4),
    (256 : F) ^ ((p.val + 2 * (if (0x6996 : ℕ).testBit (m.val &&& i.val) then 1 else 0)) % 4) =
      (256 : F) ^ p.val * (-1 : F) ^ (dotProduct (point (n := 4) m.val) (point i.val)).val := by
  decide +kernel

private def fixedCheck (code word : ℕ) : Bool :=
  (List.range 16).all fun i =>
    let left := digit word i
    let right := digit word (i ^^^ read code 4 0)
    if left < 4 then
      right < 4 && left ==
        (right + read code 2 4 + 2 * (if (0x6996 : ℕ).testBit (read code 4 1 &&& i) then 1 else 0)) % 4
    else 4 ≤ right

private theorem phase_product : ∀ (left right : Fin 8) (p : Fin 4) (neg : Fin 2),
    (if left.val < 4 then right.val < 4 ∧ left.val = (right.val + p.val + 2 * neg.val) % 4
      else 4 ≤ right.val) →
      (256 : F) ^ ((p.val + 2 * neg.val) % 4) * phaseValue right.val = phaseValue left.val := by
  decide +kernel

private theorem fixed_sound {code word : ℕ} (h : fixedCheck code word = true)
    (u : Ket F 4) (a : F) (hu : sample u = a • ray word) :
    O2M2.pauliLinear 256 (decodeCut code).label.1 (decodeCut code).label.2 u = u := by
  apply sample_injective
  funext i
  let s : Fin 16 := ⟨read code 4 0, Nat.mod_lt _ (by decide)⟩
  let m : Fin 16 := ⟨read code 4 1, Nat.mod_lt _ (by decide)⟩
  let p : Fin 4 := ⟨read code 2 4, Nat.mod_lt _ (by decide)⟩
  let j : Fin 16 := ⟨i.val ^^^ s.val, point_xor_lt i s⟩
  let neg : Fin 2 := ⟨if (0x6996 : ℕ).testBit (m.val &&& i.val) then 1 else 0, by split <;> decide⟩
  have hformula := factor_correct m i p
  have hi := congrFun hu i
  have hj := congrFun hu j
  simp only [sample_apply, Pi.smul_apply, smul_eq_mul, ray] at hi hj
  simp only [sample_apply, O2M2.pauliLinear, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hp : (decodeCut code).label.2.val = p.val :=
    ZMod.val_natCast_of_lt p.isLt
  rw [hp]
  change ((256 : F)^p.val * (-1 : F) ^ (dotProduct (point (n := 4) m.val)
    (point i.val)).val) * u (point i.val + point s.val) = u (point i.val)
  rw [← point_xor4 i s, ← hformula]
  change (256 : F)^((p.val + 2 * neg.val) % 4) * u (point j.val) = u (point i.val)
  rw [hi, hj, ← mul_left_comm]
  congr 1
  let l : Fin 8 := ⟨digit word i.val, Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨digit word j.val, Nat.mod_lt _ (by decide)⟩
  apply phase_product l r p neg
  have hx := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  dsimp only [fixedCheck, s, l, r, m, p, j, neg] at hx ⊢
  by_cases hlt : digit word i.val < 4
  · rw [ite_eq_left hlt] at hx ⊢
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1,
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp hx).2⟩
  · rw [ite_eq_right hlt] at hx ⊢
    exact of_decide_eq_true hx

/-- Each chart entry carries a fixing measurement or reduces to a surviving ray. -/
private def checkPruningWord (chart index cross linear : ℕ) : Bool :=
  let c := chartTable[chart]!
  let word := chartWord c.1 c.2 linear cross
  let witness := read (pruningWitnesses[chart]!)[index]! 9 linear
  if witness < 436 then fixedCheck (cutCode witness) word
  else survivorWords.toList.contains (normalizeDigits 4 word)

private def checkChart (chart : ℕ) : Bool :=
  let c := chartTable[chart]!
  (List.range (2 ^ (c.1 * (c.1-1) / 2))).all fun cross =>
    (List.range (4 ^ c.1)).all (checkPruningWord chart cross cross)

private theorem chartTable_ok : (charts 4).toArray = chartTable := by decide +kernel

private theorem chartTable_size : chartTable.size = 721 := by decide +kernel

private theorem mainColumns_ok (b : Fin 2) (i : Fin 16) :
    mainCols b i = sample (targetCols b) i := by
  revert b i
  decide +kernel

private theorem mainColumn_eq : mainCols = sample ∘ targetCols := by
  funext b i
  exact mainColumns_ok b i

private def repCheck (d : RepData_B1) : Bool :=
  let i : Fin 8 := ⟨d.firstRow % 8, Nat.mod_lt _ (by decide)⟩
  let j : Fin 8 := ⟨d.secondRow % 8, Nat.mod_lt _ (by decide)⟩
  let cols := repCols d
  decide (cols 0 i * cols 1 j ≠ cols 0 j * cols 1 i) &&
    pencilCheck cols d.pencil [] atlasThree

private def searchWord (table : WordTable_B1) (word : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, start, stop =>
    let mid := (start+stop)/2
    if mid < table.size then
      let entry := table.get mid
      if entry == word then true
      else if entry < word then searchWord table word fuel (mid+1) stop
      else searchWord table word fuel start mid
    else false

private theorem searchWord_sound {table : WordTable_B1} {word : ℕ} (fuel start stop : ℕ)
    (h : searchWord table word fuel start stop = true) : word ∈ table.toList := by
  induction fuel generalizing start stop with
  | zero => contradiction
  | succ fuel ih =>
    simp only [searchWord] at h
    split at h
    · rename_i hm
      split at h
      · rename_i he
        exact List.mem_map.mpr ⟨_, List.mem_range.mpr hm, beq_iff_eq.mp he⟩
      · split at h <;> exact ih _ _ h
    · contradiction

private theorem atlasThree_ok :
    (atlasNormalized 3).all (fun word => searchWord atlasThree word 12 0 atlasThree.size) = true := by
  decide +kernel

private theorem atlasThree_complete {u : Ket F 3} (hu : u ∈ quadraticRays 3) :
    ∃ word ∈ atlasThree.toList, ∃ a : F, a ≠ 0 ∧ sample u = a • ray word := by
  obtain ⟨chart, hc, word, hw, hu⟩ := atlas_words (by decide) hu
  refine ⟨normalizeDigits 3 word, ?_, ?_⟩
  · exact searchWord_sound 12 0 _ (List.all_eq_true.mp atlasThree_ok _
      (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, hc, hw⟩)))
  · rw [hu]
    exact normalized_ray word

private theorem pencil_first {n : ℕ} {cols : Fin 2 → Vec n} {p : Pencil_B1}
    {extra : List ℕ} {words : WordTable_B1} (hc : pencilCheck cols p extra words = true) :
    (∀ b, form p.first (cols b) = 0) ∧
    (∀ w ∈ extra, form p.first (ray (n := n) w) = 0 ∧ form p.second (ray (n := n) w) = 0) ∧
    (∀ w ∈ words.toList, form p.first (ray (n := n) w) ≠ 0) := by
  unfold pencilCheck at hc
  have hp := (Bool.and_eq_true_iff.mp hc).1
  have hrows := (Bool.and_eq_true_iff.mp hc).2
  have ⟨hvanish, hextra⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1
  have hm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).2).1
  obtain ⟨h0, h1, _, _⟩ := of_decide_eq_true hvanish
  refine ⟨Fin.forall_fin_two.mpr ⟨h0, h1⟩, ?_, ?_⟩
  · intro w hw
    obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hextra _ hw)
    rw [← dot_eq n, ← dot_eq n]
    exact ⟨beq_iff_eq.mp hf, beq_iff_eq.mp hg⟩
  · intro w hw
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hw
    have hi := List.mem_range.mp hi
    obtain ⟨row, hr, hir⟩ := bucket_member p _ i (of_decide_eq_true hm) hi
    have hx := List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows _ hr)).1) i hir
    have hne := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx).1).2
    rw [dot_eq, he] at hne
    exact hne

private theorem spanning_anchors {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {k : ℕ} (pool : Set V) (columns : Fin 2 → V) (hcols : LinearIndependent K columns) (atoms : Finset V) (hcard : atoms.card ≤ k) (hpool : (↑atoms : Set V) ⊆ pool) (hspan : ∀ b, columns b ∈ Submodule.span K (↑atoms : Set V)) :
    ∃ (r : ℕ) (anchors : Fin r → V),
  2 + r ≤ k ∧ (∀ j, anchors j ∈ atoms) ∧
  let W := Submodule.span K (Set.range columns ∪ Set.range anchors)
  W = Submodule.span K (↑atoms : Set V) ∧
  Module.finrank K W = 2 + r ∧ Submodule.span K (pool ∩ (W : Set V)) = W := by
  classical
  let Vspan := Submodule.span K (↑atoms : Set V)
  let plane := Submodule.span K (Set.range columns)
  let projection := plane.mkQ
  let images := projection '' (↑atoms : Set V)
  let r := Module.finrank K (Submodule.span K images)
  have hplaneV : plane ≤ Vspan := Submodule.span_le.mpr (Set.range_subset_iff.mpr hspan)
  have hker : LinearMap.ker projection = plane := plane.ker_mkQ
  have hmapV : Vspan.map projection = Submodule.span K images := Submodule.map_span _ _
  obtain ⟨projected, hprojected, hprojectedSpan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K images
  change ∀ index, ∃ atom ∈ atoms, projection atom = projected index at hprojected
  choose anchors hanchors hprojection using hprojected
  let W := Submodule.span K (Set.range columns ∪ Set.range anchors)
  have hplaneW : plane ≤ W := Submodule.span_mono Set.subset_union_left
  have hWV : W ≤ Vspan := Submodule.span_le.mpr <|
    Set.union_subset (Set.range_subset_iff.mpr hspan)
      (Set.range_subset_iff.mpr fun index => Submodule.subset_span (hanchors index))
  have hmapW : W.map projection = Vspan.map projection := by
    refine le_antisymm (Submodule.map_mono hWV) ?_
    rw [hmapV, ← hprojectedSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨index, rfl⟩
    exact Submodule.mem_map.mpr
      ⟨anchors index, Submodule.subset_span (Or.inr (Set.mem_range_self index)), hprojection index⟩
  have hWEq : W = Vspan := by
    have hkerW : LinearMap.ker projection ≤ W := hker.symm ▸ hplaneW
    have hkerV : LinearMap.ker projection ≤ Vspan := hker.symm ▸ hplaneV
    calc
      W = (W.map projection).comap projection := (Submodule.comap_map_eq_self hkerW).symm
      _ = (Vspan.map projection).comap projection := congrArg (Submodule.comap projection) hmapW
      _ = Vspan := Submodule.comap_map_eq_self hkerV
  have hdimPlane : Module.finrank K plane = 2 := by
    simpa [plane] using finrank_span_eq_card hcols
  have hdimKer : Module.finrank K (LinearMap.ker (projection.domRestrict Vspan)) = 2 := by
    rw [LinearMap.ker_domRestrict, hker]
    exact (Submodule.comapSubtypeEquivOfLe hplaneV).finrank_eq.trans hdimPlane
  have hdimV : Module.finrank K Vspan = 2 + r := by
    have hdim := (projection.domRestrict Vspan).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, hmapV, hdimKer, Nat.add_comm] at hdim
    exact hdim.symm
  refine ⟨r, anchors, ?_, hanchors, hWEq, ?_, ?_⟩
  · rw [← hdimV]
    exact (finrank_span_finset_le_card (R := K) atoms).trans hcard
  · change Module.finrank K W = 2 + r
    rw [hWEq, hdimV]
  · change Submodule.span K (pool ∩ (W : Set V)) = W
    rw [hWEq]
    exact le_antisymm (Submodule.span_le.mpr Set.inter_subset_right)
      (Submodule.span_mono fun _ hAtom => ⟨hpool hAtom, Submodule.subset_span hAtom⟩)

private theorem obstruction {n k : ℕ} (words : WordTable_B1) (cols : Fin 2 → Vec n)
    (hind : LinearIndependent F cols) (p : Pencil_B1) (hc : pencilCheck cols p [] words = true)
    (hk : k ≤ 4)
    (extraPencil : ∀ w ∈ words.toList, k = 4 →
      ∃ q : Pencil_B1, ∃ more : WordTable_B1, more.toList = words.toList.erase w ∧
        pencilCheck cols q [w] more = true) :
    ¬ coversVec words.toList cols k := by
  classical
  rintro ⟨atoms, hcard, hpool, hspan⟩
  let pool : Set (Vec n) := {v | ∃ w ∈ words.toList, ∃ a : F, a ≠ 0 ∧ v = a • ray w}
  obtain ⟨r, a, hr, ha, hW, hdim, _⟩ :=
    spanning_anchors pool cols hind atoms hcard hpool hspan
  let W := Submodule.span F (Set.range cols ∪ Set.range a)
  have hdim' : Module.finrank F (Submodule.span F (↑atoms : Set (Vec n))) = 2 + r := by
    rw [← hW]
    exact hdim
  obtain ⟨hc0, _, hn⟩ := pencil_first hc
  have reference (j : Fin r) : form p.first (a j) ≠ 0 := by
    obtain ⟨w, hw, s, hs, he⟩ := hpool (ha j)
    rw [he, map_smul, smul_eq_mul]
    exact mul_ne_zero hs (hn w hw)
  have hpos : r ≠ 0 := by
    intro hz
    have hne : atoms.Nonempty := by
      by_contra h
      have he : atoms = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [he, Finset.coe_empty, Submodule.span_empty, finrank_bot, hz] at hdim'
      omega
    obtain ⟨u, hu⟩ := hne
    have hle : W ≤ (form p.first).ker := by
      apply Submodule.span_le.mpr
      rintro _ (⟨b, rfl⟩ | ⟨j, _⟩)
      · exact hc0 b
      · have hj := j.isLt
        omega
    obtain ⟨w, hw, s, hs, rfl⟩ := hpool hu
    have hmem : s • ray w ∈ W := by
      change _ ∈ Submodule.span F (Set.range cols ∪ Set.range a)
      rw [hW]
      exact Submodule.subset_span hu
    have hv := LinearMap.mem_ker.mp (hle hmem)
    rw [map_smul, smul_eq_mul] at hv
    exact (mul_ne_zero hs (hn w hw)) hv
  have hr' : r = 1 ∨ r = 2 := by omega
  rcases hr' with hr' | hr'
  · let j : Fin r := ⟨0, by omega⟩
    let as : Fin 2 → Option (Vec n) := ![some (a j), none]
    apply pencil_sound cols p [] words hc atoms hspan (fun v hv => by simpa using hpool hv) (by simp; omega) as
    · rw [← hW]
      apply Submodule.span_mono
      rintro _ (hcol | ⟨i, rfl⟩)
      · exact Or.inl hcol
      · have he : i = j := Fin.ext (by omega)
        rw [he]
        exact Or.inr ⟨0, rfl⟩
    · exact ⟨a j, rfl, reference j⟩
    · intro v hv
      change none = some v at hv
      contradiction
  · let j : Fin r := ⟨0, by omega⟩
    let l : Fin r := ⟨1, by omega⟩
    obtain ⟨w, hw, s, hs, he⟩ := hpool (ha j)
    obtain ⟨q, more, hmore, hq⟩ := extraPencil w hw (by omega)
    obtain ⟨hq0, hqkill, hqnonzero⟩ := pencil_first hq
    let as : Fin 2 → Option (Vec n) := ![some (a l), some (a j)]
    have hgen : Submodule.span F (↑atoms : Set (Vec n)) ≤
        Submodule.span F (Set.range cols ∪ {v | ∃ b, as b = some v}) := by
      rw [← hW]
      apply Submodule.span_mono
      rintro _ (hcol | ⟨i, rfl⟩)
      · exact Or.inl hcol
      · have hi : i = j ∨ i = l := by
          have hi := i.isLt
          simp only [Fin.ext_iff, j, l]
          omega
        rcases hi with rfl | rfl
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inr ⟨0, rfl⟩
    have hqj : form q.first (a j) = 0 ∧ form q.second (a j) = 0 := by
      obtain ⟨hf, hg⟩ := hqkill w (by simp)
      simp only [he, map_smul, hf, hg, smul_zero, and_self]
    have hrep : ∀ v ∈ atoms, ∃ z ∈ [w] ++ more.toList, ∃ c : F, c ≠ 0 ∧ v = c • ray z := by
      intro v hv
      obtain ⟨z, hz, c, hc, he⟩ := hpool hv
      refine ⟨z, ?_, c, hc, he⟩
      by_cases hzw : z = w
      · simp [hzw]
      · exact List.mem_append_right _ (hmore.symm ▸ (List.mem_erase_of_ne hzw).mpr hz)
    have hqref : form q.first (a l) ≠ 0 := by
      by_contra h
      have hl : form q.first (a l) = 0 := h
      have hle : W ≤ (form q.first).ker := by
        apply Submodule.span_le.mpr
        rintro _ (⟨b, rfl⟩ | ⟨i, rfl⟩)
        · exact hq0 b
        · have hi : i = j ∨ i = l := by
            have hi := i.isLt
            simp only [Fin.ext_iff, j, l]
            omega
          rcases hi with rfl | rfl
          · exact hqj.1
          · exact hl
      have hsmall : Submodule.span F (↑atoms : Set (Vec n)) ≤ raySpan [w] := by
        apply Submodule.span_le.mpr
        intro u hu
        have hmem : u ∈ W := by
          change _ ∈ Submodule.span F (Set.range cols ∪ Set.range a)
          rw [hW]
          exact Submodule.subset_span hu
        obtain ⟨z, hz, c, hc, rfl⟩ := hrep u hu
        rcases List.mem_append.mp hz with hz | hz
        · exact (raySpan _).smul_mem _ (ray_mem_span hz)
        · have hv := LinearMap.mem_ker.mp (hle hmem)
          rw [map_smul, smul_eq_mul] at hv
          exact (mul_ne_zero hc (hqnonzero _ hz) hv).elim
      have hle' := (Submodule.finrank_mono hsmall).trans (raySpan_rank (n := n) [w])
      simp at hle'
      omega
    apply pencil_sound cols q [w] more hq atoms hspan hrep (by simp; omega) as hgen
    · exact ⟨a l, rfl, hqref⟩
    · intro v hv
      change some (a j) = some v at hv
      rw [← Option.some.inj hv]
      exact hqj

private theorem final_base_checked : pencilCheck mainCols finalBasePencil [] survivorWords = true := by
  decide +kernel

private theorem final_checked (i : Fin 32) :
    (survivorOthers[i.val]!).toList = survivorWords.toList.erase (survivorWords.get i.val) ∧
    pencilCheck mainCols finalPencils[i.val]! [survivorWords.get i.val]
      survivorOthers[i.val]! = true := by
  revert i
  decide +kernel

private theorem main_obstruction : ¬ coversVec survivorWords.toList mainCols 4 := by
  apply obstruction survivorWords mainCols (independent mainCols 0 1 (by decide))
    finalBasePencil final_base_checked (by decide)
  intro w hw _
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hw
  have hi := List.mem_range.mp hi
  refine ⟨finalPencils[i]!, survivorOthers[i]!, ?_, ?_⟩ <;> rw [← he]
  · exact (final_checked ⟨i, hi⟩).1
  · exact (final_checked ⟨i, hi⟩).2

private theorem pruning_complete {u : Ket F 4}
    (hu : u ∈ quadraticRays 4)
    (hn : ∀ cut ∈ cuts, O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u)
    (hchecked : ∀ i < chartTable.size, checkChart i = true) :
    ∃ word ∈ survivorWords.toList, ∃ a : F, a ≠ 0 ∧ sample u = a • ray word := by
  obtain ⟨chart, hc, word, hw, he⟩ := atlas_words (by decide) hu
  obtain ⟨i, hi, hci⟩ := Array.getElem_of_mem (show chart ∈ chartTable from by
    rw [← chartTable_ok]
    simpa using hc)
  have hci' : chartTable[i]! = chart := (getElem!_pos chartTable i hi).trans hci
  obtain ⟨cross, hcross, hword⟩ := List.mem_flatMap.mp hw
  obtain ⟨linear, hlin, hword'⟩ := List.mem_map.mp hword
  subst word
  have hh := hchecked i hi
  unfold checkChart at hh
  rw [hci'] at hh
  have h := List.all_eq_true.mp (List.all_eq_true.mp hh _ hcross) _ hlin
  unfold checkPruningWord at h
  rw [hci'] at h
  let index := read (pruningWitnesses[i]!)[cross]! 9 linear
  let raw := chartWord chart.1 chart.2 linear cross
  change (if index < 436 then fixedCheck (cutCode index) raw
    else survivorWords.toList.contains (normalizeDigits 4 raw)) = true at h
  by_cases hwit : index < 436
  · rw [ite_eq_left hwit] at h
    exfalso
    have hcut : decodeCut (cutCode index) ∈ cuts :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_range.mpr hwit))
    exact hn _ hcut (fixed_sound h u 1 (by simpa using he))
  · rw [ite_eq_right hwit] at h
    refine ⟨_, List.contains_iff_mem.mp h, ?_⟩
    rw [he]
    exact normalized_ray _

private def checkChartBlock (block : ℕ) : Bool :=
  (List.range 16).all fun off => checkChart (block * 16 + off)

private def checkFullBlock (block : ℕ) : Bool :=
  (List.range 2).all fun off =>
    (List.range 256).all (checkPruningWord 720 (block * 2 + off) (block * 2 + off))

private theorem charts_checked (i : ℕ) (hi : i < chartTable.size)
    (hb : ∀ block : Fin 45, checkChartBlock block.val = true)
    (hf : ∀ block : Fin 32, checkFullBlock block.val = true) : checkChart i = true := by
  rw [chartTable_size] at hi
  by_cases h : i < 720
  · have hc := List.all_eq_true.mp (hb ⟨i / 16, by omega⟩) (i % 16) (List.mem_range.mpr (by omega))
    change checkChart (i / 16 * 16 + i % 16) = true at hc
    rwa [show i / 16 * 16 + i % 16 = i by omega] at hc
  · have he : i = 720 := by omega
    subst i
    change (List.range 64).all (fun cross => (List.range 256).all (checkPruningWord 720 cross cross)) = true
    apply List.all_eq_true.mpr
    intro cross hm
    have hcross := List.mem_range.mp hm
    have hc := List.all_eq_true.mp (hf ⟨cross / 2, by omega⟩) (cross % 2) (List.mem_range.mpr (by omega))
    change (List.range 256).all (checkPruningWord 720 (cross / 2 * 2 + cross % 2)
      (cross / 2 * 2 + cross % 2)) = true at hc
    rwa [show cross / 2 * 2 + cross % 2 = cross by omega] at hc

/-- The generators are the two adjacent swaps, X on bit zero, and S and S⁻¹ on bit zero. -/
private def gateSource (gate : Fin 5) (i : Fin 8) : Fin 8 :=
  if gate = 0 then
    ⟨((i.val &&& 4) + 2 * (i.val &&& 1) + (i.val >>> 1 &&& 1)) % 8,
      Nat.mod_lt _ (by decide)⟩
  else if gate = 1 then
    ⟨((i.val &&& 1) + 2 * (i.val &&& 2) + (i.val >>> 1 &&& 2)) % 8,
      Nat.mod_lt _ (by decide)⟩
  else if gate = 2 then ⟨(i.val ^^^ 1) % 8, Nat.mod_lt _ (by decide)⟩
  else i

private def gatePhase (gate : Fin 5) (i : Fin 8) : ℕ :=
  if gate = 3 then i.val % 2 else if gate = 4 then 3 * (i.val % 2) else 0

private def gateMap (gate : Fin 5) : Vec 3 →ₗ[F] Vec 3 :=
  LinearMap.pi fun i => (256 : F)^gatePhase gate i • LinearMap.proj (gateSource gate i)

private def gateWord (gate : Fin 5) (word : ℕ) : ℕ :=
  encode (List.ofFn fun i : Fin 8 =>
    let d := digit word (gateSource gate i).val
    if d < 4 then (d + gatePhase gate i) % 4 else 4)

private theorem phaseShift : ∀ (g : Fin 5) (i : Fin 8) (d : Fin 8),
    (256 : F)^gatePhase g i * phaseValue d.val =
      phaseValue (if d.val < 4 then (d.val + gatePhase g i) % 4 else 4) := by decide +kernel

private theorem gate_word (gate : Fin 5) (word : ℕ) :
    gateMap gate (ray word) = ray (gateWord gate word) := by
  funext i
  change (256 : F)^gatePhase gate i * phaseValue (digit word (gateSource gate i).val) =
    phaseValue (digit (gateWord gate word) i.val)
  rw [gateWord, digit_encode _ (by
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    dsimp only
    split <;> omega) _ (by simp), List.getElem_ofFn]
  exact phaseShift gate i ⟨_, Nat.mod_lt _ (by decide)⟩

private def preserves (gate : Fin 5) (u : ℕ) : Bool :=
  searchWord atlasThree (normalizeDigits 3 (gateWord gate u)) 12 0 atlasThree.size

private def checkGateBlock (gate : Fin 5) (block : Fin 34) : Bool :=
  (List.range 32).all fun off =>
    let i := 32 * block.val + off
    if i < atlasThree.size then preserves gate (atlasThree.get i) else true

private theorem gate_preserves (checks : ∀ g b, checkGateBlock g b = true)
    (g : Fin 5) {w : ℕ} (hw : w ∈ atlasThree.toList) :
    ∃ z ∈ atlasThree.toList, ∃ a : F, a ≠ 0 ∧ gateMap g (ray w) = a • ray z := by
  obtain ⟨i, hi, hw⟩ := List.mem_map.mp hw
  have hi := List.mem_range.mp hi
  have hi' : i < 1080 := hi
  have hb : i / 32 < 34 := by omega
  have h := List.all_eq_true.mp (checks g ⟨i / 32, hb⟩) (i % 32) (List.mem_range.mpr (by omega))
  change (if 32 * (i / 32) + i % 32 < atlasThree.size then
    preserves g (atlasThree.get (32 * (i / 32) + i % 32)) else true) = true at h
  rw [show 32 * (i / 32) + i % 32 = i by omega, ite_eq_left hi, hw] at h
  refine ⟨_, searchWord_sound 12 0 _ h, ?_⟩
  rw [gate_word]
  exact normalized_ray _

private def gatesMap : List (Fin 5) → Vec 3 →ₗ[F] Vec 3
  | [] => LinearMap.id
  | g :: rest => (gatesMap rest).comp (gateMap g)

private theorem gates_preserve (checks : ∀ g b, checkGateBlock g b = true)
    (path : List (Fin 5)) {w : ℕ} (hw : w ∈ atlasThree.toList) :
    ∃ z ∈ atlasThree.toList, ∃ a : F, a ≠ 0 ∧ gatesMap path (ray w) = a • ray z := by
  induction path generalizing w with
  | nil => exact ⟨w, hw, 1, one_ne_zero, by simp [gatesMap]⟩
  | cons g path ih =>
    obtain ⟨z, hz, c, hc, he⟩ := gate_preserves checks g hw
    obtain ⟨v, hv, d, hd, he'⟩ := ih hz
    refine ⟨v, hv, c*d, mul_ne_zero hc hd, ?_⟩
    simp [gatesMap, he, he', mul_smul]

private def cutCheck (i : ℕ) : Bool :=
  let d := cutTable[i]!
  let cols := decodedCols (n := 3) d.even d.odd
  let c := decodeCut (cutCode i)
  let moved := gatesMap d.path ∘ cols
  let expected := repCols representatives[d.rep]!
  decide (c.label.2.val % 2 = (dotProduct c.label.1.1 c.label.1.2).val) &&
  decide (∀ (b : Fin 2) (x : Fin 8),
    cols b x = sample (negativeBranch 256 c (targetCols b)) x) &&
  decide (d.rep < 24) &&
  decide (∀ (b : Fin 2) (x : Fin 8), expected b x =
    (coeff d.coefficients (2*b.val) : F) * moved 0 x +
    (coeff d.coefficients (2*b.val+1) : F) * moved 1 x)

private def checkCutBlock (block : ℕ) : Bool :=
  (List.range 4).all fun off => cutCheck (block * 4 + off)

private theorem cuts_checked (i : ℕ) (hi : i < 436)
    (hb : ∀ block : Fin 109, checkCutBlock block.val = true) : cutCheck i = true := by
  have h := List.all_eq_true.mp (hb ⟨i / 4, by omega⟩) (i % 4) (List.mem_range.mpr (by omega))
  change cutCheck (i / 4 * 4 + i % 4) = true at h
  rwa [show i / 4 * 4 + i % 4 = i by omega] at h

private theorem rep_obstruction (d : RepData_B1) (h : repCheck d = true) :
    ¬ coversVec atlasThree.toList (repCols d) 3 := by
  have hi := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  apply obstruction atlasThree _ (independent _ _ _ hi) d.pencil (Bool.and_eq_true_iff.mp h).2 (by decide)
  intro w hw h
  omega

private theorem cut_obstruction (checks : ∀ g b, checkGateBlock g b = true)
    (repChecked : ∀ i : Fin 24, repCheck representatives[i.val]! = true)
    (i : ℕ) (h : cutCheck i = true) :
    HermitianPauli (decodeCut (cutCode i)).label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 (decodeCut (cutCode i)) ∘ targetCols) 3 := by
  unfold cutCheck at h
  have hparts := (Bool.and_eq_true_iff.mp h).1
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hparts).1
  have hr := of_decide_eq_true (Bool.and_eq_true_iff.mp hparts).2
  have he := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  refine ⟨?_, fun cover => ?_⟩
  · unfold HermitianPauli
    exact of_decide_eq_true h1
  let d := cutTable[i]!
  let cols := decodedCols (n := 3) d.even d.odd
  have hc : cols = sample ∘ (negativeBranch 256 (decodeCut (cutCode i)) ∘ targetCols) := by
    funext b x
    exact of_decide_eq_true h2 b x
  have hcover := transfer_cover (quadraticRays 3) atlasThree.toList _ (fun _ hu => atlasThree_complete hu) cover
  rw [← hc] at hcover
  obtain ⟨atoms, ha, hpool, hspan⟩ := hcover
  classical
  let L := gatesMap d.path
  let image := atoms.image L
  have hspan' : ∀ b, L (cols b) ∈ Submodule.span F (↑image : Set (Vec 3)) := by
    intro b
    have hm : L (cols b) ∈ (Submodule.span F (↑atoms : Set (Vec 3))).map L :=
      Submodule.mem_map.mpr ⟨_, hspan b, rfl⟩
    rw [Submodule.map_span] at hm
    simpa only [image, Finset.coe_image] using hm
  apply rep_obstruction _ (repChecked ⟨d.rep, hr⟩)
  refine ⟨image, Finset.card_image_le.trans ha, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w, hw, a, ha, rfl⟩ := hpool hu
    obtain ⟨z, hz, s, hs, he⟩ := gates_preserve checks d.path hw
    refine ⟨z, hz, a*s, mul_ne_zero ha hs, ?_⟩
    rw [map_smul, show L (ray w) = _ from he, mul_smul]
  · intro b
    have hcol : repCols representatives[d.rep]! b =
        (coeff d.coefficients (2*b.val) : F) • L (cols 0) +
        (coeff d.coefficients (2*b.val+1) : F) • L (cols 1) := by
      funext x
      exact he b x
    rw [hcol]
    exact (Submodule.span F (↑image : Set (Vec 3))).add_mem
      ((Submodule.span F (↑image : Set (Vec 3))).smul_mem _ (hspan' 0))
      ((Submodule.span F (↑image : Set (Vec 3))).smul_mem _ (hspan' 1))

private theorem cutBlock0 : checkCutBlock 0 = true := by decide +kernel
private theorem cutBlock1 : checkCutBlock 1 = true := by decide +kernel
private theorem cutBlock2 : checkCutBlock 2 = true := by decide +kernel
private theorem cutBlock3 : checkCutBlock 3 = true := by decide +kernel
private theorem cutBlock4 : checkCutBlock 4 = true := by decide +kernel
private theorem cutBlock5 : checkCutBlock 5 = true := by decide +kernel
private theorem cutBlock6 : checkCutBlock 6 = true := by decide +kernel
private theorem cutBlock7 : checkCutBlock 7 = true := by decide +kernel
private theorem cutBlock8 : checkCutBlock 8 = true := by decide +kernel
private theorem cutBlock9 : checkCutBlock 9 = true := by decide +kernel
private theorem cutBlock10 : checkCutBlock 10 = true := by decide +kernel
private theorem cutBlock11 : checkCutBlock 11 = true := by decide +kernel
private theorem cutBlock12 : checkCutBlock 12 = true := by decide +kernel
private theorem cutBlock13 : checkCutBlock 13 = true := by decide +kernel
private theorem cutBlock14 : checkCutBlock 14 = true := by decide +kernel
private theorem cutBlock15 : checkCutBlock 15 = true := by decide +kernel
private theorem cutBlock16 : checkCutBlock 16 = true := by decide +kernel
private theorem cutBlock17 : checkCutBlock 17 = true := by decide +kernel
private theorem cutBlock18 : checkCutBlock 18 = true := by decide +kernel
private theorem cutBlock19 : checkCutBlock 19 = true := by decide +kernel
private theorem cutBlock20 : checkCutBlock 20 = true := by decide +kernel
private theorem cutBlock21 : checkCutBlock 21 = true := by decide +kernel
private theorem cutBlock22 : checkCutBlock 22 = true := by decide +kernel
private theorem cutBlock23 : checkCutBlock 23 = true := by decide +kernel
private theorem cutBlock24 : checkCutBlock 24 = true := by decide +kernel
private theorem cutBlock25 : checkCutBlock 25 = true := by decide +kernel
private theorem cutBlock26 : checkCutBlock 26 = true := by decide +kernel
private theorem cutBlock27 : checkCutBlock 27 = true := by decide +kernel
private theorem cutBlock28 : checkCutBlock 28 = true := by decide +kernel
private theorem cutBlock29 : checkCutBlock 29 = true := by decide +kernel
private theorem cutBlock30 : checkCutBlock 30 = true := by decide +kernel
private theorem cutBlock31 : checkCutBlock 31 = true := by decide +kernel
private theorem cutBlock32 : checkCutBlock 32 = true := by decide +kernel
private theorem cutBlock33 : checkCutBlock 33 = true := by decide +kernel
private theorem cutBlock34 : checkCutBlock 34 = true := by decide +kernel
private theorem cutBlock35 : checkCutBlock 35 = true := by decide +kernel
private theorem cutBlock36 : checkCutBlock 36 = true := by decide +kernel
private theorem cutBlock37 : checkCutBlock 37 = true := by decide +kernel
private theorem cutBlock38 : checkCutBlock 38 = true := by decide +kernel
private theorem cutBlock39 : checkCutBlock 39 = true := by decide +kernel
private theorem cutBlock40 : checkCutBlock 40 = true := by decide +kernel
private theorem cutBlock41 : checkCutBlock 41 = true := by decide +kernel
private theorem cutBlock42 : checkCutBlock 42 = true := by decide +kernel
private theorem cutBlock43 : checkCutBlock 43 = true := by decide +kernel
private theorem cutBlock44 : checkCutBlock 44 = true := by decide +kernel
private theorem cutBlock45 : checkCutBlock 45 = true := by decide +kernel
private theorem cutBlock46 : checkCutBlock 46 = true := by decide +kernel
private theorem cutBlock47 : checkCutBlock 47 = true := by decide +kernel
private theorem cutBlock48 : checkCutBlock 48 = true := by decide +kernel
private theorem cutBlock49 : checkCutBlock 49 = true := by decide +kernel
private theorem cutBlock50 : checkCutBlock 50 = true := by decide +kernel
private theorem cutBlock51 : checkCutBlock 51 = true := by decide +kernel
private theorem cutBlock52 : checkCutBlock 52 = true := by decide +kernel
private theorem cutBlock53 : checkCutBlock 53 = true := by decide +kernel
private theorem cutBlock54 : checkCutBlock 54 = true := by decide +kernel
private theorem cutBlock55 : checkCutBlock 55 = true := by decide +kernel
private theorem cutBlock56 : checkCutBlock 56 = true := by decide +kernel
private theorem cutBlock57 : checkCutBlock 57 = true := by decide +kernel
private theorem cutBlock58 : checkCutBlock 58 = true := by decide +kernel
private theorem cutBlock59 : checkCutBlock 59 = true := by decide +kernel
private theorem cutBlock60 : checkCutBlock 60 = true := by decide +kernel
private theorem cutBlock61 : checkCutBlock 61 = true := by decide +kernel
private theorem cutBlock62 : checkCutBlock 62 = true := by decide +kernel
private theorem cutBlock63 : checkCutBlock 63 = true := by decide +kernel
private theorem cutBlock64 : checkCutBlock 64 = true := by decide +kernel
private theorem cutBlock65 : checkCutBlock 65 = true := by decide +kernel
private theorem cutBlock66 : checkCutBlock 66 = true := by decide +kernel
private theorem cutBlock67 : checkCutBlock 67 = true := by decide +kernel
private theorem cutBlock68 : checkCutBlock 68 = true := by decide +kernel
private theorem cutBlock69 : checkCutBlock 69 = true := by decide +kernel
private theorem cutBlock70 : checkCutBlock 70 = true := by decide +kernel
private theorem cutBlock71 : checkCutBlock 71 = true := by decide +kernel
private theorem cutBlock72 : checkCutBlock 72 = true := by decide +kernel
private theorem cutBlock73 : checkCutBlock 73 = true := by decide +kernel
private theorem cutBlock74 : checkCutBlock 74 = true := by decide +kernel
private theorem cutBlock75 : checkCutBlock 75 = true := by decide +kernel
private theorem cutBlock76 : checkCutBlock 76 = true := by decide +kernel
private theorem cutBlock77 : checkCutBlock 77 = true := by decide +kernel
private theorem cutBlock78 : checkCutBlock 78 = true := by decide +kernel
private theorem cutBlock79 : checkCutBlock 79 = true := by decide +kernel
private theorem cutBlock80 : checkCutBlock 80 = true := by decide +kernel
private theorem cutBlock81 : checkCutBlock 81 = true := by decide +kernel
private theorem cutBlock82 : checkCutBlock 82 = true := by decide +kernel
private theorem cutBlock83 : checkCutBlock 83 = true := by decide +kernel
private theorem cutBlock84 : checkCutBlock 84 = true := by decide +kernel
private theorem cutBlock85 : checkCutBlock 85 = true := by decide +kernel
private theorem cutBlock86 : checkCutBlock 86 = true := by decide +kernel
private theorem cutBlock87 : checkCutBlock 87 = true := by decide +kernel
private theorem cutBlock88 : checkCutBlock 88 = true := by decide +kernel
private theorem cutBlock89 : checkCutBlock 89 = true := by decide +kernel
private theorem cutBlock90 : checkCutBlock 90 = true := by decide +kernel
private theorem cutBlock91 : checkCutBlock 91 = true := by decide +kernel
private theorem cutBlock92 : checkCutBlock 92 = true := by decide +kernel
private theorem cutBlock93 : checkCutBlock 93 = true := by decide +kernel
private theorem cutBlock94 : checkCutBlock 94 = true := by decide +kernel
private theorem cutBlock95 : checkCutBlock 95 = true := by decide +kernel
private theorem cutBlock96 : checkCutBlock 96 = true := by decide +kernel
private theorem cutBlock97 : checkCutBlock 97 = true := by decide +kernel
private theorem cutBlock98 : checkCutBlock 98 = true := by decide +kernel
private theorem cutBlock99 : checkCutBlock 99 = true := by decide +kernel
private theorem cutBlock100 : checkCutBlock 100 = true := by decide +kernel
private theorem cutBlock101 : checkCutBlock 101 = true := by decide +kernel
private theorem cutBlock102 : checkCutBlock 102 = true := by decide +kernel
private theorem cutBlock103 : checkCutBlock 103 = true := by decide +kernel
private theorem cutBlock104 : checkCutBlock 104 = true := by decide +kernel
private theorem cutBlock105 : checkCutBlock 105 = true := by decide +kernel
private theorem cutBlock106 : checkCutBlock 106 = true := by decide +kernel
private theorem cutBlock107 : checkCutBlock 107 = true := by decide +kernel
private theorem cutBlock108 : checkCutBlock 108 = true := by decide +kernel

private theorem cutBlocks (i : Fin 109) : checkCutBlock i.val = true := by
  fin_cases i
  · exact cutBlock0
  · exact cutBlock1
  · exact cutBlock2
  · exact cutBlock3
  · exact cutBlock4
  · exact cutBlock5
  · exact cutBlock6
  · exact cutBlock7
  · exact cutBlock8
  · exact cutBlock9
  · exact cutBlock10
  · exact cutBlock11
  · exact cutBlock12
  · exact cutBlock13
  · exact cutBlock14
  · exact cutBlock15
  · exact cutBlock16
  · exact cutBlock17
  · exact cutBlock18
  · exact cutBlock19
  · exact cutBlock20
  · exact cutBlock21
  · exact cutBlock22
  · exact cutBlock23
  · exact cutBlock24
  · exact cutBlock25
  · exact cutBlock26
  · exact cutBlock27
  · exact cutBlock28
  · exact cutBlock29
  · exact cutBlock30
  · exact cutBlock31
  · exact cutBlock32
  · exact cutBlock33
  · exact cutBlock34
  · exact cutBlock35
  · exact cutBlock36
  · exact cutBlock37
  · exact cutBlock38
  · exact cutBlock39
  · exact cutBlock40
  · exact cutBlock41
  · exact cutBlock42
  · exact cutBlock43
  · exact cutBlock44
  · exact cutBlock45
  · exact cutBlock46
  · exact cutBlock47
  · exact cutBlock48
  · exact cutBlock49
  · exact cutBlock50
  · exact cutBlock51
  · exact cutBlock52
  · exact cutBlock53
  · exact cutBlock54
  · exact cutBlock55
  · exact cutBlock56
  · exact cutBlock57
  · exact cutBlock58
  · exact cutBlock59
  · exact cutBlock60
  · exact cutBlock61
  · exact cutBlock62
  · exact cutBlock63
  · exact cutBlock64
  · exact cutBlock65
  · exact cutBlock66
  · exact cutBlock67
  · exact cutBlock68
  · exact cutBlock69
  · exact cutBlock70
  · exact cutBlock71
  · exact cutBlock72
  · exact cutBlock73
  · exact cutBlock74
  · exact cutBlock75
  · exact cutBlock76
  · exact cutBlock77
  · exact cutBlock78
  · exact cutBlock79
  · exact cutBlock80
  · exact cutBlock81
  · exact cutBlock82
  · exact cutBlock83
  · exact cutBlock84
  · exact cutBlock85
  · exact cutBlock86
  · exact cutBlock87
  · exact cutBlock88
  · exact cutBlock89
  · exact cutBlock90
  · exact cutBlock91
  · exact cutBlock92
  · exact cutBlock93
  · exact cutBlock94
  · exact cutBlock95
  · exact cutBlock96
  · exact cutBlock97
  · exact cutBlock98
  · exact cutBlock99
  · exact cutBlock100
  · exact cutBlock101
  · exact cutBlock102
  · exact cutBlock103
  · exact cutBlock104
  · exact cutBlock105
  · exact cutBlock106
  · exact cutBlock107
  · exact cutBlock108
private theorem chartBlock0 : checkChartBlock 0 = true := by decide +kernel
private theorem chartBlock1 : checkChartBlock 1 = true := by decide +kernel
private theorem chartBlock2 : checkChartBlock 2 = true := by decide +kernel
private theorem chartBlock3 : checkChartBlock 3 = true := by decide +kernel
private theorem chartBlock4 : checkChartBlock 4 = true := by decide +kernel
private theorem chartBlock5 : checkChartBlock 5 = true := by decide +kernel
private theorem chartBlock6 : checkChartBlock 6 = true := by decide +kernel
private theorem chartBlock7 : checkChartBlock 7 = true := by decide +kernel
private theorem chartBlock8 : checkChartBlock 8 = true := by decide +kernel
private theorem chartBlock9 : checkChartBlock 9 = true := by decide +kernel
private theorem chartBlock10 : checkChartBlock 10 = true := by decide +kernel
private theorem chartBlock11 : checkChartBlock 11 = true := by decide +kernel
private theorem chartBlock12 : checkChartBlock 12 = true := by decide +kernel
private theorem chartBlock13 : checkChartBlock 13 = true := by decide +kernel
private theorem chartBlock14 : checkChartBlock 14 = true := by decide +kernel
private theorem chartBlock15 : checkChartBlock 15 = true := by decide +kernel
private theorem chartBlock16 : checkChartBlock 16 = true := by decide +kernel
private theorem chartBlock17 : checkChartBlock 17 = true := by decide +kernel
private theorem chartBlock18 : checkChartBlock 18 = true := by decide +kernel
private theorem chartBlock19 : checkChartBlock 19 = true := by decide +kernel
private theorem chartBlock20 : checkChartBlock 20 = true := by decide +kernel
private theorem chartBlock21 : checkChartBlock 21 = true := by decide +kernel
private theorem chartBlock22 : checkChartBlock 22 = true := by decide +kernel
private theorem chartBlock23 : checkChartBlock 23 = true := by decide +kernel
private theorem chartBlock24 : checkChartBlock 24 = true := by decide +kernel
private theorem chartBlock25 : checkChartBlock 25 = true := by decide +kernel
private theorem chartBlock26 : checkChartBlock 26 = true := by decide +kernel
private theorem chartBlock27 : checkChartBlock 27 = true := by decide +kernel
private theorem chartBlock28 : checkChartBlock 28 = true := by decide +kernel
private theorem chartBlock29 : checkChartBlock 29 = true := by decide +kernel
private theorem chartBlock30 : checkChartBlock 30 = true := by decide +kernel
private theorem chartBlock31 : checkChartBlock 31 = true := by decide +kernel
private theorem chartBlock32 : checkChartBlock 32 = true := by decide +kernel
private theorem chartBlock33 : checkChartBlock 33 = true := by decide +kernel
private theorem chartBlock34 : checkChartBlock 34 = true := by decide +kernel
private theorem chartBlock35 : checkChartBlock 35 = true := by decide +kernel
private theorem chartBlock36 : checkChartBlock 36 = true := by decide +kernel
private theorem chartBlock37 : checkChartBlock 37 = true := by decide +kernel
private theorem chartBlock38 : checkChartBlock 38 = true := by decide +kernel
private theorem chartBlock39 : checkChartBlock 39 = true := by decide +kernel
private theorem chartBlock40 : checkChartBlock 40 = true := by decide +kernel
private theorem chartBlock41 : checkChartBlock 41 = true := by decide +kernel
private theorem chartBlock42 : checkChartBlock 42 = true := by decide +kernel
private theorem chartBlock43 : checkChartBlock 43 = true := by decide +kernel
private theorem chartBlock44 : checkChartBlock 44 = true := by decide +kernel

private theorem chartBlocks (i : Fin 45) : checkChartBlock i.val = true := by
  fin_cases i
  · exact chartBlock0
  · exact chartBlock1
  · exact chartBlock2
  · exact chartBlock3
  · exact chartBlock4
  · exact chartBlock5
  · exact chartBlock6
  · exact chartBlock7
  · exact chartBlock8
  · exact chartBlock9
  · exact chartBlock10
  · exact chartBlock11
  · exact chartBlock12
  · exact chartBlock13
  · exact chartBlock14
  · exact chartBlock15
  · exact chartBlock16
  · exact chartBlock17
  · exact chartBlock18
  · exact chartBlock19
  · exact chartBlock20
  · exact chartBlock21
  · exact chartBlock22
  · exact chartBlock23
  · exact chartBlock24
  · exact chartBlock25
  · exact chartBlock26
  · exact chartBlock27
  · exact chartBlock28
  · exact chartBlock29
  · exact chartBlock30
  · exact chartBlock31
  · exact chartBlock32
  · exact chartBlock33
  · exact chartBlock34
  · exact chartBlock35
  · exact chartBlock36
  · exact chartBlock37
  · exact chartBlock38
  · exact chartBlock39
  · exact chartBlock40
  · exact chartBlock41
  · exact chartBlock42
  · exact chartBlock43
  · exact chartBlock44
private theorem fullBlock0 : checkFullBlock 0 = true := by decide +kernel
private theorem fullBlock1 : checkFullBlock 1 = true := by decide +kernel
private theorem fullBlock2 : checkFullBlock 2 = true := by decide +kernel
private theorem fullBlock3 : checkFullBlock 3 = true := by decide +kernel
private theorem fullBlock4 : checkFullBlock 4 = true := by decide +kernel
private theorem fullBlock5 : checkFullBlock 5 = true := by decide +kernel
private theorem fullBlock6 : checkFullBlock 6 = true := by decide +kernel
private theorem fullBlock7 : checkFullBlock 7 = true := by decide +kernel
private theorem fullBlock8 : checkFullBlock 8 = true := by decide +kernel
private theorem fullBlock9 : checkFullBlock 9 = true := by decide +kernel
private theorem fullBlock10 : checkFullBlock 10 = true := by decide +kernel
private theorem fullBlock11 : checkFullBlock 11 = true := by decide +kernel
private theorem fullBlock12 : checkFullBlock 12 = true := by decide +kernel
private theorem fullBlock13 : checkFullBlock 13 = true := by decide +kernel
private theorem fullBlock14 : checkFullBlock 14 = true := by decide +kernel
private theorem fullBlock15 : checkFullBlock 15 = true := by decide +kernel
private theorem fullBlock16 : checkFullBlock 16 = true := by decide +kernel
private theorem fullBlock17 : checkFullBlock 17 = true := by decide +kernel
private theorem fullBlock18 : checkFullBlock 18 = true := by decide +kernel
private theorem fullBlock19 : checkFullBlock 19 = true := by decide +kernel
private theorem fullBlock20 : checkFullBlock 20 = true := by decide +kernel
private theorem fullBlock21 : checkFullBlock 21 = true := by decide +kernel
private theorem fullBlock22 : checkFullBlock 22 = true := by decide +kernel
private theorem fullBlock23 : checkFullBlock 23 = true := by decide +kernel
private theorem fullBlock24 : checkFullBlock 24 = true := by decide +kernel
private theorem fullBlock25 : checkFullBlock 25 = true := by decide +kernel
private theorem fullBlock26 : checkFullBlock 26 = true := by decide +kernel
private theorem fullBlock27 : checkFullBlock 27 = true := by decide +kernel
private theorem fullBlock28 : checkFullBlock 28 = true := by decide +kernel
private theorem fullBlock29 : checkFullBlock 29 = true := by decide +kernel
private theorem fullBlock30 : checkFullBlock 30 = true := by decide +kernel
private theorem fullBlock31 : checkFullBlock 31 = true := by decide +kernel

private theorem fullBlocks (i : Fin 32) : checkFullBlock i.val = true := by
  fin_cases i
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
private theorem repBlock0 : repCheck representatives[0]! = true := by decide +kernel
private theorem repBlock1 : repCheck representatives[1]! = true := by decide +kernel
private theorem repBlock2 : repCheck representatives[2]! = true := by decide +kernel
private theorem repBlock3 : repCheck representatives[3]! = true := by decide +kernel
private theorem repBlock4 : repCheck representatives[4]! = true := by decide +kernel
private theorem repBlock5 : repCheck representatives[5]! = true := by decide +kernel
private theorem repBlock6 : repCheck representatives[6]! = true := by decide +kernel
private theorem repBlock7 : repCheck representatives[7]! = true := by decide +kernel
private theorem repBlock8 : repCheck representatives[8]! = true := by decide +kernel
private theorem repBlock9 : repCheck representatives[9]! = true := by decide +kernel
private theorem repBlock10 : repCheck representatives[10]! = true := by decide +kernel
private theorem repBlock11 : repCheck representatives[11]! = true := by decide +kernel
private theorem repBlock12 : repCheck representatives[12]! = true := by decide +kernel
private theorem repBlock13 : repCheck representatives[13]! = true := by decide +kernel
private theorem repBlock14 : repCheck representatives[14]! = true := by decide +kernel
private theorem repBlock15 : repCheck representatives[15]! = true := by decide +kernel
private theorem repBlock16 : repCheck representatives[16]! = true := by decide +kernel
private theorem repBlock17 : repCheck representatives[17]! = true := by decide +kernel
private theorem repBlock18 : repCheck representatives[18]! = true := by decide +kernel
private theorem repBlock19 : repCheck representatives[19]! = true := by decide +kernel
private theorem repBlock20 : repCheck representatives[20]! = true := by decide +kernel
private theorem repBlock21 : repCheck representatives[21]! = true := by decide +kernel
private theorem repBlock22 : repCheck representatives[22]! = true := by decide +kernel
private theorem repBlock23 : repCheck representatives[23]! = true := by decide +kernel
private theorem repBlocks (i : Fin 24) : repCheck representatives[i.val]! = true := by
  fin_cases i
  · exact repBlock0
  · exact repBlock1
  · exact repBlock2
  · exact repBlock3
  · exact repBlock4
  · exact repBlock5
  · exact repBlock6
  · exact repBlock7
  · exact repBlock8
  · exact repBlock9
  · exact repBlock10
  · exact repBlock11
  · exact repBlock12
  · exact repBlock13
  · exact repBlock14
  · exact repBlock15
  · exact repBlock16
  · exact repBlock17
  · exact repBlock18
  · exact repBlock19
  · exact repBlock20
  · exact repBlock21
  · exact repBlock22
  · exact repBlock23
private theorem gateBlock0_0 : checkGateBlock 0 0 = true := by decide +kernel
private theorem gateBlock0_1 : checkGateBlock 0 1 = true := by decide +kernel
private theorem gateBlock0_2 : checkGateBlock 0 2 = true := by decide +kernel
private theorem gateBlock0_3 : checkGateBlock 0 3 = true := by decide +kernel
private theorem gateBlock0_4 : checkGateBlock 0 4 = true := by decide +kernel
private theorem gateBlock0_5 : checkGateBlock 0 5 = true := by decide +kernel
private theorem gateBlock0_6 : checkGateBlock 0 6 = true := by decide +kernel
private theorem gateBlock0_7 : checkGateBlock 0 7 = true := by decide +kernel
private theorem gateBlock0_8 : checkGateBlock 0 8 = true := by decide +kernel
private theorem gateBlock0_9 : checkGateBlock 0 9 = true := by decide +kernel
private theorem gateBlock0_10 : checkGateBlock 0 10 = true := by decide +kernel
private theorem gateBlock0_11 : checkGateBlock 0 11 = true := by decide +kernel
private theorem gateBlock0_12 : checkGateBlock 0 12 = true := by decide +kernel
private theorem gateBlock0_13 : checkGateBlock 0 13 = true := by decide +kernel
private theorem gateBlock0_14 : checkGateBlock 0 14 = true := by decide +kernel
private theorem gateBlock0_15 : checkGateBlock 0 15 = true := by decide +kernel
private theorem gateBlock0_16 : checkGateBlock 0 16 = true := by decide +kernel
private theorem gateBlock0_17 : checkGateBlock 0 17 = true := by decide +kernel
private theorem gateBlock0_18 : checkGateBlock 0 18 = true := by decide +kernel
private theorem gateBlock0_19 : checkGateBlock 0 19 = true := by decide +kernel
private theorem gateBlock0_20 : checkGateBlock 0 20 = true := by decide +kernel
private theorem gateBlock0_21 : checkGateBlock 0 21 = true := by decide +kernel
private theorem gateBlock0_22 : checkGateBlock 0 22 = true := by decide +kernel
private theorem gateBlock0_23 : checkGateBlock 0 23 = true := by decide +kernel
private theorem gateBlock0_24 : checkGateBlock 0 24 = true := by decide +kernel
private theorem gateBlock0_25 : checkGateBlock 0 25 = true := by decide +kernel
private theorem gateBlock0_26 : checkGateBlock 0 26 = true := by decide +kernel
private theorem gateBlock0_27 : checkGateBlock 0 27 = true := by decide +kernel
private theorem gateBlock0_28 : checkGateBlock 0 28 = true := by decide +kernel
private theorem gateBlock0_29 : checkGateBlock 0 29 = true := by decide +kernel
private theorem gateBlock0_30 : checkGateBlock 0 30 = true := by decide +kernel
private theorem gateBlock0_31 : checkGateBlock 0 31 = true := by decide +kernel
private theorem gateBlock0_32 : checkGateBlock 0 32 = true := by decide +kernel
private theorem gateBlock0_33 : checkGateBlock 0 33 = true := by decide +kernel
private theorem gateBlock1_0 : checkGateBlock 1 0 = true := by decide +kernel
private theorem gateBlock1_1 : checkGateBlock 1 1 = true := by decide +kernel
private theorem gateBlock1_2 : checkGateBlock 1 2 = true := by decide +kernel
private theorem gateBlock1_3 : checkGateBlock 1 3 = true := by decide +kernel
private theorem gateBlock1_4 : checkGateBlock 1 4 = true := by decide +kernel
private theorem gateBlock1_5 : checkGateBlock 1 5 = true := by decide +kernel
private theorem gateBlock1_6 : checkGateBlock 1 6 = true := by decide +kernel
private theorem gateBlock1_7 : checkGateBlock 1 7 = true := by decide +kernel
private theorem gateBlock1_8 : checkGateBlock 1 8 = true := by decide +kernel
private theorem gateBlock1_9 : checkGateBlock 1 9 = true := by decide +kernel
private theorem gateBlock1_10 : checkGateBlock 1 10 = true := by decide +kernel
private theorem gateBlock1_11 : checkGateBlock 1 11 = true := by decide +kernel
private theorem gateBlock1_12 : checkGateBlock 1 12 = true := by decide +kernel
private theorem gateBlock1_13 : checkGateBlock 1 13 = true := by decide +kernel
private theorem gateBlock1_14 : checkGateBlock 1 14 = true := by decide +kernel
private theorem gateBlock1_15 : checkGateBlock 1 15 = true := by decide +kernel
private theorem gateBlock1_16 : checkGateBlock 1 16 = true := by decide +kernel
private theorem gateBlock1_17 : checkGateBlock 1 17 = true := by decide +kernel
private theorem gateBlock1_18 : checkGateBlock 1 18 = true := by decide +kernel
private theorem gateBlock1_19 : checkGateBlock 1 19 = true := by decide +kernel
private theorem gateBlock1_20 : checkGateBlock 1 20 = true := by decide +kernel
private theorem gateBlock1_21 : checkGateBlock 1 21 = true := by decide +kernel
private theorem gateBlock1_22 : checkGateBlock 1 22 = true := by decide +kernel
private theorem gateBlock1_23 : checkGateBlock 1 23 = true := by decide +kernel
private theorem gateBlock1_24 : checkGateBlock 1 24 = true := by decide +kernel
private theorem gateBlock1_25 : checkGateBlock 1 25 = true := by decide +kernel
private theorem gateBlock1_26 : checkGateBlock 1 26 = true := by decide +kernel
private theorem gateBlock1_27 : checkGateBlock 1 27 = true := by decide +kernel
private theorem gateBlock1_28 : checkGateBlock 1 28 = true := by decide +kernel
private theorem gateBlock1_29 : checkGateBlock 1 29 = true := by decide +kernel
private theorem gateBlock1_30 : checkGateBlock 1 30 = true := by decide +kernel
private theorem gateBlock1_31 : checkGateBlock 1 31 = true := by decide +kernel
private theorem gateBlock1_32 : checkGateBlock 1 32 = true := by decide +kernel
private theorem gateBlock1_33 : checkGateBlock 1 33 = true := by decide +kernel
private theorem gateBlock2_0 : checkGateBlock 2 0 = true := by decide +kernel
private theorem gateBlock2_1 : checkGateBlock 2 1 = true := by decide +kernel
private theorem gateBlock2_2 : checkGateBlock 2 2 = true := by decide +kernel
private theorem gateBlock2_3 : checkGateBlock 2 3 = true := by decide +kernel
private theorem gateBlock2_4 : checkGateBlock 2 4 = true := by decide +kernel
private theorem gateBlock2_5 : checkGateBlock 2 5 = true := by decide +kernel
private theorem gateBlock2_6 : checkGateBlock 2 6 = true := by decide +kernel
private theorem gateBlock2_7 : checkGateBlock 2 7 = true := by decide +kernel
private theorem gateBlock2_8 : checkGateBlock 2 8 = true := by decide +kernel
private theorem gateBlock2_9 : checkGateBlock 2 9 = true := by decide +kernel
private theorem gateBlock2_10 : checkGateBlock 2 10 = true := by decide +kernel
private theorem gateBlock2_11 : checkGateBlock 2 11 = true := by decide +kernel
private theorem gateBlock2_12 : checkGateBlock 2 12 = true := by decide +kernel
private theorem gateBlock2_13 : checkGateBlock 2 13 = true := by decide +kernel
private theorem gateBlock2_14 : checkGateBlock 2 14 = true := by decide +kernel
private theorem gateBlock2_15 : checkGateBlock 2 15 = true := by decide +kernel
private theorem gateBlock2_16 : checkGateBlock 2 16 = true := by decide +kernel
private theorem gateBlock2_17 : checkGateBlock 2 17 = true := by decide +kernel
private theorem gateBlock2_18 : checkGateBlock 2 18 = true := by decide +kernel
private theorem gateBlock2_19 : checkGateBlock 2 19 = true := by decide +kernel
private theorem gateBlock2_20 : checkGateBlock 2 20 = true := by decide +kernel
private theorem gateBlock2_21 : checkGateBlock 2 21 = true := by decide +kernel
private theorem gateBlock2_22 : checkGateBlock 2 22 = true := by decide +kernel
private theorem gateBlock2_23 : checkGateBlock 2 23 = true := by decide +kernel
private theorem gateBlock2_24 : checkGateBlock 2 24 = true := by decide +kernel
private theorem gateBlock2_25 : checkGateBlock 2 25 = true := by decide +kernel
private theorem gateBlock2_26 : checkGateBlock 2 26 = true := by decide +kernel
private theorem gateBlock2_27 : checkGateBlock 2 27 = true := by decide +kernel
private theorem gateBlock2_28 : checkGateBlock 2 28 = true := by decide +kernel
private theorem gateBlock2_29 : checkGateBlock 2 29 = true := by decide +kernel
private theorem gateBlock2_30 : checkGateBlock 2 30 = true := by decide +kernel
private theorem gateBlock2_31 : checkGateBlock 2 31 = true := by decide +kernel
private theorem gateBlock2_32 : checkGateBlock 2 32 = true := by decide +kernel
private theorem gateBlock2_33 : checkGateBlock 2 33 = true := by decide +kernel
private theorem gateBlock3_0 : checkGateBlock 3 0 = true := by decide +kernel
private theorem gateBlock3_1 : checkGateBlock 3 1 = true := by decide +kernel
private theorem gateBlock3_2 : checkGateBlock 3 2 = true := by decide +kernel
private theorem gateBlock3_3 : checkGateBlock 3 3 = true := by decide +kernel
private theorem gateBlock3_4 : checkGateBlock 3 4 = true := by decide +kernel
private theorem gateBlock3_5 : checkGateBlock 3 5 = true := by decide +kernel
private theorem gateBlock3_6 : checkGateBlock 3 6 = true := by decide +kernel
private theorem gateBlock3_7 : checkGateBlock 3 7 = true := by decide +kernel
private theorem gateBlock3_8 : checkGateBlock 3 8 = true := by decide +kernel
private theorem gateBlock3_9 : checkGateBlock 3 9 = true := by decide +kernel
private theorem gateBlock3_10 : checkGateBlock 3 10 = true := by decide +kernel
private theorem gateBlock3_11 : checkGateBlock 3 11 = true := by decide +kernel
private theorem gateBlock3_12 : checkGateBlock 3 12 = true := by decide +kernel
private theorem gateBlock3_13 : checkGateBlock 3 13 = true := by decide +kernel
private theorem gateBlock3_14 : checkGateBlock 3 14 = true := by decide +kernel
private theorem gateBlock3_15 : checkGateBlock 3 15 = true := by decide +kernel
private theorem gateBlock3_16 : checkGateBlock 3 16 = true := by decide +kernel
private theorem gateBlock3_17 : checkGateBlock 3 17 = true := by decide +kernel
private theorem gateBlock3_18 : checkGateBlock 3 18 = true := by decide +kernel
private theorem gateBlock3_19 : checkGateBlock 3 19 = true := by decide +kernel
private theorem gateBlock3_20 : checkGateBlock 3 20 = true := by decide +kernel
private theorem gateBlock3_21 : checkGateBlock 3 21 = true := by decide +kernel
private theorem gateBlock3_22 : checkGateBlock 3 22 = true := by decide +kernel
private theorem gateBlock3_23 : checkGateBlock 3 23 = true := by decide +kernel
private theorem gateBlock3_24 : checkGateBlock 3 24 = true := by decide +kernel
private theorem gateBlock3_25 : checkGateBlock 3 25 = true := by decide +kernel
private theorem gateBlock3_26 : checkGateBlock 3 26 = true := by decide +kernel
private theorem gateBlock3_27 : checkGateBlock 3 27 = true := by decide +kernel
private theorem gateBlock3_28 : checkGateBlock 3 28 = true := by decide +kernel
private theorem gateBlock3_29 : checkGateBlock 3 29 = true := by decide +kernel
private theorem gateBlock3_30 : checkGateBlock 3 30 = true := by decide +kernel
private theorem gateBlock3_31 : checkGateBlock 3 31 = true := by decide +kernel
private theorem gateBlock3_32 : checkGateBlock 3 32 = true := by decide +kernel
private theorem gateBlock3_33 : checkGateBlock 3 33 = true := by decide +kernel
private theorem gateBlock4_0 : checkGateBlock 4 0 = true := by decide +kernel
private theorem gateBlock4_1 : checkGateBlock 4 1 = true := by decide +kernel
private theorem gateBlock4_2 : checkGateBlock 4 2 = true := by decide +kernel
private theorem gateBlock4_3 : checkGateBlock 4 3 = true := by decide +kernel
private theorem gateBlock4_4 : checkGateBlock 4 4 = true := by decide +kernel
private theorem gateBlock4_5 : checkGateBlock 4 5 = true := by decide +kernel
private theorem gateBlock4_6 : checkGateBlock 4 6 = true := by decide +kernel
private theorem gateBlock4_7 : checkGateBlock 4 7 = true := by decide +kernel
private theorem gateBlock4_8 : checkGateBlock 4 8 = true := by decide +kernel
private theorem gateBlock4_9 : checkGateBlock 4 9 = true := by decide +kernel
private theorem gateBlock4_10 : checkGateBlock 4 10 = true := by decide +kernel
private theorem gateBlock4_11 : checkGateBlock 4 11 = true := by decide +kernel
private theorem gateBlock4_12 : checkGateBlock 4 12 = true := by decide +kernel
private theorem gateBlock4_13 : checkGateBlock 4 13 = true := by decide +kernel
private theorem gateBlock4_14 : checkGateBlock 4 14 = true := by decide +kernel
private theorem gateBlock4_15 : checkGateBlock 4 15 = true := by decide +kernel
private theorem gateBlock4_16 : checkGateBlock 4 16 = true := by decide +kernel
private theorem gateBlock4_17 : checkGateBlock 4 17 = true := by decide +kernel
private theorem gateBlock4_18 : checkGateBlock 4 18 = true := by decide +kernel
private theorem gateBlock4_19 : checkGateBlock 4 19 = true := by decide +kernel
private theorem gateBlock4_20 : checkGateBlock 4 20 = true := by decide +kernel
private theorem gateBlock4_21 : checkGateBlock 4 21 = true := by decide +kernel
private theorem gateBlock4_22 : checkGateBlock 4 22 = true := by decide +kernel
private theorem gateBlock4_23 : checkGateBlock 4 23 = true := by decide +kernel
private theorem gateBlock4_24 : checkGateBlock 4 24 = true := by decide +kernel
private theorem gateBlock4_25 : checkGateBlock 4 25 = true := by decide +kernel
private theorem gateBlock4_26 : checkGateBlock 4 26 = true := by decide +kernel
private theorem gateBlock4_27 : checkGateBlock 4 27 = true := by decide +kernel
private theorem gateBlock4_28 : checkGateBlock 4 28 = true := by decide +kernel
private theorem gateBlock4_29 : checkGateBlock 4 29 = true := by decide +kernel
private theorem gateBlock4_30 : checkGateBlock 4 30 = true := by decide +kernel
private theorem gateBlock4_31 : checkGateBlock 4 31 = true := by decide +kernel
private theorem gateBlock4_32 : checkGateBlock 4 32 = true := by decide +kernel
private theorem gateBlock4_33 : checkGateBlock 4 33 = true := by decide +kernel
private theorem gateBlocks (g : Fin 5) (i : Fin 34) : checkGateBlock g i = true := by
  fin_cases g
  · fin_cases i
    · exact gateBlock0_0
    · exact gateBlock0_1
    · exact gateBlock0_2
    · exact gateBlock0_3
    · exact gateBlock0_4
    · exact gateBlock0_5
    · exact gateBlock0_6
    · exact gateBlock0_7
    · exact gateBlock0_8
    · exact gateBlock0_9
    · exact gateBlock0_10
    · exact gateBlock0_11
    · exact gateBlock0_12
    · exact gateBlock0_13
    · exact gateBlock0_14
    · exact gateBlock0_15
    · exact gateBlock0_16
    · exact gateBlock0_17
    · exact gateBlock0_18
    · exact gateBlock0_19
    · exact gateBlock0_20
    · exact gateBlock0_21
    · exact gateBlock0_22
    · exact gateBlock0_23
    · exact gateBlock0_24
    · exact gateBlock0_25
    · exact gateBlock0_26
    · exact gateBlock0_27
    · exact gateBlock0_28
    · exact gateBlock0_29
    · exact gateBlock0_30
    · exact gateBlock0_31
    · exact gateBlock0_32
    · exact gateBlock0_33
  · fin_cases i
    · exact gateBlock1_0
    · exact gateBlock1_1
    · exact gateBlock1_2
    · exact gateBlock1_3
    · exact gateBlock1_4
    · exact gateBlock1_5
    · exact gateBlock1_6
    · exact gateBlock1_7
    · exact gateBlock1_8
    · exact gateBlock1_9
    · exact gateBlock1_10
    · exact gateBlock1_11
    · exact gateBlock1_12
    · exact gateBlock1_13
    · exact gateBlock1_14
    · exact gateBlock1_15
    · exact gateBlock1_16
    · exact gateBlock1_17
    · exact gateBlock1_18
    · exact gateBlock1_19
    · exact gateBlock1_20
    · exact gateBlock1_21
    · exact gateBlock1_22
    · exact gateBlock1_23
    · exact gateBlock1_24
    · exact gateBlock1_25
    · exact gateBlock1_26
    · exact gateBlock1_27
    · exact gateBlock1_28
    · exact gateBlock1_29
    · exact gateBlock1_30
    · exact gateBlock1_31
    · exact gateBlock1_32
    · exact gateBlock1_33
  · fin_cases i
    · exact gateBlock2_0
    · exact gateBlock2_1
    · exact gateBlock2_2
    · exact gateBlock2_3
    · exact gateBlock2_4
    · exact gateBlock2_5
    · exact gateBlock2_6
    · exact gateBlock2_7
    · exact gateBlock2_8
    · exact gateBlock2_9
    · exact gateBlock2_10
    · exact gateBlock2_11
    · exact gateBlock2_12
    · exact gateBlock2_13
    · exact gateBlock2_14
    · exact gateBlock2_15
    · exact gateBlock2_16
    · exact gateBlock2_17
    · exact gateBlock2_18
    · exact gateBlock2_19
    · exact gateBlock2_20
    · exact gateBlock2_21
    · exact gateBlock2_22
    · exact gateBlock2_23
    · exact gateBlock2_24
    · exact gateBlock2_25
    · exact gateBlock2_26
    · exact gateBlock2_27
    · exact gateBlock2_28
    · exact gateBlock2_29
    · exact gateBlock2_30
    · exact gateBlock2_31
    · exact gateBlock2_32
    · exact gateBlock2_33
  · fin_cases i
    · exact gateBlock3_0
    · exact gateBlock3_1
    · exact gateBlock3_2
    · exact gateBlock3_3
    · exact gateBlock3_4
    · exact gateBlock3_5
    · exact gateBlock3_6
    · exact gateBlock3_7
    · exact gateBlock3_8
    · exact gateBlock3_9
    · exact gateBlock3_10
    · exact gateBlock3_11
    · exact gateBlock3_12
    · exact gateBlock3_13
    · exact gateBlock3_14
    · exact gateBlock3_15
    · exact gateBlock3_16
    · exact gateBlock3_17
    · exact gateBlock3_18
    · exact gateBlock3_19
    · exact gateBlock3_20
    · exact gateBlock3_21
    · exact gateBlock3_22
    · exact gateBlock3_23
    · exact gateBlock3_24
    · exact gateBlock3_25
    · exact gateBlock3_26
    · exact gateBlock3_27
    · exact gateBlock3_28
    · exact gateBlock3_29
    · exact gateBlock3_30
    · exact gateBlock3_31
    · exact gateBlock3_32
    · exact gateBlock3_33
  · fin_cases i
    · exact gateBlock4_0
    · exact gateBlock4_1
    · exact gateBlock4_2
    · exact gateBlock4_3
    · exact gateBlock4_4
    · exact gateBlock4_5
    · exact gateBlock4_6
    · exact gateBlock4_7
    · exact gateBlock4_8
    · exact gateBlock4_9
    · exact gateBlock4_10
    · exact gateBlock4_11
    · exact gateBlock4_12
    · exact gateBlock4_13
    · exact gateBlock4_14
    · exact gateBlock4_15
    · exact gateBlock4_16
    · exact gateBlock4_17
    · exact gateBlock4_18
    · exact gateBlock4_19
    · exact gateBlock4_20
    · exact gateBlock4_21
    · exact gateBlock4_22
    · exact gateBlock4_23
    · exact gateBlock4_24
    · exact gateBlock4_25
    · exact gateBlock4_26
    · exact gateBlock4_27
    · exact gateBlock4_28
    · exact gateBlock4_29
    · exact gateBlock4_30
    · exact gateBlock4_31
    · exact gateBlock4_32
    · exact gateBlock4_33

theorem O2M3.branch_1_certificate  :
    let cols := branchColumns (256 : F) (1 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4 := by
  classical
  change ∃ cuts : Finset (Cut 3), _ ∧ ¬ Covered _ targetCols 4
  refine ⟨cuts, ?_, ?_⟩
  · intro cut hcut
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcut)
    exact cut_obstruction gateBlocks repBlocks i (cuts_checked i (List.mem_range.mp hi) cutBlocks)
  · intro cover
    apply main_obstruction
    rw [mainColumn_eq]
    apply transfer_cover _ _ _ ?_ cover
    intro u hu
    exact pruning_complete hu.1 hu.2 (fun i hi => charts_checked i hi chartBlocks fullBlocks)
