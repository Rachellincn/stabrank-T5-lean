import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

open O2M2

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

private theorem packPoint (bits : Bits 4) :
    ∃ code : Fin 16, point code.val = bits := by
  obtain ⟨code, hcode⟩ := packBits bits
  exact ⟨code, funext hcode⟩

private theorem pivotSublist {dim : ℕ} (pivot : Fin dim → Fin 4) (hpivot : StrictMono pivot) :
    ∃ (pivots : List (Fin 4)) (hlen : pivots.length = dim),
      pivots ∈ (List.finRange 4).sublists ∧
      pivot = fun pos => pivots.get (Fin.cast hlen.symm pos) := by
  have hlen : (List.ofFn pivot).length = dim := List.length_ofFn
  refine ⟨List.ofFn pivot, hlen, ?_, ?_⟩
  · apply List.mem_sublists.mpr
    apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    let indexMap : Fin (List.ofFn pivot).length → Fin (List.finRange 4).length :=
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

theorem O2M2.atlas_contains_quadratic_representatives (u : O2.Ket F 4) (hu : O2.IsQuadraticKet 256 u) :
    u ∈ atlas4 := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, hdim, hmono, hbase, hdirs, rfl⟩ := hu
  obtain ⟨pivots, hlen, hpivots, hpivot⟩ := pivotSublist pivot hmono
  subst dim
  have hpivotGet : pivot = pivots.get := hpivot
  rw [hpivotGet] at hbase hdirs ⊢
  obtain ⟨baseCode, hbaseCode⟩ := packPoint base
  choose dirIndex hdirIndex using fun pos => packPoint (dirs pos)
  obtain ⟨dirCode, hdirCode⟩ := packDigits (by decide : 1 < 16)
    (fun pos => (dirIndex pos).val) (fun pos => (dirIndex pos).isLt)
  have hdecodedDirs :
      (fun pos : Fin pivots.length => point (dirCode.val / 16 ^ pos.val % 16)) = dirs := by
    funext pos
    rw [hdirCode, hdirIndex]
  obtain ⟨linear, hlinear⟩ := packDigits (by decide : 1 < 4)
    (fun pos => (phase pos).val) (fun pos => ZMod.val_lt (phase pos))
  have hdecodedPhase :
      (fun pos => (linear.val / 4 ^ pos.val % 4 : ℕ) : Fin pivots.length → ZMod 4) = phase := by
    funext pos
    rw [hlinear, ZMod.natCast_zmod_val]
  obtain ⟨cross, hcross⟩ := packQuad hdim quad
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
  rw [atlas4]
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
