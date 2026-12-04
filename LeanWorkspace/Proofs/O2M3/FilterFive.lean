import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

open O2M3
open O2M2 (point)

private theorem fullSupportPhase (u : Ket F 5) (hu : u ∈ quadraticRays 5)
    (hsize : (Finset.univ.filter fun x : Bits 5 => u x ≠ 0).card = 32) :
    ∃ (phase : Fin 5 → ZMod 4) (quad : Fin 5 → Fin 5 → ZMod 2),
      u = fun x => (256 : F) ^ (quadraticPhase phase quad x).val := by
  have hcard (dim : ℕ) : Fintype.card (Bits dim) = 2 ^ dim := by
    simp [Bits, ZMod.card]
  have hall : (Finset.univ.filter fun x : Bits 5 => u x ≠ 0) = Finset.univ :=
    Finset.eq_univ_of_card _ (hsize.trans (hcard 5).symm)
  have hnz (x : Bits 5) : u x ≠ 0 := by
    have hx : x ∈ (Finset.univ.filter fun x : Bits 5 => u x ≠ 0) := hall.symm ▸ Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  obtain ⟨dim, pivot, base, dirs, phase, quad, hdim, hmono, _, _, hu⟩ := hu
  let coord (x : Bits 5) : Bits dim := fun pos => x (pivot pos)
  have hexpand (x : Bits 5) : x = base + ∑ pos, coord x pos • dirs pos := by
    by_contra hne
    apply hnz x
    rw [hu]
    exact ite_eq_right hne
  have hinj : Function.Injective coord := fun left right heq =>
    (hexpand left).trans ((congrArg (fun t : Bits dim => base + ∑ pos, t pos • dirs pos) heq).trans
      (hexpand right).symm)
  have hbound := Fintype.card_le_of_injective coord hinj
  rw [hcard, hcard] at hbound
  have hdimEq : dim = 5 := le_antisymm hdim ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbound)
  subst dim
  have hpivot : pivot = id := hmono.eq_id
  refine ⟨phase, quad, funext fun x => ?_⟩
  have hc : coord x = x := by ext pos; simp [coord, hpivot]
  rw [hu]
  change (if x = base + ∑ pos, coord x pos • dirs pos then
    (256 : F) ^ (quadraticPhase phase quad (coord x)).val else 0) = _
  rw [ite_eq_left (hexpand x), hc]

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

private def bitValue (bit : Bool) : ZMod 2 := if bit then 1 else 0

private theorem point_surj (bits : Bits 5) : ∃ word : Fin 32, point word.val = bits := by
  obtain ⟨word, hword⟩ := packDigits (by decide : 1 < 2)
    (fun pos => (bits pos).val) (fun pos => ZMod.val_lt (bits pos))
  refine ⟨word, funext fun pos => ?_⟩
  rw [point, Nat.testBit_eq_decide_div_mod_eq, hword]
  have hbit : ∀ digit : ZMod 2, (if digit.val = 1 then 1 else 0) = digit := by decide
  simpa only [decide_eq_true_eq] using hbit (bits pos)

private def crossIndex (row col : ℕ) : ℕ := col * (col - 1) / 2 + row

private def edge (graph : ℕ) (row col : Fin 5) : ZMod 2 :=
  bitValue (graph.testBit (crossIndex row.val col.val))

private def digit (code index : ℕ) : ℕ := code / 4 ^ index % 4

private def coeff (code : ℕ) (index : Fin 5) : ZMod 4 := digit code index.val

private theorem packPhase (phase : Fin 5 → ZMod 4) (quad : Fin 5 → Fin 5 → ZMod 2) :
    ∃ graph code : Fin 1024,
      ∀ x, quadraticPhase phase quad x = quadraticPhase (coeff code.val) (edge graph.val) x := by
  obtain ⟨code, hcode⟩ := packDigits (by decide : 1 < 4)
    (fun pos => (phase pos).val) (fun pos => ZMod.val_lt (phase pos))
  have hcoeff : coeff code.val = phase := by
    funext pos
    rw [coeff, digit, hcode, ZMod.natCast_zmod_val]
  have hbound : ∀ row col : Fin 5, row < col → crossIndex row.val col.val < 10 := by decide
  have hunique : ∀ row col rr cc : Fin 5, row < col → rr < cc →
      crossIndex row.val col.val = crossIndex rr.val cc.val → row = rr ∧ col = cc := by decide
  let slot (pair : {pair : Fin 5 × Fin 5 // pair.1 < pair.2}) : Fin 10 :=
    ⟨crossIndex pair.val.1.val pair.val.2.val, hbound _ _ pair.property⟩
  have hslot : Function.Injective slot := by
    intro first second heq
    obtain ⟨hrow, hcol⟩ := hunique _ _ _ _ first.property second.property (congrArg Fin.val heq)
    exact Subtype.ext (Prod.ext hrow hcol)
  let read := Function.extend slot (fun pair => quad pair.val.1 pair.val.2) (fun _ => 0)
  obtain ⟨graph, hgraph⟩ := packDigits (by decide : 1 < 2)
    (fun pos => (read pos).val) (fun pos => ZMod.val_lt (read pos))
  have hedge (row col : Fin 5) (hlt : row < col) : edge graph.val row col = quad row col := by
    let pair : {pair : Fin 5 × Fin 5 // pair.1 < pair.2} := ⟨(row, col), hlt⟩
    change bitValue (graph.val.testBit (slot pair).val) = _
    rw [Nat.testBit_eq_decide_div_mod_eq, hgraph]
    have hbit : ∀ value : ZMod 2, bitValue (decide (value.val = 1)) = value := by decide
    rw [hbit]
    exact hslot.extend_apply _ _ _
  refine ⟨graph, code, fun x => ?_⟩
  rw [hcoeff, quadraticPhase, quadraticPhase]
  congr 3
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  by_cases hlt : row < col <;> simp [hlt, hedge]

private def bitPhase : ZMod 2 →+ ZMod 4 where
  toFun bit := 2 * (bit.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

private theorem bitPhase_natCast (number : ℕ) :
    bitPhase (number : ZMod 2) = 2 * (number : ZMod 4) := by
  calc
    bitPhase (number : ZMod 2) = bitPhase (number • (1 : ZMod 2)) := by rw [nsmul_one]
    _ = number • bitPhase 1 := map_nsmul _ _ _
    _ = 2 * (number : ZMod 4) := by
      rw [show bitPhase 1 = 2 from rfl, nsmul_eq_mul, mul_comm]

private theorem linearPhase_add (coeff : ZMod 4) (left right : ZMod 2) :
    coeff * ((left + right).val : ZMod 4) =
      coeff * left.val + coeff * right.val + bitPhase ((coeff.val : ZMod 2) * right * left) := by
  decide +revert

private def offMatrix (graph : ℕ) (row col : Fin 5) : ZMod 2 :=
  (if row < col then edge graph row col else 0) + (if col < row then edge graph col row else 0)

private def polarMask (graph : ℕ) (phase : Fin 5 → ZMod 4) (shift : Bits 5) : Bits 5 :=
  fun row => (phase row).val * shift row + ∑ col, offMatrix graph row col * shift col

private theorem phase_polar (graph : ℕ) (phase : Fin 5 → ZMod 4) (left right : Bits 5) :
    quadraticPhase phase (edge graph) (left + right) =
      quadraticPhase phase (edge graph) left + quadraticPhase phase (edge graph) right +
        bitPhase (dotProduct (polarMask graph phase right) left) := by
  let upper (row col : Fin 5) := if row < col then edge graph row col else 0
  let linearPart (bits : Bits 5) : ZMod 4 := ∑ idx, phase idx * (bits idx).val
  let quadPart (bits : Bits 5) : ZMod 2 := ∑ row, ∑ col, upper row col * bits row * bits col
  let diagPolar : ZMod 2 := ∑ idx, ((phase idx).val : ZMod 2) * right idx * left idx
  let offPolar : ZMod 2 :=
    ∑ row, ∑ col, upper row col * (left row * right col + right row * left col)
  have hsplit (bits : Bits 5) :
      quadraticPhase phase (edge graph) bits = linearPart bits + bitPhase (quadPart bits) := by
    rw [quadraticPhase, ← bitPhase_natCast]
    congr 2
    simp only [quadPart, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro col _
    by_cases hlt : row < col <;> simp [upper, hlt, Nat.cast_mul]
  have hdot : dotProduct (polarMask graph phase right) left = diagPolar + offPolar := by
    simp only [dotProduct, polarMask, add_mul, Finset.sum_add_distrib, diagPolar, offPolar]
    congr 1
    calc
      _ = (∑ row, ∑ col, upper row col * (left row * right col)) +
            (∑ row, ∑ col, upper col row * (right col * left row)) := by
          simp only [← Finset.sum_add_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun row _ => Finset.sum_congr rfl (fun col _ => ?_))
          change ((upper row col + upper col row) * right col) * left row = _
          ring
      _ = _ := by
          rw [Finset.sum_comm (f := fun row col => upper col row * (right col * left row))]
          simp only [mul_add, Finset.sum_add_distrib]
  have hlinear : linearPart (left + right) = linearPart left + linearPart right + bitPhase diagPolar := by
    simp only [linearPart, diagPolar, map_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun idx _ => linearPhase_add (phase idx) (left idx) (right idx)
  have hquad : quadPart (left + right) = quadPart left + quadPart right + offPolar := by
    simp only [quadPart, offPolar, ← Finset.sum_add_distrib, Pi.add_apply]
    refine Finset.sum_congr rfl (fun row _ => Finset.sum_congr rfl (fun col _ => ?_))
    ring
  simp only [hsplit, hdot, hlinear, hquad, map_add]
  abel

private def unitPhase (phase : ZMod 4) : F := (256 : F) ^ phase.val

private theorem imagFourth : (256 : F) ^ 4 = 1 := by decide

private theorem unitPhase_add (left right : ZMod 4) :
    unitPhase (left + right) = unitPhase left * unitPhase right := by
  simp only [unitPhase, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ imagFourth).symm

private theorem unitPhase_bit (bit : ZMod 2) : unitPhase (bitPhase bit) = (-1 : F) ^ bit.val := by
  decide +revert

private theorem polar_fixes (graph : ℕ) (phase : Fin 5 → ZMod 4) (shift : Bits 5) :
    let ket : Ket F 5 := fun x => unitPhase (quadraticPhase phase (edge graph) x)
    O2M2.pauliLinear 256 (shift, polarMask graph phase shift)
      (-quadraticPhase phase (edge graph) shift) ket = ket := by
  intro ket
  funext point
  change unitPhase (-quadraticPhase phase (edge graph) shift) *
      (-1 : F) ^ (dotProduct (polarMask graph phase shift) point).val *
      unitPhase (quadraticPhase phase (edge graph) (point + shift)) = _
  rw [phase_polar, ← unitPhase_bit, ← unitPhase_add, ← unitPhase_add]
  congr 1
  generalize quadraticPhase phase (edge graph) shift = angle
  generalize quadraticPhase phase (edge graph) point = value
  generalize dotProduct (polarMask graph phase shift) point = bit
  revert angle value bit
  decide

private theorem polar_hermitian (graph : ℕ) (phase : Fin 5 → ZMod 4) (shift : Bits 5) :
    HermitianPauli ((shift, polarMask graph phase shift), -quadraticPhase phase (edge graph) shift) := by
  have hz : (0 : Bits 5) = shift + shift := by
    funext pos
    exact (show ∀ bit : ZMod 2, 0 = bit + bit by decide) (shift pos)
  have hpolar := phase_polar graph phase shift shift
  rw [← hz, show quadraticPhase phase (edge graph) 0 = 0 by simp [quadraticPhase]] at hpolar
  rw [HermitianPauli, dotProduct_comm]
  exact (show ∀ (angle : ZMod 4) (bit : ZMod 2), 0 = angle + angle + bitPhase bit →
    (-angle).val % 2 = bit.val by decide) _ _ hpolar

private def sumFive {α : Type} [Add α] (terms : ℕ → α) : α :=
  terms 0 + (terms 1 + (terms 2 + (terms 3 + terms 4)))

private theorem sumFive_eq {α : Type} [AddCommMonoid α] (terms : ℕ → α) :
    (∑ row : Fin 5, terms row.val) = sumFive terms := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, sumFive]
  rfl

private theorem sumFive_mod {radix : ℕ} (terms : ℕ → ℕ) :
    sumFive (fun row => (terms row : ZMod radix)) = (sumFive terms : ℕ) := by
  simp only [sumFive, Nat.cast_add]

private def bitNat (word index : ℕ) : ℕ := if word.testBit index then 1 else 0

private theorem bitNat_lt (word index : ℕ) : bitNat word index < 2 := by
  unfold bitNat
  split <;> decide

private theorem point_val (word : ℕ) (index : Fin 5) :
    (point word index).val = bitNat word index.val := by
  unfold point bitNat
  split <;> rfl

private theorem digit_lt (code index : ℕ) : digit code index < 4 := Nat.mod_lt _ (by decide)

private def upperNat (graph row col : ℕ) : ℕ :=
  if row < col then bitNat graph (crossIndex row col) else 0

private def phaseWord (graph code word : ℕ) : ℕ :=
  (sumFive (fun row => digit code row * bitNat word row) +
    2 * sumFive (fun row => sumFive (fun col =>
      upperNat graph row col * bitNat word row * bitNat word col))) % 4

private theorem phaseWord_eq (graph code word : ℕ) :
    (quadraticPhase (coeff code) (edge graph) (point word)).val = phaseWord graph code word := by
  have hlinear : (∑ row : Fin 5, coeff code row * ((point word row).val : ZMod 4)) =
      (sumFive (fun row => digit code row * bitNat word row) : ℕ) := by
    simp only [coeff, point_val, ← Nat.cast_mul]
    rw [sumFive_eq (fun row => ((digit code row * bitNat word row : ℕ) : ZMod 4)), sumFive_mod]
  have hcross : (∑ row : Fin 5, ∑ col : Fin 5, if row < col then
      (edge graph row col).val * (point word row).val * (point word col).val else 0) =
      sumFive (fun row => sumFive (fun col => upperNat graph row col * bitNat word row * bitNat word col)) := by
    rw [← sumFive_eq]
    apply Finset.sum_congr rfl
    intro row _
    rw [← sumFive_eq]
    apply Finset.sum_congr rfl
    intro col _
    have hedge : (edge graph row col).val = bitNat graph (crossIndex row.val col.val) := by
      unfold edge bitValue bitNat
      split <;> rfl
    by_cases hlt : row.val < col.val <;> simp [upperNat, show row < col ↔ row.val < col.val from Iff.rfl,
      hlt, hedge, point_val]
  rw [quadraticPhase, hlinear, hcross, ← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
  rfl

private def offDot (graph word row : ℕ) : ℕ :=
  sumFive (fun col => (upperNat graph row col + upperNat graph col row) * bitNat word col)

private def maskBit (graph code word row : ℕ) : ℕ :=
  (digit code row * bitNat word row + offDot graph word row) % 2

private theorem maskBit_eq (graph code word : ℕ) (row : Fin 5) :
    (polarMask graph (coeff code) (point word) row).val = maskBit graph code word row.val := by
  have hpoint (col : Fin 5) : point word col = (bitNat word col.val : ZMod 2) := by
    rw [← point_val, ZMod.natCast_zmod_val]
  have hoff (col : Fin 5) : offMatrix graph row col =
      ((upperNat graph row.val col.val + upperNat graph col.val row.val : ℕ) : ZMod 2) := by
    have hedge (left right : Fin 5) : edge graph left right =
        (bitNat graph (crossIndex left.val right.val) : ZMod 2) := by
      unfold edge bitValue bitNat
      split <;> rfl
    unfold offMatrix upperNat
    push_cast
    simp only [hedge]
    rfl
  unfold polarMask
  simp only [coeff, ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt _ _), hpoint, hoff, ← Nat.cast_mul]
  rw [sumFive_eq (fun col => ((upperNat graph row.val col + upperNat graph col row.val) *
    bitNat word col : ℕ) : ℕ → ZMod 2), sumFive_mod, ← Nat.cast_add]
  rfl

private def wordWeight (word : ℕ) : ℕ := sumFive (bitNat word)

private def outsideWeight (graph word : ℕ) : ℕ :=
  sumFive (fun row => (1 - bitNat word row) * (offDot graph word row % 2))

private def insideWeight (graph code word : ℕ) : ℕ :=
  sumFive (fun row => bitNat word row * maskBit graph code word row)

private theorem wordWeight_eq (word : ℕ) : weight (point (n := 5) word) = wordWeight word := by
  simp only [weight, point_val, wordWeight, sumFive_eq]

private theorem outsideWeight_eq (graph code word : ℕ) :
    weight (fun row => (1 - point word row) * polarMask graph (coeff code) (point word) row) =
      outsideWeight graph word := by
  have hbit : ∀ left right : ZMod 2, ((1 - left) * right).val = (1 - left.val) * right.val := by
    decide
  unfold weight outsideWeight
  simp only [hbit, point_val, maskBit_eq, ← sumFive_eq]
  apply Finset.sum_congr rfl
  intro row _
  unfold maskBit
  have hbit := bitNat_lt word row.val
  interval_cases bitNat word row.val <;> simp

private theorem insideWeight_eq (graph code word : ℕ) :
    weight (fun row => point word row * polarMask graph (coeff code) (point word) row) =
      insideWeight graph code word := by
  have hbit : ∀ left right : ZMod 2, (left * right).val = left.val * right.val := by decide
  simp only [weight, hbit, point_val, maskBit_eq, insideWeight]
  exact sumFive_eq (fun row => bitNat word row * maskBit graph code word row)

private def outsideRow (graph : ℕ) : Option (ℕ × Fin 9) :=
  ([1, 2, 4, 8, 16, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24] : List ℕ).findSome? fun shift =>
    let outside := outsideWeight graph shift
    if wordWeight shift == 1 then
      if outside == 1 then some (shift, 0) else if outside == 3 then some (shift, 1) else none
    else
      if outside == 2 then some (shift, 4) else none

private def outsideCheck (graph : ℕ) : Bool :=
  if graph == 0 || graph == 1023 then true else
    match outsideRow graph with
    | none => false
    | some (shift, kind) =>
      (wordWeight shift == (badType kind).1) &&
      (outsideWeight graph shift == (badType kind).2.1) && ((badType kind).2.1 != 0)

private def graphChunk (high : Fin 32) : Bool :=
  (List.range 32).all fun low => outsideCheck (32 * high.val + low)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem graphChunks : ∀ high : Fin 32, graphChunk high = true := by
  intro high
  fin_cases high <;> decide +kernel

private theorem chunk_sound (check : ℕ → Bool)
    (hchunks : ∀ high : Fin 32, ((List.range 32).all fun low => check (32 * high.val + low)) = true)
    (word : Fin 1024) : check word.val = true := by
  have hhigh : word.val / 32 < 32 := by omega
  have hlow : word.val % 32 ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hcheck := List.all_eq_true.mp (hchunks ⟨word.val / 32, hhigh⟩) _ hlow
  rwa [show 32 * (word.val / 32) + word.val % 32 = word.val by omega] at hcheck

private theorem outside_sound (graph : Fin 1024) (code : ℕ) (hzero : graph.val ≠ 0)
    (hfull : graph.val ≠ 1023) :
    ∃ shift : Bits 5,
      BadPauli ((shift, polarMask graph.val (coeff code) shift),
        -quadraticPhase (coeff code) (edge graph.val) shift) := by
  have hc := chunk_sound outsideCheck graphChunks graph
  simp only [outsideCheck, beq_eq_false_iff_ne.mpr hzero, beq_eq_false_iff_ne.mpr hfull,
    Bool.false_or, Bool.false_eq_true, ite_false] at hc
  split at hc
  · contradiction
  · rename_i shift kind _
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
    obtain ⟨⟨hw, hz⟩, hnz⟩ := hc
    refine ⟨point shift, polar_hermitian _ _ _, kind, ?_, ?_, fun heq => (hnz heq).elim⟩
    · rwa [wordWeight_eq]
    · rwa [outsideWeight_eq]

private def exceptionalGraph (complete : Bool) : ℕ := if complete then 1023 else 0

private def pureCheck (graph code shift : ℕ) : Bool :=
  (wordWeight shift == 2) && (outsideWeight graph shift == 0) &&
  ((insideWeight graph code shift + 4 - phaseWord graph code shift) % 4 == 2)

private def exceptionalShift (graph code : ℕ) : Option ℕ :=
  [3, 5, 9, 17].find? (pureCheck graph code)

private def parityWord (code : ℕ) : ℕ :=
  sumFive fun row => 2 ^ row * (digit code row % 2)

private def orbitKind (complete : Bool) (code : ℕ) : Fin 4 :=
  if complete then
    if wordWeight (parityWord code) % 2 == (digit code 0 / 2) ^^^ (digit code 0 % 2) then 2 else 3
  else
    if digit code 0 < 2 then 0 else 1

private def orbitFlips (kind : Fin 4) (code : ℕ) : Fin 32 :=
  ⟨(parityWord code ^^^ (![31, 31, 24, 25] : Fin 4 → ℕ) kind) % 32, Nat.mod_lt _ (by decide)⟩

private def anchorKind (kind : Fin 4) : Fin 7 := ⟨kind.val + 3, by omega⟩

private def anchorAngle (kind : Fin 4) (word : ℕ) : ℕ :=
  let planes : ℕ × ℕ := ![(2523490710, 394165992), (2523490710, 2165774206),
    (16776960, 3900801512), (2857719210, 1115783490)] kind
  bitNat planes.1 word + 2 * bitNat planes.2 word

private def flipWeight (word flips : ℕ) : ℕ :=
  sumFive fun row => bitNat flips row * bitNat word row

private def orbitCheck (complete : Bool) (code word : ℕ) : Bool :=
  let kind := orbitKind complete code
  let flips := (orbitFlips kind code).val
  (phaseWord (exceptionalGraph complete) code word + anchorAngle kind flips) % 4 ==
    (flipWeight word flips + anchorAngle kind (word ^^^ flips)) % 4

private def exceptionalCheck (complete : Bool) (code : ℕ) : Bool :=
  match exceptionalShift (exceptionalGraph complete) code with
  | some _ => true
  | none => (List.range 32).all (orbitCheck complete code)

private def exceptionalChunk (complete : Bool) (high : Fin 32) : Bool :=
  (List.range 32).all fun low => exceptionalCheck complete (32 * high.val + low)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem exceptionalChunks (complete : Bool) : ∀ high : Fin 32,
    exceptionalChunk complete high = true := by
  intro high
  cases complete <;> fin_cases high <;> decide +kernel

private theorem point_xor (left right : ℕ) :
    point (left ^^^ right) = (point left + point right : Bits 5) := by
  have hbit : ∀ left right : Bool, bitValue (left ^^ right) = bitValue left + bitValue right := by decide
  funext pos
  exact (congrArg bitValue (Nat.testBit_xor left right pos.val)).trans (hbit _ _)

set_option maxHeartbeats 0 in
private theorem anchorAngle_eq : ∀ (kind : Fin 4) (word : Fin 32),
    anchor (anchorKind kind) (point word.val) = unitPhase (anchorAngle kind word.val : ZMod 4) := by
  intro kind
  fin_cases kind <;> decide +kernel

private theorem flipWeight_eq (word flips : ℕ) :
    (∑ row : Fin 5, (point flips row).val * (point word row).val) = flipWeight word flips := by
  simp only [point_val, flipWeight]
  exact sumFive_eq (fun row => bitNat flips row * bitNat word row)

private theorem unitPhase_natCast (number : ℕ) :
    unitPhase (number : ZMod 4) = (256 : F) ^ number := by
  rw [unitPhase, ZMod.val_natCast, ← pow_eq_pow_mod number imagFourth]

private theorem unitPhase_ne_zero (angle : ZMod 4) : unitPhase angle ≠ 0 :=
  pow_ne_zero _ (by decide)

private theorem orbit_sound (complete : Bool) (code : ℕ)
    (hcheck : (List.range 32).all (orbitCheck complete code) = true) :
    (fun x => unitPhase (quadraticPhase (coeff code) (edge (exceptionalGraph complete)) x)) ∈ survivors := by
  let kind := orbitKind complete code
  let flips := orbitFlips kind code
  let offset : ZMod 4 := anchorAngle kind flips.val
  refine ⟨anchorKind kind, Equiv.refl _, point flips.val, unitPhase (-offset), unitPhase_ne_zero _, ?_⟩
  funext x
  obtain ⟨word, rfl⟩ := point_surj x
  have hc := List.all_eq_true.mp hcheck word.val (List.mem_range.mpr word.isLt)
  change (phaseWord (exceptionalGraph complete) code word.val + anchorAngle kind flips.val) % 4 ==
    (flipWeight word.val flips.val + anchorAngle kind (word.val ^^^ flips.val)) % 4 at hc
  have hangle : quadraticPhase (coeff code) (edge (exceptionalGraph complete)) (point word.val) + offset =
      (flipWeight word.val flips.val : ZMod 4) + (anchorAngle kind (word.val ^^^ flips.val) : ZMod 4) := by
    have hphase : quadraticPhase (coeff code) (edge (exceptionalGraph complete)) (point word.val) =
        (phaseWord (exceptionalGraph complete) code word.val : ZMod 4) := by
      rw [← phaseWord_eq, ZMod.natCast_zmod_val]
    apply ZMod.val_injective 4
    rw [hphase]
    simpa only [offset, ← Nat.cast_add, ZMod.val_natCast] using (beq_iff_eq.mp hc)
  have hbound : word.val ^^^ flips.val < 32 := Nat.xor_lt_two_pow (n := 5) word.isLt flips.isLt
  change unitPhase _ = unitPhase (-offset) *
    ((256 : F) ^ (∑ row : Fin 5, (point flips.val row).val * (point word.val row).val) *
      anchor (anchorKind kind) (point word.val + point flips.val))
  rw [flipWeight_eq, ← point_xor, anchorAngle_eq kind ⟨_, hbound⟩, ← unitPhase_natCast,
    ← unitPhase_add, ← unitPhase_add, ← hangle]
  congr 1
  abel

private theorem pure_sound (graph code shift : ℕ) (hcheck : pureCheck graph code shift = true) :
    BadPauli ((point shift, polarMask graph (coeff code) (point shift)),
      -quadraticPhase (coeff code) (edge graph) (point shift)) := by
  simp only [pureCheck, Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨hw, hz⟩, hs⟩ := hcheck
  refine ⟨polar_hermitian _ _ _, 2, ?_, ?_, fun _ => ?_⟩
  · exact (wordWeight_eq _).trans hw
  · exact (outsideWeight_eq _ _ _).trans hz
  · change -(quadraticPhase (coeff code) (edge graph) (point shift)) +
      (weight (fun row => point shift row * polarMask graph (coeff code) (point shift) row) : ZMod 4) = 2
    rw [insideWeight_eq, ← show (phaseWord graph code shift : ZMod 4) =
      quadraticPhase (coeff code) (edge graph) (point shift) by
        rw [← phaseWord_eq, ZMod.natCast_zmod_val]]
    have hbound : phaseWord graph code shift < 4 := Nat.mod_lt _ (by decide)
    have hcast : ((insideWeight graph code shift + 4 - phaseWord graph code shift : ℕ) : ZMod 4) = 2 := by
      apply ZMod.val_injective 4
      exact hs
    rw [Nat.cast_sub (by omega), Nat.cast_add, show ((4 : ℕ) : ZMod 4) = 0 by decide,
      add_zero, sub_eq_add_neg, add_comm] at hcast
    exact hcast

private theorem exceptional_sound (complete : Bool) (code : Fin 1024) :
    let graph := exceptionalGraph complete
    let ket : Ket F 5 := fun x => unitPhase (quadraticPhase (coeff code.val) (edge graph) x)
    ket ∈ survivors ∨ ∃ label : SignedPauli 5,
      BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 ket = ket := by
  have hc := chunk_sound (exceptionalCheck complete) (exceptionalChunks complete) code
  unfold exceptionalCheck at hc
  split at hc
  · rename_i shift hshift
    have hp := List.find?_some hshift
    exact Or.inr ⟨_, pure_sound _ _ _ hp, polar_fixes _ _ _⟩
  · exact Or.inl (orbit_sound complete code.val hc)

theorem O2M3.quadratic_support_dimension_five (u : O2.Ket F 5) (hu : u ∈ quadraticRays 5) (hsize : (Finset.univ.filter fun x : O2.Bits 5 => u x ≠ 0).card = 32) :
    u ∈ survivors ∨ ∃ label : SignedPauli 5, BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 u = u := by
  obtain ⟨phase, quad, hu⟩ := fullSupportPhase u hu hsize
  obtain ⟨graph, code, hphase⟩ := packPhase phase quad
  rw [hu]
  simp only [hphase]
  by_cases hzero : graph.val = 0
  · rw [hzero]
    exact exceptional_sound false code
  by_cases hfull : graph.val = 1023
  · rw [hfull]
    exact exceptional_sound true code
  obtain ⟨shift, hbad⟩ := outside_sound graph code.val hzero hfull
  exact Or.inr ⟨_, hbad, polar_fixes _ _ _⟩
