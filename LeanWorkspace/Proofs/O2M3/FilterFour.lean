import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

open O2M3

private theorem pack_four (bits : Bits 4) : ∃ code : Fin 16, O2M2.point code.val = bits := by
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
      simpa only [List.head!_cons, digits, List.getElem_ofFn] using
        Nat.mod_eq_of_lt (ZMod.val_lt (bits index))
    unfold O2M2.point
    rw [Nat.testBit_eq_decide_div_mod_eq, hread]
    exact (show ∀ digit : ZMod 2, (if decide (digit.val = 1) then 1 else 0) = digit by decide) _

private theorem pivot_eq_succAbove (pivot : Fin 4 → Fin 5) (hp : StrictMono pivot) :
    ∃ hole : Fin 5, pivot = hole.succAbove := by
  have hns : ¬ Function.Surjective pivot := by
    intro hs
    have hcard := Fintype.card_le_of_surjective pivot hs
    simp at hcard
  obtain ⟨hole, hhole⟩ := not_forall.mp hns
  have hsubset : Set.range pivot ⊆ Set.range hole.succAbove := by
    rintro _ ⟨index, rfl⟩
    exact Fin.exists_succAbove_eq (fun heq => hhole ⟨index, heq⟩)
  refine ⟨hole, hp.eq_of_range_eq (Fin.strictMono_succAbove hole) ?_⟩
  apply Set.eq_of_subset_of_ncard_le hsubset
  rw [Set.ncard_range_of_injective Fin.succAbove_right_injective,
    Set.ncard_range_of_injective hp.injective]

private def graphDirs (hole : Fin 5) (code : ℕ) (index : Fin 4) : Bits 5 :=
  fun coord => if coord = hole then O2M2.point code index
    else if coord = hole.succAbove index then 1 else 0

private theorem pack_directions (hole : Fin 5) (dirs : Fin 4 → Bits 5)
    (hdirs : ∀ index col, dirs index (hole.succAbove col) = if index = col then 1 else 0) :
    ∃ code : Fin 16, graphDirs hole code.val = dirs := by
  obtain ⟨code, hcode⟩ := pack_four (fun index => dirs index hole)
  refine ⟨code, ?_⟩
  funext index coord
  obtain rfl | hne := eq_or_ne coord hole
  · simpa [graphDirs] using congrFun hcode index
  · obtain ⟨col, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [hdirs]
    simp [graphDirs, hne, eq_comm]

private def insertZero (hole : Fin 5) (word : ℕ) : ℕ :=
  word % 2 ^ hole.val + 2 ^ (hole.val + 1) * (word / 2 ^ hole.val)

private def eraseBit (hole : Fin 5) (word : ℕ) : ℕ :=
  word % 2 ^ hole.val + 2 ^ hole.val * (word / 2 ^ (hole.val + 1))

private def normalWord (hole : Fin 5) (directions : ℕ) : ℕ :=
  insertZero hole directions + 2 ^ hole.val

private def shiftTable : List ℕ :=
  [0, 2, 1, 12, 1, 10, 9, 8, 1, 6, 5, 4, 3, 2, 1, 3,
   1, 6, 5, 4, 3, 2, 1, 3, 3, 2, 1, 3, 1, 5, 6, 15]

private def graphDelta (hole : Fin 5) (directions : ℕ) : Bits 4 :=
  O2M2.point (eraseBit hole (shiftTable.getD (normalWord hole directions) 0))

private abbrev pureZWeight (shift mask : Bits 5) : ℕ :=
  weight (fun index => (1 - shift index) * mask index)

private abbrev goodWeights (kind : Fin 9) (shift mask : Bits 5) : Prop :=
  weight shift = (badType kind).1 ∧ pureZWeight shift mask = (badType kind).2.1 ∧
    (badType kind).2.1 ≠ 0

private def graphMask (hole : Fin 5) (directions image : ℕ) (toggle : Bool) : Bits 5 :=
  O2M2.point (insertZero hole image ^^^ if toggle then normalWord hole directions else 0)

private def checkMask (hole : Fin 5) (directions image : ℕ) (toggle : Bool) : Bool :=
  let dirs := graphDirs hole directions
  let delta := graphDelta hole directions
  let shift := ∑ index, delta index • dirs index
  let mask := graphMask hole directions image toggle
  ((List.finRange 4).all fun index =>
    decide (dotProduct mask (dirs index) = O2M2.point image index)) &&
  ((List.finRange 9).any fun kind => decide (goodWeights kind shift mask))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem mask_blocks (hole : Fin 5) :
    ((List.range 16).all fun directions => (List.range 16).all fun image =>
      checkMask hole directions image false || checkMask hole directions image true) = true := by
  fin_cases hole <;> decide +kernel

private theorem graph_witness (hole : Fin 5) (dirs : Fin 4 → Bits 5)
    (hdirs : ∀ index col, dirs index (hole.succAbove col) = if index = col then 1 else 0)
    (polar : Bits 4 →ₗ[ZMod 2] Bits 4) :
    ∃ (delta : Bits 4) (mask : Bits 5) (kind : Fin 9),
      (∀ index, dotProduct mask (dirs index) = polar delta index) ∧
      goodWeights kind (∑ index, delta index • dirs index) mask := by
  obtain ⟨directions, rfl⟩ := pack_directions hole dirs hdirs
  let delta := graphDelta hole directions.val
  obtain ⟨image, himage⟩ := pack_four (polar delta)
  have hblock := List.all_eq_true.mp (mask_blocks hole) directions.val
    (List.mem_range.mpr directions.isLt)
  have hcheck := List.all_eq_true.mp hblock image.val (List.mem_range.mpr image.isLt)
  obtain ⟨toggle, htoggle⟩ : ∃ toggle, checkMask hole directions.val image.val toggle = true := by
    simp only [Bool.or_eq_true] at hcheck
    rcases hcheck with hfalse | htrue
    · exact ⟨false, hfalse⟩
    · exact ⟨true, htrue⟩
  simp only [checkMask, Bool.and_eq_true] at htoggle
  obtain ⟨hall, hsome⟩ := htoggle
  obtain ⟨kind, _, hkind⟩ := List.any_eq_true.mp hsome
  refine ⟨delta, graphMask hole directions.val image.val toggle, kind, ?_, of_decide_eq_true hkind⟩
  intro index
  have hindex : index ∈ List.finRange 4 := List.mem_finRange index
  have hdots := of_decide_eq_true (List.all_eq_true.mp hall index hindex)
  exact hdots.trans (congrFun himage index)

private def chartMap {dim : ℕ} (dirs : Fin dim → Bits 5) : Bits dim →ₗ[ZMod 2] Bits 5 :=
  Fintype.linearCombination (ZMod 2) dirs

private theorem chart_coordinates {dim : ℕ} (pivot : Fin dim → Fin 5) (base : Bits 5)
    (dirs : Fin dim → Bits 5) (hbase : ∀ index, base (pivot index) = 0)
    (hdirs : ∀ index col, dirs index (pivot col) = if index = col then 1 else 0)
    (coeffs : Bits dim) : (fun index => (base + chartMap dirs coeffs) (pivot index)) = coeffs := by
  funext index
  change base (pivot index) + (∑ col, coeffs col • dirs col) (pivot index) = coeffs index
  simp [hbase, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdirs, mul_ite]

private theorem chart_on {dim : ℕ} (pivot : Fin dim → Fin 5) (base : Bits 5)
    (dirs : Fin dim → Bits 5) (phase : Fin dim → ZMod 4) (quad : Fin dim → Fin dim → ZMod 2)
    (hbase : ∀ index, base (pivot index) = 0)
    (hdirs : ∀ index col, dirs index (pivot col) = if index = col then 1 else 0)
    (coeffs : Bits dim) : quadraticKet (256 : F) pivot base dirs phase quad
      (base + chartMap dirs coeffs) = 256 ^ (quadraticPhase phase quad coeffs).val := by
  let coords := fun index => (base + chartMap dirs coeffs) (pivot index)
  have hcoord : coords = coeffs := chart_coordinates pivot base dirs hbase hdirs coeffs
  change (if base + chartMap dirs coeffs = base + chartMap dirs coords then
    256 ^ (quadraticPhase phase quad coords).val else 0) = _
  rw [ite_eq_left (congrArg (fun vec => base + chartMap dirs vec) hcoord).symm, hcoord]

private theorem chart_off {dim : ℕ} (pivot : Fin dim → Fin 5) (base : Bits 5)
    (dirs : Fin dim → Bits 5) (phase : Fin dim → ZMod 4) (quad : Fin dim → Fin dim → ZMod 2)
    (point : Bits 5) (hout : ¬ ∃ coeffs, point = base + chartMap dirs coeffs) :
    quadraticKet (256 : F) pivot base dirs phase quad point = 0 := by
  exact ite_eq_right fun heq => hout ⟨fun index => point (pivot index), heq⟩

private theorem chart_card {dim : ℕ} (pivot : Fin dim → Fin 5) (base : Bits 5)
    (dirs : Fin dim → Bits 5) (phase : Fin dim → ZMod 4) (quad : Fin dim → Fin dim → ZMod 2)
    (hbase : ∀ index, base (pivot index) = 0)
    (hdirs : ∀ index col, dirs index (pivot col) = if index = col then 1 else 0) :
    (Finset.univ.filter fun point : Bits 5 =>
      quadraticKet (256 : F) pivot base dirs phase quad point ≠ 0).card = 2 ^ dim := by
  let embed : Bits dim → Bits 5 := fun coeffs => base + chartMap dirs coeffs
  have hinj : Function.Injective embed :=
    (show Function.LeftInverse (fun point index => point (pivot index)) embed from
      chart_coordinates pivot base dirs hbase hdirs).injective
  have hsupport : (Finset.univ.filter fun point : Bits 5 =>
      quadraticKet (256 : F) pivot base dirs phase quad point ≠ 0) = Finset.univ.image embed := by
    ext point
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    change _ ↔ ∃ coeffs, base + chartMap dirs coeffs = point
    constructor
    · intro hvalue
      by_contra hout
      exact hvalue (chart_off pivot base dirs phase quad point fun ⟨coeffs, heq⟩ =>
        hout ⟨coeffs, heq.symm⟩)
    · rintro ⟨coeffs, rfl⟩
      rw [chart_on pivot base dirs phase quad hbase hdirs]
      exact pow_ne_zero _ (by decide)
  rw [hsupport, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun]
  simp

private def phaseUnit (value : ZMod 4) : F := (256 : F) ^ value.val

private theorem imag_square : (256 : F) ^ 2 = -1 := by decide

private theorem imag_four : (256 : F) ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, imag_square, neg_one_sq]

private theorem phaseUnit_add (left right : ZMod 4) :
    phaseUnit (left + right) = phaseUnit left * phaseUnit right := by
  simp only [phaseUnit, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ imag_four).symm

private theorem phaseUnit_double (bit : ZMod 2) :
    phaseUnit (2 * (bit.val : ZMod 4)) = (-1 : F) ^ bit.val := by
  rw [← Nat.cast_two, ← Nat.cast_mul, phaseUnit, ZMod.val_natCast,
    ← pow_eq_pow_mod (2 * bit.val) imag_four, pow_mul, imag_square]

private theorem phase_cancellation (value shiftPhase : ZMod 4) (baseMask polarMask : ZMod 2) :
    -(shiftPhase + 2 * (baseMask.val : ZMod 4)) + 2 * ((baseMask + polarMask).val : ZMod 4) +
      (value + shiftPhase + 2 * (polarMask.val : ZMod 4)) = value := by
  revert value shiftPhase baseMask polarMask
  decide

private theorem angle_parity (shiftPhase : ZMod 4) (baseMask polarMask : ZMod 2)
    (hself : shiftPhase + shiftPhase + 2 * (polarMask.val : ZMod 4) = 0) :
    (-(shiftPhase + 2 * (baseMask.val : ZMod 4))).val % 2 = polarMask.val := by
  revert shiftPhase baseMask polarMask
  decide

private theorem chart_fixed {dim : ℕ} (pivot : Fin dim → Fin 5) (base : Bits 5)
    (dirs : Fin dim → Bits 5) (phase : Fin dim → ZMod 4) (quad : Fin dim → Fin dim → ZMod 2)
    (hbase : ∀ index, base (pivot index) = 0)
    (hdirs : ∀ index col, dirs index (pivot col) = if index = col then 1 else 0)
    (polar : Bits dim →ₗ[ZMod 2] Bits dim)
    (hpolar : ∀ left right, quadraticPhase phase quad (left + right) =
      quadraticPhase phase quad left + quadraticPhase phase quad right +
        2 * (dotProduct (polar right) left).val)
    (delta : Bits dim) (mask : Bits 5) (hmask : ∀ index, dotProduct mask (dirs index) = polar delta index) :
    let chart := quadraticKet (256 : F) pivot base dirs phase quad
    ∃ angle : ZMod 4, HermitianPauli ((chartMap dirs delta, mask), angle) ∧
      O2M2.pauliLinear 256 (chartMap dirs delta, mask) angle chart = chart := by
  let offset : ZMod 4 := quadraticPhase phase quad delta + 2 * (dotProduct mask base).val
  have dot_expand (coeffs : Bits dim) :
      dotProduct mask (chartMap dirs coeffs) = dotProduct (polar delta) coeffs := by
    change dotProduct mask (∑ index, coeffs index • dirs index) = _
    simp only [dotProduct_sum, dotProduct_smul, hmask, smul_eq_mul]
    exact Finset.sum_congr rfl fun index _ => mul_comm _ _
  refine ⟨-offset, ?_, ?_⟩
  · change (-offset).val % 2 = (dotProduct (chartMap dirs delta) mask).val
    rw [dotProduct_comm (chartMap dirs delta), dot_expand]
    apply angle_parity
    have hdouble : delta + delta = 0 := by
      funext index
      exact (show ∀ bit : ZMod 2, bit + bit = 0 by decide) (delta index)
    have hself := (hpolar delta delta).symm
    rw [hdouble] at hself
    simpa [quadraticPhase] using hself
  · funext point
    let chart := quadraticKet (256 : F) pivot base dirs phase quad
    change phaseUnit (-offset) * (-1 : F) ^ (dotProduct mask point).val *
      chart (point + chartMap dirs delta) = chart point
    by_cases hpoint : ∃ coeffs, point = base + chartMap dirs coeffs
    · obtain ⟨coeffs, rfl⟩ := hpoint
      change _ * _ * quadraticKet (256 : F) pivot base dirs phase quad _ =
        quadraticKet (256 : F) pivot base dirs phase quad _
      rw [add_assoc, ← map_add (chartMap dirs), chart_on pivot base dirs phase quad hbase hdirs,
        chart_on pivot base dirs phase quad hbase hdirs, dotProduct_add, ← phaseUnit_double,
        hpolar coeffs delta, dot_expand]
      change phaseUnit (-offset) * phaseUnit (2 * ((dotProduct mask base +
        dotProduct (polar delta) coeffs).val : ZMod 4)) * phaseUnit
          (quadraticPhase phase quad coeffs + quadraticPhase phase quad delta +
            2 * (dotProduct (polar delta) coeffs).val) = phaseUnit (quadraticPhase phase quad coeffs)
      simp only [← phaseUnit_add, offset, phase_cancellation]
    · have htranslated : ¬ ∃ coeffs, point + chartMap dirs delta = base + chartMap dirs coeffs := by
        rintro ⟨coeffs, heq⟩
        refine hpoint ⟨coeffs - delta, ?_⟩
        rw [map_sub, ← add_sub_assoc, ← heq, add_sub_cancel_right]
      rw [show chart point = 0 from chart_off pivot base dirs phase quad point hpoint,
        show chart (point + chartMap dirs delta) = 0 from chart_off pivot base dirs phase quad _ htranslated,
        mul_zero]

theorem O2M3.quadratic_support_dimension_four (u : O2.Ket F 5) (hu : u ∈ quadraticRays 5) (hsize : (Finset.univ.filter fun x : O2.Bits 5 => u x ≠ 0).card = 16) :
    u ∈ survivors ∨ ∃ label : SignedPauli 5, BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 u = u := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, _, hpivot, hbase, hdirs, rfl⟩ := hu
  rw [chart_card pivot base dirs phase quad hbase hdirs] at hsize
  have hdim : dim = 4 := Nat.pow_right_injective (by decide : 2 ≤ 2) hsize
  subst dim
  obtain ⟨hole, rfl⟩ := pivot_eq_succAbove pivot hpivot
  obtain ⟨polar, hpolar, _⟩ := O2M2.symmetric_polarization phase quad
  obtain ⟨delta, mask, kind, hmask, hweight, hpure, hpure_nonzero⟩ := graph_witness hole dirs hdirs polar
  obtain ⟨angle, hhermitian, hfix⟩ := chart_fixed hole.succAbove base dirs phase quad hbase hdirs
    polar hpolar delta mask hmask
  exact Or.inr ⟨((chartMap dirs delta, mask), angle),
    ⟨hhermitian, kind, hweight, hpure, fun hzero => (hpure_nonzero hzero).elim⟩, hfix⟩
