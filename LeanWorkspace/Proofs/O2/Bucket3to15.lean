import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.FiniteImag
import LeanWorkspace.Proofs.O2.Nonzero4
import LeanWorkspace.Proofs.O2.NormalizeRays
import LeanWorkspace.Proofs.O2.SortedRuns

open Matrix
open scoped BigOperators

open O2

private abbrev F := ZMod 65537

private instance prime65537 : Fact (Nat.Prime 65537) := ⟨fermat_prime_gaussian_reduction.1⟩

private def point (index : Fin 16) : Bits 4 :=
  fun position => if index.val.testBit position.val then 1 else 0

private theorem point_surjective : Function.Surjective point := by
  change ∀ x : Bits 4, ∃ index, point index = x
  decide +kernel

private theorem point_index (index : Fin 16) : bitIndex (point index) = index.val := by
  revert index
  decide +kernel

private def bitXor (left right : Fin 16) : Fin 16 :=
  ⟨(left.val ^^^ right.val) % 16, Nat.mod_lt _ (by decide)⟩

private theorem point_xor (left right : Fin 16) :
    point (bitXor left right) = point left + point right := by
  revert left right
  decide +kernel

private theorem point_injective : Function.Injective point := by
  intro left right heq
  apply Fin.ext
  simpa only [point_index] using congrArg bitIndex heq

private theorem zipWith_ofFn {α β γ : Type} {dim : ℕ} (combine : α → β → γ)
    (left : Fin dim → α) (right : Fin dim → β) :
    List.zipWith combine (List.ofFn left) (List.ofFn right) =
      List.ofFn (fun index => combine (left index) (right index)) := by
  induction dim with
  | zero => simp
  | succ dim ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

private def tuples {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | choices :: rest => choices.flatMap fun value => (tuples rest).map (value :: ·)

private theorem mem_tuples {α : Type} {dim : ℕ} (choices : Fin dim → List α)
    (values : Fin dim → α) (hvalues : ∀ index, values index ∈ choices index) :
    List.ofFn values ∈ tuples (List.ofFn choices) := by
  induction dim with
  | zero => simp [tuples]
  | succ dim ih =>
    simp only [List.ofFn_succ, tuples, List.mem_flatMap, List.mem_map]
    exact ⟨values 0, hvalues 0, _, ih _ _ (fun index => hvalues index.succ), rfl⟩

private def pivotLists : List (List (Fin 4)) := (List.finRange 4).sublists

private theorem mem_pivotLists {dim : ℕ} (pivot : Fin dim → Fin 4)
    (hmono : StrictMono pivot) : List.ofFn pivot ∈ pivotLists := by
  apply List.mem_sublists.mpr
  apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
  · apply List.subperm_of_subset (List.pairwise_ofFn.mpr hmono).nodup
    intro coord _
    exact List.mem_finRange coord
  · exact List.pairwise_ofFn.mpr fun _ _ hlt => (hmono hlt).le
  · decide

private def bases (pivots : List (Fin 4)) : List (Fin 16) :=
  (List.finRange 16).filter fun base => pivots.all fun pos => point base pos == 0

private def directions (pivots : List (Fin 4)) : List (List (Fin 16)) :=
  tuples (pivots.map fun pos => (List.finRange 16).filter fun dir =>
    pivots.all fun other => point dir other == (if pos = other then 1 else 0))

private def phases (pivots : List (Fin 4)) : List (List (ZMod 4)) :=
  tuples (pivots.map fun _ => [0, 1, 2, 3])

private def crossChoices (pos other : Fin 4) : List (ZMod 2) :=
  if pos < other then [0, 1] else [0]

private def crosses (pivots : List (Fin 4)) : List (List (List (ZMod 2))) :=
  tuples (pivots.map fun pos => tuples (pivots.map (crossChoices pos)))

private def supported (base : Fin 16) (pivots : List (Fin 4))
    (dirs : List (Fin 16)) (index : Fin 16) : Bool :=
  (pivots.zipWith (fun pos dir => if index.val.testBit pos.val then dir else 0) dirs).foldr
      bitXor base == index

private theorem fold_xor {dim : ℕ} (dirs : Fin dim → Fin 16) (base : Fin 16) :
    point ((List.ofFn dirs).foldr bitXor base) = point base + ∑ j, point (dirs j) := by
  induction dim with
  | zero => simp
  | succ dim ih =>
    rw [List.ofFn_succ, List.foldr_cons, point_xor, ih, Fin.sum_univ_succ]
    ac_rfl

private theorem point_zero : point 0 = 0 := by decide

private theorem point_select (index dir : Fin 16) (pos : Fin 4) :
    point (if index.val.testBit pos.val then dir else 0) = point index pos • point dir := by
  cases hbit : index.val.testBit pos.val <;> simp [point, hbit, point_zero]

private theorem supported_iff {dim : ℕ} (pivot : Fin dim → Fin 4)
    (dirs : Fin dim → Fin 16) (base index : Fin 16) :
    supported base (List.ofFn pivot) (List.ofFn dirs) index = true ↔
      point index = point base + ∑ j, point index (pivot j) • point (dirs j) := by
  rw [supported, beq_iff_eq, ← point_injective.eq_iff, zipWith_ofFn, fold_xor]
  simp only [point_select]
  exact eq_comm

private def listPhase (pivots : List (Fin 4)) (phase : List (ZMod 4))
    (quad : List (List (ZMod 2))) (index : Fin 16) : ZMod 4 :=
  let active := pivots.map (fun pos => (point index pos).val)
  (phase.zipWith (fun coeff (bit : ℕ) => coeff * (bit : ZMod 4)) active).sum +
    2 * ((active.zipWith (fun bit row =>
      (row.zipWith (fun coeff other => coeff.val * bit * other) active).sum) quad).sum : ℕ)

private theorem listPhase_eq {dim : ℕ} (pivot : Fin dim → Fin 4)
    (phase : Fin dim → ZMod 4) (quad : Fin dim → Fin dim → ZMod 2) (index : Fin 16) :
    listPhase (List.ofFn pivot) (List.ofFn phase)
      (List.ofFn fun left => List.ofFn fun right => if left < right then quad left right else 0)
      index = quadraticPhase phase quad (fun coord => point index (pivot coord)) := by
  simp only [listPhase, List.map_ofFn, Function.comp_apply, zipWith_ofFn, List.sum_ofFn,
    quadraticPhase]
  have hsum : (∑ left : Fin dim, ∑ right : Fin dim,
        (if left < right then quad left right else 0).val *
          (point index (pivot left)).val * (point index (pivot right)).val) =
      ∑ left : Fin dim, ∑ right : Fin dim, if left < right then
        (quad left right).val * (point index (pivot left)).val *
          (point index (pivot right)).val else 0 := by
    apply Finset.sum_congr rfl
    intro left _
    apply Finset.sum_congr rfl
    intro right _
    split <;> simp_all
  rw [hsum]

private def amplitudes (pivots : List (Fin 4)) (base : Fin 16) (dirs : List (Fin 16))
    (phase : List (ZMod 4)) (quad : List (List (ZMod 2))) (index : Fin 16) : F :=
  if supported base pivots dirs index then (256 : F) ^ (listPhase pivots phase quad index).val
  else 0

private theorem amplitudes_eq {dim : ℕ} (pivot : Fin dim → Fin 4) (base : Fin 16)
    (dirs : Fin dim → Fin 16) (phase : Fin dim → ZMod 4) (quad : Fin dim → Fin dim → ZMod 2)
    (index : Fin 16) :
    amplitudes (List.ofFn pivot) base (List.ofFn dirs) (List.ofFn phase)
      (List.ofFn fun left => List.ofFn fun right => if left < right then quad left right else 0)
      index = quadraticKet 256 pivot (point base) (point ∘ dirs) phase quad (point index) := by
  classical
  simp only [amplitudes, supported_iff, listPhase_eq, quadraticKet, Function.comp_apply]

private def parityValues (parity : Fin 2) (index : Fin 16) : F :=
  let count := (List.finRange 4).countP (fun pos => index.val.testBit pos.val)
  if count % 2 = parity.val then (256 : F) ^ (count / 2) else 0

private theorem parityValues_eq (parity : Fin 2) (index : Fin 16) :
    parityValues parity index = parityKet 256 parity (point index) := by
  revert parity index
  decide +kernel

private theorem point_one : point 1 = Pi.single (0 : Fin 4) 1 := by decide

private def projected (raw : Fin 16 → F) (index : Fin 16) : F :=
  raw index - raw 0 * parityValues 0 index - raw 1 * parityValues 1 index

private theorem projected_eq (ket : Ket F 4) (index : Fin 16) :
    projected (ket ∘ point) index = quotientKet 256 ket (point index) := by
  simp only [projected, Function.comp_apply, parityValues_eq, point_zero, point_one,
    quotientKet, LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]

private def key (normalized : Fin 16 → F) : ℕ :=
  (List.finRange 16).foldl (fun accum index => accum * 65537 + (normalized index).val) 0

private def rawKey (left right : F) : ℕ := left.val + 65537 * right.val

private theorem rawKey_injective {left right left' right' : F}
    (heq : rawKey left right = rawKey left' right') : left = left' ∧ right = right' := by
  change left.val + 65537 * right.val = left'.val + 65537 * right'.val at heq
  have hleft := ZMod.val_lt left
  have hleft' := ZMod.val_lt left'
  exact ⟨ZMod.val_injective _ (by omega), ZMod.val_injective _ (by omega)⟩

private def rowAt (raw : Fin 16 → F) (lead : Fin 16) : ℕ × ℕ :=
  let scale := (projected raw lead)⁻¹
  (key (fun index => scale * projected raw index), rawKey (scale * raw 0) (scale * raw 1))

private def candidateRow (raw : Fin 16 → F) : Option (ℕ × ℕ) :=
  if projected raw 2 = 0 then
    ((List.finRange 16).find? fun index => index.val ≥ 3 && projected raw index != 0).map
      (rowAt raw)
  else none

private def chartRows (pivots : List (Fin 4)) : List (ℕ × ℕ) :=
  (bases pivots).flatMap fun base => (directions pivots).flatMap fun dirs =>
    (phases pivots).flatMap fun phase => (crosses pivots).filterMap fun quad =>
      candidateRow (amplitudes pivots base dirs phase quad)

private def unsortedRows : List (ℕ × ℕ) := pivotLists.flatMap chartRows

private theorem row_eq (raw : Fin 16 → F) (lead : Fin 16) (hlo : 3 ≤ lead.val)
    (hneq : projected raw lead ≠ 0)
    (hmin : ∀ index : Fin 16, index.val < lead.val → projected raw index = 0) :
    candidateRow raw = some (rowAt raw lead) := by
  have htwo := hmin 2 (by change 2 < lead.val; omega)
  have hfind : (List.finRange 16).find?
      (fun index => index.val ≥ 3 && projected raw index != 0) = some lead := by
    apply List.find?_ofFn_eq_some_of_injective Function.injective_id |>.mpr
    exact ⟨by simp [hlo, hneq], fun index hlt => by simp [hmin index hlt]⟩
  simp [candidateRow, htwo, hfind]

private theorem mem_rows (ket : Ket F 4) (hket : IsQuadraticKet (256 : F) ket)
    (lead : Fin 16) (hlo : 3 ≤ lead.val) (hneq : projected (ket ∘ point) lead ≠ 0)
    (hmin : ∀ index : Fin 16, index.val < lead.val → projected (ket ∘ point) index = 0) :
    rowAt (ket ∘ point) lead ∈ unsortedRows := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, _, hmono, hbase, hdirs, rfl⟩ := hket
  obtain ⟨baseIndex, rfl⟩ := point_surjective base
  choose dirIndices hindices using fun coord => point_surjective (dirs coord)
  have hdirsEq : point ∘ dirIndices = dirs := funext hindices
  have hraw := funext (amplitudes_eq pivot baseIndex dirIndices phase quad)
  rw [hdirsEq] at hraw
  change _ = quadraticKet 256 pivot (point baseIndex) dirs phase quad ∘ point at hraw
  rw [← hraw] at hneq hmin ⊢
  refine List.mem_flatMap.mpr ⟨List.ofFn pivot, mem_pivotLists pivot hmono, ?_⟩
  refine List.mem_flatMap.mpr ⟨baseIndex, ?_, ?_⟩
  · simp only [bases, List.mem_filter, List.mem_finRange, true_and, List.all_eq_true,
      List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, beq_iff_eq]
    exact hbase
  refine List.mem_flatMap.mpr ⟨List.ofFn dirIndices, ?_, ?_⟩
  · unfold directions
    rw [List.map_ofFn]
    apply mem_tuples
    intro coord
    simp only [Function.comp_apply, List.mem_filter, List.mem_finRange, true_and,
      List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, beq_iff_eq]
    intro other
    simp only [hindices coord, hdirs, hmono.injective.eq_iff]
  refine List.mem_flatMap.mpr ⟨List.ofFn phase, ?_, ?_⟩
  · unfold phases
    rw [List.map_ofFn]
    apply mem_tuples
    intro coord
    exact (by decide : ∀ coeff : ZMod 4, coeff ∈ [0, 1, 2, 3]) (phase coord)
  refine List.mem_filterMap.mpr ⟨_, ?_, row_eq _ lead hlo hneq hmin⟩
  unfold crosses
  rw [List.map_ofFn]
  apply mem_tuples
  intro left
  simp only [Function.comp_apply, List.map_ofFn]
  apply mem_tuples
  intro right
  change (if left < right then quad left right else 0) ∈ crossChoices (pivot left) (pivot right)
  by_cases hlt : left < right
  · simpa [crossChoices, hlt, hmono.lt_iff_lt] using
      (by decide : ∀ coeff : ZMod 2, coeff ∈ [0, 1]) (quad left right)
  · simp [crossChoices, hlt, hmono.lt_iff_lt]

private def before (left right : ℕ × ℕ) : Bool :=
  left.1 < right.1 || (left.1 == right.1 && left.2 ≤ right.2)

private theorem before_iff {left right : ℕ × ℕ} : before left right = true ↔
    left.1 < right.1 ∨ left.1 = right.1 ∧ left.2 ≤ right.2 := by
  simp [before]

private theorem before_trans {first second third : ℕ × ℕ}
    (hfirst : before first second) (hsecond : before second third) : before first third := by
  rw [before_iff] at *
  rcases hfirst with hfirst | ⟨hfirst, hfirst'⟩ <;>
    rcases hsecond with hsecond | ⟨hsecond, hsecond'⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem before_total (left right : ℕ × ℕ) : before left right ∨ before right left := by
  simp only [before_iff]
  rcases lt_trichotomy left.1 right.1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total left.2 right.2 with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

private instance : Std.Total (fun left right => before left right = true) := ⟨before_total⟩

private instance : IsTrans (ℕ × ℕ) (fun left right => before left right = true) :=
  ⟨fun _ _ _ => before_trans⟩

private def dedupSorted : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | entry :: rest =>
    if rest.head? == some entry then dedupSorted rest else entry :: dedupSorted rest

private theorem mem_unique {entries : List (ℕ × ℕ)} {entry : ℕ × ℕ} :
    entry ∈ dedupSorted entries ↔ entry ∈ entries := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    by_cases heq : tail.head? = some head
    · have hmem := List.mem_of_head? heq
      simp only [dedupSorted, heq, beq_self_eq_true, ↓reduceIte, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hmem) id⟩
    · simp [dedupSorted, heq, ih]

private theorem unique_sublist (entries : List (ℕ × ℕ)) :
    List.Sublist (dedupSorted entries) entries := by
  induction entries with
  | nil => exact List.Sublist.slnil
  | cons head tail ih =>
    unfold dedupSorted
    split
    · exact ih.cons head
    · exact ih.cons_cons head

private theorem unique_nodup (entries : List (ℕ × ℕ))
    (hsorted : entries.Pairwise (fun left right => before left right)) :
    (dedupSorted entries).Nodup := by
  induction entries with
  | nil => exact List.nodup_nil
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    rw [dedupSorted]
    split
    · exact ih htail
    · rename_i hne
      refine List.nodup_cons.mpr ⟨?_, ih htail⟩
      intro hmem
      have hmem := mem_unique.mp hmem
      cases tail with
      | nil => simp at hmem
      | cons next rest =>
        have hbefore := before_iff.mp (hhead next (by simp))
        rcases List.mem_cons.mp hmem with heq | hrest
        · simp [heq] at hne
        · have hreverse := before_iff.mp ((List.pairwise_cons.mp htail).1 head hrest)
          have heq : head = next := Prod.ext (by omega) (by omega)
          simp [heq] at hne

private def mergeRows : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], right => right
  | first :: left, right => go first left (mergeRows left) right
where
    go (first : ℕ × ℕ) (left : List (ℕ × ℕ))
        (mergeLeft : List (ℕ × ℕ) → List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
      | [] => first :: left
      | second :: rest =>
        if before first second then first :: mergeLeft (second :: rest)
        else second :: go first left mergeLeft rest

private theorem mergeRows_eq (left right : List (ℕ × ℕ)) :
    mergeRows left right = List.merge left right before := by
  induction left generalizing right with
  | nil => simp [mergeRows]
  | cons first left ih =>
    induction right with
    | nil => simp [mergeRows, mergeRows.go]
    | cons second rest hrest =>
      simp only [mergeRows] at hrest ⊢
      rw [mergeRows.go, List.cons_merge_cons]
      split <;> simp_all

private def sortRows : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, entries => entries.insertionSort (fun left right => before left right = true)
  | fuel + 1, entries =>
    match entries with
    | [] => []
    | [entry] => [entry]
    | _ :: _ :: _ =>
      let halves := entries.splitAt (entries.length / 2)
      mergeRows (sortRows fuel halves.1) (sortRows fuel halves.2)

private theorem mem_sortRows (fuel : ℕ) (entries : List (ℕ × ℕ)) (entry : ℕ × ℕ) :
    entry ∈ sortRows fuel entries ↔ entry ∈ entries := by
  induction fuel generalizing entries with
  | zero => exact List.mem_insertionSort _
  | succ fuel ih =>
    rcases entries with _ | ⟨first, _ | ⟨second, rest⟩⟩
    · rfl
    · rfl
    rw [sortRows, mergeRows_eq, List.mem_merge, ih, ih, ← List.mem_append, List.splitAt_eq,
      List.take_append_drop]

private theorem sortRows_sorted (fuel : ℕ) (entries : List (ℕ × ℕ)) :
    (sortRows fuel entries).Pairwise (fun left right => before left right) := by
  induction fuel generalizing entries with
  | zero => exact List.pairwise_insertionSort _ _
  | succ fuel ih =>
    rcases entries with _ | ⟨first, _ | ⟨second, rest⟩⟩
    · simp [sortRows]
    · simp [sortRows]
    rw [sortRows, mergeRows_eq]
    apply List.pairwise_merge (le := before) (fun _ _ _ => before_trans)
      (fun left right => Bool.or_eq_true_iff.mpr (before_total left right))
    · apply ih
    · apply ih

private def sortedRows : List (ℕ × ℕ) := dedupSorted (sortRows 16 unsortedRows)

private theorem sortedRows_sorted : sortedRows.Pairwise (fun left right => left.1 ≤ right.1) := by
  apply ((sortRows_sorted 16 unsortedRows).sublist (unique_sublist _)).imp
  intro left right h
  exact (before_iff.mp h).elim Nat.le_of_lt (fun heq => Nat.le_of_eq heq.1)

private theorem sortedRows_nodup : sortedRows.Nodup := unique_nodup _ (sortRows_sorted 16 unsortedRows)

private def noTriples : List (ℕ × ℕ) → Bool
  | [] => true
  | first :: rest =>
    (match rest with
     | second :: third :: _ => first.1 != second.1 || second.1 != third.1
     | _ => true) && noTriples rest

private theorem noTriples_window {entries : List (ℕ × ℕ)} (hcheck : noTriples entries = true)
    (index key : ℕ) (hfirst : (entries[index]?).map Prod.fst = some key)
    (hsecond : (entries[index+1]?).map Prod.fst = some key) :
    (entries[index+2]?).map Prod.fst ≠ some key := by
  induction entries generalizing index with
  | nil => simp at hfirst
  | cons first tail ih =>
    cases tail with
    | nil => cases index <;> simp_all
    | cons second tail =>
      cases tail with
      | nil => cases index <;> simp_all
      | cons third rest =>
        rw [noTriples, Bool.and_eq_true] at hcheck
        cases index with
        | zero =>
          intro hthird
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
            Option.some.injEq] at hfirst hsecond hthird
          simpa [hfirst, hsecond, hthird] using hcheck.1
        | succ index => exact ih hcheck.2 index hfirst hsecond

private theorem same_raw_ray {u v : Ket F 4} (lead : Fin 16)
    (hu : projected (u ∘ point) lead ≠ 0)
    (hnormalized : (quotientKet 256 u (point lead))⁻¹ • quotientKet 256 u =
      (quotientKet 256 v (point lead))⁻¹ • quotientKet 256 v)
    (hkey : (rowAt (u ∘ point) lead).2 = (rowAt (v ∘ point) lead).2) : MinorsZero u v := by
  obtain ⟨hzero, hone⟩ := rawKey_injective hkey
  have hscaled (index : Fin 16) :
      (projected (u ∘ point) lead)⁻¹ * u (point index) =
        (projected (v ∘ point) lead)⁻¹ * v (point index) := by
    have hproject : (projected (u ∘ point) lead)⁻¹ * projected (u ∘ point) index =
        (projected (v ∘ point) lead)⁻¹ * projected (v ∘ point) index := by
      simpa only [projected_eq, Pi.smul_apply, smul_eq_mul] using
        congrFun hnormalized (point index)
    simp only [projected, mul_sub, ← mul_assoc, Function.comp_apply] at hproject
    simp only [projected, Function.comp_apply] at hzero hone ⊢
    rw [hzero, hone] at hproject
    exact sub_left_injective (sub_left_injective hproject)
  have hrel (coord : Bits 4) : u coord =
      (projected (u ∘ point) lead * (projected (v ∘ point) lead)⁻¹) * v coord := by
    obtain ⟨index, rfl⟩ := point_surjective coord
    rw [mul_assoc, ← hscaled, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  intro left right
  rw [hrel left, hrel right]
  ac_rfl

private theorem transfer_lead {u v : Ket F 4} {lead : Bits 4}
    (hu : quotientKet 256 u lead ≠ 0) (hv : IsQuadraticKet (256 : F) v)
    (hmin : ∀ x, bitIndex x < bitIndex lead → quotientKet 256 u x = 0)
    (huv : MinorsZero (quotientKet 256 u) (quotientKet 256 v)) :
    quotientKet 256 v lead ≠ 0 ∧
      ∀ x, bitIndex x < bitIndex lead → quotientKet 256 v x = 0 := by
  constructor
  · intro hzero
    apply four_qubit_quotient_nonzero v hv
    funext x
    exact (mul_eq_zero.mp (by simpa [hzero] using huv lead x)).resolve_left hu
  · intro x hx
    exact (mul_eq_zero.mp (by simpa [hmin x hx] using huv lead x)).resolve_left hu

private theorem row_key_eq {u v : Ket F 4} {lead : Fin 16}
    (hnormalized : (quotientKet 256 u (point lead))⁻¹ • quotientKet 256 u =
      (quotientKet 256 v (point lead))⁻¹ • quotientKet 256 v) :
    (rowAt (u ∘ point) lead).1 = (rowAt (v ∘ point) lead).1 := by
  have hfun : (fun index => (projected (u ∘ point) lead)⁻¹ * projected (u ∘ point) index) =
      (fun index => (projected (v ∘ point) lead)⁻¹ * projected (v ∘ point) index) := by
    funext index
    simpa only [projected_eq, Pi.smul_apply, smul_eq_mul] using congrFun hnormalized (point index)
  change key (fun index => (projected (u ∘ point) lead)⁻¹ * projected (u ∘ point) index) =
    key (fun index => (projected (v ∘ point) lead)⁻¹ * projected (v ∘ point) index)
  rw [hfun]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem checkedRows : noTriples sortedRows = true := by
  decide +kernel

theorem O2.four_qubit_projective_buckets_three_to_fifteen (u v w : Ket (ZMod 65537) 4) (hu : IsQuadraticKet (256 : ZMod 65537) u) (hv : IsQuadraticKet (256 : ZMod 65537) v) (hw : IsQuadraticKet (256 : ZMod 65537) w) (lead : Bits 4) (hlead : quotientKet 256 u lead ≠ 0) (hmin : ∀ x, bitIndex x < bitIndex lead → quotientKet 256 u x = 0) (hindex : 3 ≤ bitIndex lead ∧ bitIndex lead < 16) (huv : MinorsZero (quotientKet 256 u) (quotientKet 256 v)) (huw : MinorsZero (quotientKet 256 u) (quotientKet 256 w)) :
    MinorsZero u v ∨ MinorsZero u w ∨ MinorsZero v w := by
  obtain ⟨leadIndex, rfl⟩ := point_surjective lead
  have hlo : 3 ≤ leadIndex.val := by simpa only [point_index] using hindex.1
  obtain ⟨hvlead, hvmin⟩ := transfer_lead hlead hv hmin huv
  obtain ⟨hwlead, hwmin⟩ := transfer_lead hlead hw hmin huw
  have hnormV := (normalize_projective_representatives _ _ _ hlead hvlead).mp huv
  have hnormW := (normalize_projective_representatives _ _ _ hlead hwlead).mp huw
  have hrow (ket : Ket F 4) (hket : IsQuadraticKet (256 : F) ket)
      (hneq : quotientKet 256 ket (point leadIndex) ≠ 0)
      (hfirst : ∀ x, bitIndex x < bitIndex (point leadIndex) → quotientKet 256 ket x = 0) :
      rowAt (ket ∘ point) leadIndex ∈ sortedRows := by
    apply mem_unique.mpr
    apply (mem_sortRows _ _ _).mpr
    exact mem_rows ket hket leadIndex hlo (by rwa [projected_eq]) fun index hlt => by
      rw [projected_eq]
      exact hfirst _ (by simpa only [point_index] using hlt)
  let first := rowAt (u ∘ point) leadIndex
  let second := rowAt (v ∘ point) leadIndex
  let third := rowAt (w ∘ point) leadIndex
  have hfirst : (first.1, first.2) ∈ sortedRows := hrow u hu hlead hmin
  have hsecond : (first.1, second.2) ∈ sortedRows := by
    rw [row_key_eq hnormV]
    exact hrow v hv hvlead hvmin
  have hthird : (first.1, third.2) ∈ sortedRows := by
    rw [row_key_eq hnormW]
    exact hrow w hw hwlead hwmin
  rcases sorted_projective_runs_bound sortedRows sortedRows_sorted sortedRows_nodup
    (noTriples_window checkedRows) first.1 first.2 second.2 third.2 hfirst hsecond hthird
    with heq | heq | heq
  · exact Or.inl (same_raw_ray leadIndex (by rwa [projected_eq]) hnormV heq)
  · exact Or.inr (Or.inl (same_raw_ray leadIndex (by rwa [projected_eq]) hnormW heq))
  · exact Or.inr (Or.inr (same_raw_ray leadIndex (by rwa [projected_eq])
      (hnormV.symm.trans hnormW) heq))
