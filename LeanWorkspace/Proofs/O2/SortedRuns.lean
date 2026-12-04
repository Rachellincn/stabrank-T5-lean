import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

theorem O2.sorted_projective_runs_bound (rows : List (ℕ × ℕ)) (hsort : rows.Pairwise (fun prev next => prev.1 ≤ next.1)) (hnodup : rows.Nodup) (hwindow : ∀ (index key : ℕ), (rows[index]?).map Prod.fst = some key → (rows[index+1]?).map Prod.fst = some key → (rows[index+2]?).map Prod.fst ≠ some key) (key first second third : ℕ) (hfirst : (key, first) ∈ rows) (hsecond : (key, second) ∈ rows) (hthird : (key, third) ∈ rows) :
    first = second ∨ first = third ∨ second = third := by
  clear hnodup
  have keyMono (left right : ℕ) (hleft : left < rows.length) (hright : right < rows.length)
      (hle : left ≤ right) : rows[left].1 ≤ rows[right].1 := by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact hsort.rel_getElem_of_lt hleft hright hlt
    · exact le_rfl
  have close (left right : ℕ) (hleft : left < rows.length) (hright : right < rows.length)
      (hleftKey : rows[left].1 = key) (hrightKey : rows[right].1 = key) : right ≤ left + 1 := by
    by_contra! hgap
    have keyInInterval (index : ℕ) (hlo : left ≤ index) (hhi : index ≤ right) :
        (rows[index]?).map Prod.fst = some key := by
      have hindex : index < rows.length := lt_of_le_of_lt hhi hright
      have hlower : key ≤ rows[index].1 := hleftKey ▸ keyMono left index hleft hindex hlo
      have hupper : rows[index].1 ≤ key := hrightKey ▸ keyMono index right hindex hright hhi
      rw [List.getElem?_eq_getElem hindex, Option.map_some, le_antisymm hupper hlower]
    exact hwindow left key (keyInInterval left le_rfl (by omega))
      (keyInInterval (left + 1) (by omega) (by omega))
      (keyInInterval (left + 2) (by omega) (by omega))
  obtain ⟨firstIndex, hfirstIndex, hfirstRow⟩ := List.mem_iff_getElem.mp hfirst
  obtain ⟨secondIndex, hsecondIndex, hsecondRow⟩ := List.mem_iff_getElem.mp hsecond
  obtain ⟨thirdIndex, hthirdIndex, hthirdRow⟩ := List.mem_iff_getElem.mp hthird
  have hfirstKey := congrArg Prod.fst hfirstRow
  have hsecondKey := congrArg Prod.fst hsecondRow
  have hthirdKey := congrArg Prod.fst hthirdRow
  have hfirstSecond := close firstIndex secondIndex hfirstIndex hsecondIndex hfirstKey hsecondKey
  have hsecondFirst := close secondIndex firstIndex hsecondIndex hfirstIndex hsecondKey hfirstKey
  have hfirstThird := close firstIndex thirdIndex hfirstIndex hthirdIndex hfirstKey hthirdKey
  have hthirdFirst := close thirdIndex firstIndex hthirdIndex hfirstIndex hthirdKey hfirstKey
  have hsecondThird := close secondIndex thirdIndex hsecondIndex hthirdIndex hsecondKey hthirdKey
  have hthirdSecond := close thirdIndex secondIndex hthirdIndex hsecondIndex hthirdKey hsecondKey
  have hcollision : firstIndex = secondIndex ∨ firstIndex = thirdIndex ∨ secondIndex = thirdIndex := by
    omega
  rcases hcollision with hindex | hindex | hindex
  · subst secondIndex
    exact Or.inl (congrArg Prod.snd (hfirstRow.symm.trans hsecondRow))
  · subst thirdIndex
    exact Or.inr (Or.inl (congrArg Prod.snd (hfirstRow.symm.trans hthirdRow)))
  · subst thirdIndex
    exact Or.inr (Or.inr (congrArg Prod.snd (hsecondRow.symm.trans hthirdRow)))
