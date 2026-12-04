import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

theorem O2M2.sorted_certificate_limits_fibers (rows : List (ℕ × ℕ)) (ordered : rows.Pairwise (fun a b => a.1 ≤ b.1)) (unique : rows.Nodup) (windows : (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true) :
    ∀ key u v w : ℕ, (key, u) ∈ rows → (key, v) ∈ rows → (key, w) ∈ rows → u = v ∨ u = w ∨ v = w := by
  refine O2.sorted_projective_runs_bound rows ordered unique ?_
  intro index key hfirst _ hthird
  obtain ⟨first, hfirstRow, hfirstKey⟩ := Option.map_eq_some_iff.mp hfirst
  obtain ⟨third, hthirdRow, hthirdKey⟩ := Option.map_eq_some_iff.mp hthird
  have hfalse : (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2))[index]? =
      some false := by
    simp [List.getElem?_zipWith, List.getElem?_drop, Nat.add_comm 2 index,
      hfirstRow, hthirdRow, hfirstKey, hthirdKey]
  simpa using List.all_eq_true.mp windows false (List.mem_of_getElem? hfalse)
