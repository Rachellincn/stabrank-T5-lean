import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

theorem O2M4.cover_map_of_stabilizer_or_zero {m n k : ℕ} (L : O2.Ket ℂ m →ₗ[ℂ] O2.Ket ℂ n) (hL : ∀ s, O2.IsStab s → L s = 0 ∨ O2.IsStab (L s)) (filler : O2.Ket ℂ n) (hfiller : O2.IsStab filler) (s : O2.Ket ℂ m) (hs : O2.StabCover s k) :
    O2.StabCover (L s) k := by
  classical
  obtain ⟨atoms, hAtoms, hspan⟩ := hs
  let images (j : Fin k) : O2.Ket ℂ n :=
    if L (atoms j) = 0 then filler else L (atoms j)
  refine ⟨images, ?_, ?_⟩
  · intro j
    rcases hL (atoms j) (hAtoms j) with hzero | hstab
    · simpa [images, hzero] using hfiller
    · simpa [images, hstab.1] using hstab
  · have hmem : L s ∈ (Submodule.span ℂ (Set.range atoms)).map L :=
      Submodule.mem_map_of_mem hspan
    rw [Submodule.map_span] at hmem
    refine (Submodule.span_le.mpr ?_) hmem
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    by_cases hzero : L (atoms j) = 0
    · rw [hzero]
      exact Submodule.zero_mem _
    · have hj : images j ∈ Submodule.span ℂ (Set.range images) :=
        Submodule.subset_span (Set.mem_range_self j)
      simpa [images, hzero] using hj
