import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

theorem O2M3.erase_annihilated_atom {K : Type} [Field K] {n m k : ℕ} (L : O2.Ket K n →ₗ[K] O2.Ket K m) (pool : Set (O2.Ket K m)) (columns : Fin 2 → O2.Ket K n) (atoms : Finset (O2.Ket K n)) (hcard : atoms.card ≤ k + 1) (hspan : ∀ b, columns b ∈ Submodule.span K (↑atoms : Set (O2.Ket K n))) (chosen : O2.Ket K n) (hchosen : chosen ∈ atoms) (hkill : L chosen = 0) (himage : ∀ u ∈ atoms, L u = 0 ∨ ∃ v ∈ pool, ∃ scale : K, L u = scale • v) :
    Covered pool (L ∘ columns) k := by
  classical
  let live := (atoms.erase chosen).filter fun atom => L atom ≠ 0
  have hrep (atom : live) : ∃ representative ∈ pool, ∃ scale : K,
      L atom = scale • representative := by
    have hmem := Finset.mem_filter.mp atom.property
    exact (himage atom (Finset.mem_of_mem_erase hmem.1)).resolve_left hmem.2
  choose representative hpool scale hscale using hrep
  let representatives := live.attach.image representative
  have hsize : representatives.card ≤ k := by
    calc
      representatives.card ≤ live.attach.card := Finset.card_image_le
      _ = live.card := Finset.card_attach
      _ ≤ (atoms.erase chosen).card := Finset.card_filter_le _ _
      _ = atoms.card - 1 := Finset.card_erase_of_mem hchosen
      _ ≤ k := by omega
  refine ⟨representatives, hsize, ?_, ?_⟩
  · intro result hresult
    change result ∈ live.attach.image representative at hresult
    obtain ⟨atom, _, rfl⟩ := Finset.mem_image.mp hresult
    exact hpool atom
  · let target := Submodule.span K (↑representatives : Set (O2.Ket K m))
    have hle : Submodule.span K (↑atoms : Set (O2.Ket K n)) ≤ target.comap L := by
      apply Submodule.span_le.mpr
      intro atom hatom
      change L atom ∈ target
      by_cases hzero : L atom = 0
      · rw [hzero]
        exact target.zero_mem
      · have hne : atom ≠ chosen := by
          rintro rfl
          exact hzero hkill
        let index : live := ⟨atom, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hatom⟩, hzero⟩⟩
        have hmem : representative index ∈ representatives :=
          Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
        have heq : L atom = scale index • representative index := hscale index
        rw [heq]
        exact target.smul_mem _ (Submodule.subset_span hmem)
    intro b
    exact hle (hspan b)
