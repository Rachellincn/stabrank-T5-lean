import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

theorem O2M2.pauli_measurement_label_space {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] (L : Submodule (ZMod 2) V) (p : V) (pair : V →ₗ[ZMod 2] ZMod 2) (hp : pair p = 0) (hn : ∀ x ∈ L, pair x ≠ 0 → p ∉ L) :
    let C := L ⊓ LinearMap.ker pair
let L' := if C = L then L else C ⊔ Submodule.span (ZMod 2) {p}
Module.finrank (ZMod 2) L' = Module.finrank (ZMod 2) L ∧ L' ≤ C ⊔ Submodule.span (ZMod 2) {p} := by
  classical
  dsimp only
  set C := L ⊓ LinearMap.ker pair
  let P := Submodule.span (ZMod 2) {p}
  by_cases hCL : C = L
  · rw [ite_eq_left hCL, hCL]
    exact ⟨rfl, le_sup_left⟩
  · rw [ite_eq_right hCL]
    refine ⟨?_, le_rfl⟩
    obtain ⟨witness, hwitness, hpair⟩ : ∃ witness ∈ L, pair witness ≠ 0 := by
      by_contra! hall
      exact hCL (inf_eq_left.mpr fun vector hvector => LinearMap.mem_ker.mpr (hall vector hvector))
    have hrestrict : pair.domRestrict L ≠ 0 := by
      intro hzero
      exact hpair (DFunLike.congr_fun hzero (⟨witness, hwitness⟩ : L))
    have hdim : Module.finrank (ZMod 2) C + 1 = Module.finrank (ZMod 2) L := by
      have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hrestrict
      rw [LinearMap.ker_domRestrict] at hker
      change Module.finrank (ZMod 2) ((LinearMap.ker pair).submoduleOf L) + 1 = _ at hker
      rw [((LinearMap.ker pair).submoduleOfEquivInf L).finrank_eq] at hker
      exact hker
    have hpL : p ∉ L := hn witness hwitness hpair
    have hpC : p ∉ C := by
      simpa only [C, Submodule.mem_inf, LinearMap.mem_ker, hp, and_true] using hpL
    have hpne : p ≠ 0 := by
      rintro rfl
      exact hpC C.zero_mem
    have hdisjoint : Disjoint C P := Submodule.disjoint_span_singleton_of_notMem hpC
    have hdimP : Module.finrank (ZMod 2) P = 1 := finrank_span_singleton hpne
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq C P
    rw [hdisjoint.eq_bot, finrank_bot, add_zero, hdimP] at hsum
    exact hsum.trans hdim
