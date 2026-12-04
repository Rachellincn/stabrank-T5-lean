import LeanWorkspace.Proofs.O2M3.Defs
import LeanWorkspace.Proofs.O2M3.Orbit
import LeanWorkspace.Proofs.O2M3.ComplexCut
import LeanWorkspace.Proofs.O2M3.Prune
import LeanWorkspace.Proofs.O2M3.Reduction
import LeanWorkspace.Proofs.O2M3.BranchNoFour

open O2 Matrix
open scoped BigOperators

open O2M3

private theorem canonical_cut_hermitian : ∀ kind : Fin 9, HermitianPauli (canonicalCut kind).label := by
  unfold HermitianPauli
  decide

private theorem map_branchColumns {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (imag : R) (kind : Fin 9) (b : Fin 2) :
    (fun x => ρ (branchColumns imag kind b x)) = branchColumns (ρ imag) kind b := by
  have hparity (x : Bits 5) : ρ (parityKet imag b x) = parityKet (ρ imag) b x := by
    unfold parityKet
    split_ifs <;> simp only [map_pow, map_zero]
  funext x
  simp only [branchColumns, negativeBranch, O2M2.pauliLinear, LinearMap.comp_apply,
    LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, smul_eq_mul, map_sub, map_mul, map_pow, map_neg, map_one, hparity]

theorem O2M3.complex_five_cover_avoids_bad_paulis (atoms : Fin 5 → O2.Ket ℂ 5) (hs : ∀ j, O2.IsStab (atoms j)) (hspan : ∀ b : Fin 2, O2.parityKet Complex.I b ∈ Submodule.span ℂ (Set.range atoms)) (j : Fin 5) (label : SignedPauli 5) (hlabel : BadPauli label) :
    O2M2.pauliLinear Complex.I label.1 label.2 (atoms j) ≠ atoms j := by
  classical
  intro hfix
  obtain ⟨perm, flips, kind, hrep⟩ := bad_pauli_has_canonical_representative label hlabel
  let transform := O2M2.localClifford perm flips
  let transformed := transform ∘ atoms
  let plane := Submodule.span ℂ (Set.range (parityKet (n := 5) Complex.I))
  have hcover : plane ≤ Submodule.span ℂ (Set.range atoms) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact hspan b
  have htransport : plane ≤ Submodule.span ℂ (Set.range transformed) := calc
    plane = plane.map transform := (O2M2.local_clifford_preserves_magic_plane perm flips).symm
    _ ≤ (Submodule.span ℂ (Set.range atoms)).map transform := Submodule.map_mono hcover
    _ = Submodule.span ℂ (Set.range transformed) := by
      rw [Submodule.map_span, ← Set.range_comp]
  have hfixed : O2M2.pauliLinear Complex.I (canonicalCut kind).label.1
      (canonicalCut kind).label.2 (transformed j) = transformed j := by
    have hconj := DFunLike.congr_fun
      (O2M2.local_clifford_conjugates_pauli perm flips label.1 label.2) (atoms j)
    simpa only [transformed, transform, Function.comp_apply, LinearMap.comp_apply, hfix, hrep]
      using hconj.symm
  let branch := negativeBranch Complex.I (canonicalCut kind)
  have hkill : branch (transformed j) = 0 := by
    simp only [branch, negativeBranch, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hfixed, sub_self, map_zero]
  let source := Finset.univ.image transformed
  have hsource : (↑source : Set (Ket ℂ 5)) = Set.range transformed := Fintype.coe_image_univ
  have hsize : source.card ≤ 4 + 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := transformed))
  let imag : GaussianInt := ⟨0, 1⟩
  let pool : Set (Ket ℂ 4) := {v | ∃ g : Ket GaussianInt 4,
    IsQuadraticKet imag g ∧ (fun x => (g x : ℂ)) = v}
  have himage : ∀ u ∈ source, branch u = 0 ∨
      ∃ v ∈ pool, ∃ scale : ℂ, branch u = scale • v := by
    intro u hu
    rw [← Finset.mem_coe, hsource] at hu
    obtain ⟨i, rfl⟩ := hu
    have hstab : IsStab (transformed i) :=
      O2M2.local_clifford_preserves_stabilizer perm flips (atoms i) (hs i)
    rcases complex_cut_preserves_stabilizer_or_zero _ (canonical_cut_hermitian kind) _ hstab with
      hzero | hstab
    · exact Or.inl hzero
    · obtain ⟨scale, g, _, hg, hscale⟩ := stab_has_quadratic_normal_form _ hstab
      exact Or.inr ⟨(fun x => (g x : ℂ)), ⟨g, hg, rfl⟩, scale, hscale⟩
  obtain ⟨reps, hreps, hpool, hbranchSpan⟩ :=
    erase_annihilated_atom branch pool (parityKet Complex.I) source hsize
      (fun b => hsource.symm ▸ htransport (Submodule.subset_span (Set.mem_range_self b)))
      (transformed j) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hkill himage
  let enumerate := (reps.equivFin).symm
  have hrepresentative (i : Fin reps.card) :
      ∃ g : Ket GaussianInt 4, IsQuadraticKet imag g ∧
        (fun x => (g x : ℂ)) = (enumerate i : Ket ℂ 4) :=
    hpool (enumerate i).property
  choose g hg hcomplex using hrepresentative
  have hrange : Set.range (fun i x => (g i x : ℂ)) = (↑reps : Set (Ket ℂ 4)) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      change (fun x => (g i x : ℂ)) ∈ (↑reps : Set (Ket ℂ 4))
      rw [hcomplex i]
      exact (enumerate i).property
    · intro hv
      obtain ⟨i, hi⟩ := enumerate.surjective ⟨v, hv⟩
      exact ⟨i, (hcomplex i).trans (congrArg Subtype.val hi)⟩
  have himag : GaussianInt.toComplex imag = Complex.I := by
    simp [imag, GaussianInt.toComplex_def']
  obtain ⟨ρ, hρ⟩ := fermat_prime_gaussian_reduction.2
  change ρ imag = 256 at hρ
  have hfiniteSpan := (reduce_small_quadratic_cover (hreps.trans (by decide)) ρ hρ g hg
    (branchColumns imag kind) (by
      intro b
      rw [map_branchColumns GaussianInt.toComplex, himag, hrange]
      exact hbranchSpan b)).1
  let reduced : Fin reps.card → Ket F 4 := fun i x => ρ (g i x)
  let reducedReps := Finset.univ.image reduced
  have hreduced : (↑reducedReps : Set (Ket F 4)) = Set.range reduced := Fintype.coe_image_univ
  apply canonical_branches_have_no_four_cover kind
  refine ⟨reducedReps, ?_, ?_, ?_⟩
  · calc
      reducedReps.card ≤ (Finset.univ : Finset (Fin reps.card)).card := Finset.card_image_le
      _ = reps.card := by simp
      _ ≤ 4 := hreps
  · rw [hreduced]
    rintro _ ⟨i, rfl⟩
    change IsQuadraticKet (256 : F) (reduced i)
    rw [← hρ]
    exact (ring_map_chart_and_parity_quotient ρ imag).1 (g i) (hg i)
  · intro b
    simpa only [hreduced, ← hρ, ← map_branchColumns ρ imag] using hfiniteSpan b
