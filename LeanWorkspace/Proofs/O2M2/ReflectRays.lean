import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators
open O2M2 (F)

private def rayPhaseAlphabet : Set GaussianInt :=
  insert 0 (Set.range (fun phase : Fin 4 => (⟨0, 1⟩ : GaussianInt) ^ phase.val))

private theorem rayPhaseAlphabet_coord {n : ℕ} {ket : Ket GaussianInt n}
    (hket : IsQuadraticKet ⟨0, 1⟩ ket) (coord : Bits n) :
    ket coord ∈ rayPhaseAlphabet := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, _, _, _, _, rfl⟩ := hket
  simp only [quadraticKet]
  split_ifs
  · apply Set.mem_insert_of_mem
    let exponent := quadraticPhase phase quad (fun index => coord (pivot index))
    exact Set.mem_range_self (⟨exponent.val, ZMod.val_lt exponent⟩ : Fin 4)
  · exact Set.mem_insert _ _

private theorem rayPhaseAlphabet_mul {left right : GaussianInt}
    (hleft : left ∈ rayPhaseAlphabet) (hright : right ∈ rayPhaseAlphabet) :
    left * right ∈ rayPhaseAlphabet := by
  simp only [rayPhaseAlphabet, Set.mem_insert_iff, Set.mem_range] at hleft hright ⊢
  rcases hleft with rfl | ⟨leftPhase, rfl⟩
  · exact Or.inl (zero_mul _)
  rcases hright with rfl | ⟨rightPhase, rfl⟩
  · exact Or.inl (mul_zero _)
  let exponent := leftPhase.val + rightPhase.val
  refine Or.inr ⟨⟨exponent % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have hfourth : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by decide
  rw [← pow_add]
  change (⟨0, 1⟩ : GaussianInt) ^ (exponent % 4) = (⟨0, 1⟩ : GaussianInt) ^ exponent
  conv_rhs => rw [← Nat.mod_add_div exponent 4]
  simp only [pow_add, pow_mul, hfourth, one_pow, mul_one]

private theorem rayPhaseAlphabet_injective (ρ : GaussianInt →+* F)
    (hρ : ρ ⟨0, 1⟩ = 256) : Set.InjOn ρ rayPhaseAlphabet := by
  have hnonzero : ∀ phase : Fin 4, (256 : F) ^ phase.val ≠ 0 := by decide
  have hphase : ∀ left right : Fin 4,
      (256 : F) ^ left.val = 256 ^ right.val → left = right := by decide
  intro left hleft right hright himage
  simp only [rayPhaseAlphabet, Set.mem_insert_iff, Set.mem_range] at hleft hright
  rcases hleft with rfl | ⟨leftPhase, rfl⟩ <;> rcases hright with rfl | ⟨rightPhase, rfl⟩
  · rfl
  · simp only [map_zero, map_pow, hρ] at himage
    exact (hnonzero rightPhase himage.symm).elim
  · simp only [map_zero, map_pow, hρ] at himage
    exact (hnonzero leftPhase himage).elim
  · simp only [map_pow, hρ] at himage
    rw [hphase leftPhase rightPhase himage]

theorem O2M2.finite_quadratic_ray_equality_reflects_to_complex {n : ℕ} (ρ : GaussianInt →+* F) (hρ : ρ ⟨0, 1⟩ = 256) (u v : O2.Ket GaussianInt n) (hu : O2.IsQuadraticKet ⟨0, 1⟩ u) (hv : O2.IsQuadraticKet ⟨0, 1⟩ v) (h : O2.MinorsZero (fun x => ρ (u x)) (fun x => ρ (v x))) :
    O2.MinorsZero (fun x => (u x : ℂ)) (fun x => (v x : ℂ)) := by
  intro coord other
  have hminor : u coord * v other = u other * v coord := by
    apply rayPhaseAlphabet_injective ρ hρ
      (rayPhaseAlphabet_mul (rayPhaseAlphabet_coord hu coord) (rayPhaseAlphabet_coord hv other))
      (rayPhaseAlphabet_mul (rayPhaseAlphabet_coord hu other) (rayPhaseAlphabet_coord hv coord))
    simpa only [map_mul] using h coord other
  simpa only [map_mul] using congrArg GaussianInt.toComplex hminor
