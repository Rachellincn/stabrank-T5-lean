import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

private def phaseAlphabet : Set GaussianInt :=
  insert 0 (Set.range (fun phase : Fin 4 => (⟨0, 1⟩ : GaussianInt) ^ phase.val))

private theorem phaseAlphabet_mul_mem {lhs rhs : GaussianInt}
    (hlhs : lhs ∈ phaseAlphabet) (hrhs : rhs ∈ phaseAlphabet) :
    lhs * rhs ∈ phaseAlphabet := by
  simp only [phaseAlphabet, Set.mem_insert_iff, Set.mem_range] at hlhs hrhs ⊢
  rcases hlhs with rfl | ⟨lhsPhase, rfl⟩
  · exact Or.inl (zero_mul _)
  rcases hrhs with rfl | ⟨rhsPhase, rfl⟩
  · exact Or.inl (mul_zero _)
  right
  let exponent := lhsPhase.val + rhsPhase.val
  refine ⟨⟨exponent % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have fourthPower : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by decide
  rw [← pow_add]
  calc
    _ = (⟨0, 1⟩ : GaussianInt) ^ (exponent % 4 + 4 * (exponent / 4)) := by
      simp only [pow_add, pow_mul, fourthPower, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private theorem phaseAlphabet_map_inj (ρ : GaussianInt →+* ZMod 65537)
    (hρ : ρ ⟨0, 1⟩ = 256) {lhs rhs : GaussianInt}
    (hlhs : lhs ∈ phaseAlphabet) (hrhs : rhs ∈ phaseAlphabet)
    (himage : ρ lhs = ρ rhs) : lhs = rhs := by
  have phase_ne_zero : ∀ phase : Fin 4, (256 : ZMod 65537) ^ phase.val ≠ 0 := by
    decide
  have phase_inj : ∀ lhsPhase rhsPhase : Fin 4,
      (256 : ZMod 65537) ^ lhsPhase.val = 256 ^ rhsPhase.val → lhsPhase = rhsPhase := by
    decide
  simp only [phaseAlphabet, Set.mem_insert_iff, Set.mem_range] at hlhs hrhs
  rcases hlhs with rfl | ⟨lhsPhase, rfl⟩ <;> rcases hrhs with rfl | ⟨rhsPhase, rfl⟩
  · rfl
  · simp only [map_zero, map_pow, hρ] at himage
    exact (phase_ne_zero rhsPhase himage.symm).elim
  · simp only [map_zero, map_pow, hρ] at himage
    exact (phase_ne_zero lhsPhase himage).elim
  · simp only [map_pow, hρ] at himage
    rw [phase_inj lhsPhase rhsPhase himage]

theorem O2.reduction_reflects_phase_alphabet_minors (ρ : GaussianInt →+* ZMod 65537) (hρ : ρ ⟨0, 1⟩ = 256) (left right other last : GaussianInt) (hleft : left ∈ insert 0 (Set.range (fun e : Fin 4 => (⟨0, 1⟩ : GaussianInt)^e.val))) (hright : right ∈ insert 0 (Set.range (fun e : Fin 4 => (⟨0, 1⟩ : GaussianInt)^e.val))) (hother : other ∈ insert 0 (Set.range (fun e : Fin 4 => (⟨0, 1⟩ : GaussianInt)^e.val))) (hlast : last ∈ insert 0 (Set.range (fun e : Fin 4 => (⟨0, 1⟩ : GaussianInt)^e.val))) :
    ρ left * ρ right = ρ other * ρ last → left * right = other * last := by
  intro himage
  apply phaseAlphabet_map_inj ρ hρ
    (phaseAlphabet_mul_mem hleft hright) (phaseAlphabet_mul_mem hother hlast)
  simpa only [map_mul] using himage
