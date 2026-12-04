import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.MagicParities
import LeanWorkspace.Proofs.O2.NormalStab

open Matrix
open scoped BigOperators

open O2

private def coordinateDirs (index : Fin 3) : Bits 3 :=
  fun coord => if index = coord then 1 else 0

private def fullKet (cross : Fin 3 → Fin 3 → ZMod 2) : Ket ℂ 3 :=
  quadraticKet Complex.I id 0 coordinateDirs 0 cross

private def cornerKet : Ket ℂ 3 :=
  quadraticKet Complex.I (fun _ : Fin 1 => 0) 0 (fun _ _ => 1) (fun _ => 3) 0

private theorem fullKet_isStab (cross : Fin 3 → Fin 3 → ZMod 2) : IsStab (fullKet cross) :=
  quadratic_normal_form_is_stab _
    ⟨3, id, 0, coordinateDirs, 0, cross, le_rfl, strictMono_id, fun _ => rfl,
      fun _ _ => rfl, rfl⟩

private theorem cornerKet_isStab : IsStab cornerKet := by
  apply quadratic_normal_form_is_stab
  refine ⟨1, fun _ => 0, 0, fun _ _ => 1, fun _ => 3, 0, by decide, ?_, fun _ => rfl, ?_, rfl⟩
  · intro left right hlt
    exact (hlt.ne (Subsingleton.elim left right)).elim
  · intro left right
    rw [ite_eq_left (Subsingleton.elim left right)]

private theorem upper3Data (bits : Bits 3) :
    weight bits < 4 ∧
    (bits = 0 + ∑ index : Fin 3, bits index • coordinateDirs index) ∧
    (quadraticPhase 0 0 bits).val = 0 ∧
    (quadraticPhase 0 (fun _ _ => 1) bits).val = (if weight bits < 2 then 0 else 2) ∧
    ((bits = 0 + ∑ _index : Fin 1, bits 0 • (fun _ : Fin 3 => 1 : Bits 3)) ↔
      weight bits = 0 ∨ weight bits = 3) ∧
    (weight bits = 0 ∨ weight bits = 3 →
      (quadraticPhase (fun _ : Fin 1 => 3) 0 (fun _ => bits 0)).val =
        (if weight bits = 0 then 0 else 3)) := by
  revert bits
  decide +kernel

private theorem upper3Expansion :
    parityKet Complex.I 0 + omega • parityKet Complex.I 1 =
      ((omega + Complex.I) / 2) • fullKet 0 +
        ((omega - Complex.I) / 2) • fullKet (fun _ _ => 1) + (1 - omega) • cornerKet := by
  funext bits
  obtain ⟨hweight, hfull, hflat, hcross, hcorner, hphase⟩ := upper3Data bits
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, parityKet, fullKet, cornerKet,
    quadraticKet, id_eq, ← hfull, eq_self, ite_true, hflat, hcross, hcorner, pow_zero, mul_one]
  interval_cases hw : weight bits <;>
    norm_num [hw, hphase, Complex.I_sq, Complex.I_pow_three] <;> ring

theorem O2.three_qubit_pauli_cover  :
    StabCover (magic 3) 3 := by
  let atoms : Fin 3 → Ket ℂ 3 := ![fullKet 0, fullKet (fun _ _ => 1), cornerKet]
  refine ⟨atoms, ?_, ?_⟩
  · intro index
    fin_cases index
    · exact fullKet_isStab 0
    · exact fullKet_isStab (fun _ _ => 1)
    · exact cornerKet_isStab
  · have mem (index : Fin 3) : atoms index ∈ Submodule.span ℂ (Set.range atoms) :=
      Submodule.subset_span (Set.mem_range_self index)
    rw [(magic_parity_expansion 3).2.2, upper3Expansion]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (mem 0)) (Submodule.smul_mem _ _ (mem 1)))
      (Submodule.smul_mem _ _ (mem 2)))
