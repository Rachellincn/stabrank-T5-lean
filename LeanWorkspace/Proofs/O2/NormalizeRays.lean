import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

theorem O2.normalize_projective_representatives {F : Type} [Field F] {n : ℕ} (u v : Ket F n) (lead : Bits n) (hu : u lead ≠ 0) (hv : v lead ≠ 0) :
    MinorsZero u v ↔ (u lead)⁻¹ • u = (v lead)⁻¹ • v := by
  constructor
  · intro hminors
    funext coord
    change (u lead)⁻¹ * u coord = (v lead)⁻¹ * v coord
    rw [← div_eq_inv_mul, ← div_eq_inv_mul]
    exact (div_eq_div_iff hu hv).2 ((hminors coord lead).trans (mul_comm _ _))
  · intro hnormalized
    have hscale (coord : Bits n) : u coord = (u lead * (v lead)⁻¹) * v coord := by
      have hcoord : (u lead)⁻¹ * u coord = (v lead)⁻¹ * v coord :=
        congrFun hnormalized coord
      calc
        u coord = u lead * ((u lead)⁻¹ * u coord) := by
          rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
        _ = u lead * ((v lead)⁻¹ * v coord) := by rw [hcoord]
        _ = (u lead * (v lead)⁻¹) * v coord := (mul_assoc _ _ _).symm
    intro first second
    rw [hscale first, hscale second]
    ac_rfl
