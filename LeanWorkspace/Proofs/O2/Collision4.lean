import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.Nonzero4
import LeanWorkspace.Proofs.O2.Bucket2
import LeanWorkspace.Proofs.O2.Bucket3to15

open Matrix
open scoped BigOperators

open O2

private theorem bitIndex_bounds : ∀ point : Bits 4, bitIndex point < 16 ∧
    (bitIndex point < 2 → point = 0 ∨ point = Pi.single (0 : Fin 4) 1) := by
  decide +kernel

private theorem quotient_zero_coordinates (ket : Ket (ZMod 65537) 4) :
    quotientKet 256 ket 0 = 0 ∧ quotientKet 256 ket (Pi.single (0 : Fin 4) 1) = 0 := by
  have zeroWeight : weight (0 : Bits 4) = 0 := by decide
  have firstBitWeight : weight (Pi.single (0 : Fin 4) 1 : Bits 4) = 1 := by decide
  simp [quotientKet, Pi.smul_apply, smul_eq_mul, parityKet, zeroWeight, firstBitWeight]

theorem O2.four_qubit_projective_class_bound (u v w : Ket (ZMod 65537) 4) (hu : IsQuadraticKet (256 : ZMod 65537) u) (hv : IsQuadraticKet (256 : ZMod 65537) v) (hw : IsQuadraticKet (256 : ZMod 65537) w) (huv : MinorsZero (quotientKet 256 u) (quotientKet 256 v)) (huw : MinorsZero (quotientKet 256 u) (quotientKet 256 w)) :
    MinorsZero u v ∨ MinorsZero u w ∨ MinorsZero v w := by
  classical
  let nonzeroIndex : ℕ → Prop := fun index =>
    ∃ point : Bits 4, bitIndex point = index ∧ quotientKet 256 u point ≠ 0
  have hexists : ∃ index, nonzeroIndex index := by
    by_contra hnone
    apply four_qubit_quotient_nonzero u hu
    funext point
    by_contra hpoint
    exact hnone ⟨bitIndex point, point, rfl, hpoint⟩
  obtain ⟨lead, hleadIndex, hlead⟩ := Nat.find_spec hexists
  have hmin : ∀ point, bitIndex point < bitIndex lead → quotientKet 256 u point = 0 := by
    intro point hlt
    by_contra hpoint
    have hle : Nat.find hexists ≤ bitIndex point :=
      Nat.find_min' hexists ⟨point, rfl, hpoint⟩
    omega
  obtain ⟨hupper, hfirst⟩ := bitIndex_bounds lead
  have hlower : 2 ≤ bitIndex lead := by
    by_contra! hlt
    obtain ⟨hzero, hone⟩ := quotient_zero_coordinates u
    rcases hfirst hlt with hpoint | hpoint
    · exact hlead (hpoint ▸ hzero)
    · exact hlead (hpoint ▸ hone)
  by_cases hindex : bitIndex lead = 2
  · exact four_qubit_projective_bucket_two u v w hu hv hw lead hlead hmin hindex huv huw
  · exact four_qubit_projective_buckets_three_to_fifteen u v w hu hv hw lead hlead hmin
      ⟨by omega, hupper⟩ huv huw
