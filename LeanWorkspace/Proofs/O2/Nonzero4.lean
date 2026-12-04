import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

open O2

private def phaseModTwo : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private theorem quadraticPhase_mod_two {dim : ℕ} (phase : Fin dim → ZMod 4)
    (quad : Fin dim → Fin dim → ZMod 2) (coord : Bits dim) :
    phaseModTwo (quadraticPhase phase quad coord) =
      ∑ index, phaseModTwo (phase index) * coord index := by
  simp only [quadraticPhase, map_add, map_mul, map_sum, map_ofNat, map_natCast,
    ZMod.natCast_zmod_val, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

private theorem quadraticKet_eq_phase_of_ne_zero {dim : ℕ} (pivot : Fin dim → Fin 4)
    (base : Bits 4) (dirs : Fin dim → Bits 4) (phase : Fin dim → ZMod 4)
    (quad : Fin dim → Fin dim → ZMod 2) (point : Bits 4)
    (hnz : quadraticKet (256 : ZMod 65537) pivot base dirs phase quad point ≠ 0) :
    quadraticKet (256 : ZMod 65537) pivot base dirs phase quad point =
      256 ^ (quadraticPhase phase quad (fun index => point (pivot index))).val := by
  simp only [quadraticKet] at *
  split
  · rfl
  · rename_i hoff
    exact (hnz (ite_eq_right hoff)).elim

private theorem square_product {dim : ℕ} (pivot : Fin dim → Fin 4)
    (base : Bits 4) (dirs : Fin dim → Bits 4) (phase : Fin dim → ZMod 4)
    (quad : Fin dim → Fin dim → ZMod 2) (points : Fin 4 → Bits 4)
    (hsum : ∑ vertex, points vertex = 0)
    (hnz : ∀ vertex, quadraticKet (256 : ZMod 65537) pivot base dirs phase quad
      (points vertex) ≠ 0) :
    (∏ vertex, (quadraticKet (256 : ZMod 65537) pivot base dirs phase quad
      (points vertex)) ^ 2) = 1 := by
  let coords (vertex : Fin 4) : Bits dim := fun index => points vertex (pivot index)
  let exponent (vertex : Fin 4) := (quadraticPhase phase quad (coords vertex)).val
  have phaseSum : (∑ vertex, phaseModTwo (quadraticPhase phase quad (coords vertex))) = 0 := by
    simp_rw [quadraticPhase_mod_two]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro index _
    have coordSum : (∑ vertex, coords vertex index) = 0 := by
      simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hsum (pivot index)
    rw [← Finset.mul_sum, coordSum, mul_zero]
  have evenSum : 2 ∣ ∑ vertex, exponent vertex := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sum]
    exact phaseSum
  obtain ⟨half, hhalf⟩ := evenSum
  have imagFourth : (256 : ZMod 65537) ^ 4 = 1 := by decide
  calc
    _ = ∏ vertex, ((256 : ZMod 65537) ^ 2) ^ exponent vertex := by
      apply Finset.prod_congr rfl
      intro vertex _
      have amp : quadraticKet (256 : ZMod 65537) pivot base dirs phase quad (points vertex) =
          256 ^ exponent vertex :=
        quadraticKet_eq_phase_of_ne_zero pivot base dirs phase quad _ (hnz vertex)
      rw [amp, pow_right_comm]
    _ = 1 := by
      rw [Finset.prod_pow_eq_pow_sum, hhalf, pow_mul _ 2 half,
        ← pow_mul (256 : ZMod 65537) 2 2, imagFourth, one_pow]

private def paritySquare (parity : Fin 2) : Fin 4 → Bits 4 :=
  if parity = 0 then
    ![![0, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]]
  else
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 1, 1, 0]]

private theorem paritySquare_sum (parity : Fin 2) : ∑ vertex, paritySquare parity vertex = 0 := by
  funext bit
  have checks : ∀ (parity : Fin 2) (bit : Fin 4),
      (∑ vertex, paritySquare parity vertex bit) = 0 := by decide
  simpa only [Finset.sum_apply, Pi.zero_apply] using checks parity bit

private theorem paritySquare_weight : ∀ (parity : Fin 2) (vertex : Fin 4),
    weight (paritySquare parity vertex) % 2 = parity.val := by decide

private theorem no_parity_square {dim : ℕ} (pivot : Fin dim → Fin 4)
    (base : Bits 4) (dirs : Fin dim → Bits 4) (phase : Fin dim → ZMod 4)
    (quad : Fin dim → Fin dim → ZMod 2) (parity : Fin 2) (coeff : ZMod 65537)
    (hcoeff : coeff ≠ 0)
    (heval : ∀ vertex, quadraticKet (256 : ZMod 65537) pivot base dirs phase quad
      (paritySquare parity vertex) = coeff * 256 ^ (weight (paritySquare parity vertex) / 2)) :
    False := by
  have imagUnit : IsUnit (256 : ZMod 65537) :=
    isUnit_iff_exists_inv.mpr ⟨256 ^ 3, by decide⟩
  have hnz (vertex : Fin 4) : quadraticKet (256 : ZMod 65537) pivot base dirs phase quad
      (paritySquare parity vertex) ≠ 0 := by
    rw [heval]
    intro productZero
    exact hcoeff ((imagUnit.pow _).mul_left_inj.mp (productZero.trans (zero_mul _).symm))
  have hproduct := square_product pivot base dirs phase quad _ (paritySquare_sum parity) hnz
  have firstWeight : ∀ parity : Fin 2, weight (paritySquare parity 0) / 2 = 0 := by decide
  have firstAmp := quadraticKet_eq_phase_of_ne_zero pivot base dirs phase quad _ (hnz 0)
  rw [heval, firstWeight, pow_zero, mul_one] at firstAmp
  have coeffEighth : coeff ^ 8 = 1 := by
    rw [firstAmp, pow_right_comm _ _ 8,
      show (256 : ZMod 65537) ^ 8 = 1 by decide, one_pow]
  have phaseProduct : ∀ parity : Fin 2,
      (∏ vertex, (((256 : ZMod 65537) ^ (weight (paritySquare parity vertex) / 2)) ^ 2)) =
        -1 := by decide
  simp only [heval, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, phaseProduct] at hproduct
  rw [← pow_mul, show 2 * 4 = 8 by decide, coeffEighth, one_mul] at hproduct
  exact (by decide : (-1 : ZMod 65537) ≠ 1) hproduct

theorem O2.four_qubit_quotient_nonzero (u : Ket (ZMod 65537) 4) (hu : IsQuadraticKet (256 : ZMod 65537) u) :
    quotientKet 256 u ≠ 0 := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, _, _, hbase, _, chart⟩ := hu
  intro hquot
  let coeff : Fin 2 → ZMod 65537 := ![u 0, u (Pi.single (0 : Fin 4) 1)]
  have expand (point : Bits 4) : u point =
      coeff 0 * parityKet 256 0 point + coeff 1 * parityKet 256 1 point := by
    have evaluated := congrFun hquot point
    simp only [quotientKet, LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, sub_eq_zero] at evaluated
    exact (sub_eq_iff_eq_add.mp evaluated).trans (add_comm _ _)
  have nonzeroCoeff : ∃ parity, coeff parity ≠ 0 := by
    by_contra! hzero
    have baseAmp : u base = 1 := by
      rw [chart]
      simp [quadraticKet, hbase, quadraticPhase]
    have baseExpand := expand base
    rw [hzero 0, hzero 1, zero_mul, zero_mul, add_zero, baseAmp] at baseExpand
    exact (by decide : (1 : ZMod 65537) ≠ 0) baseExpand
  obtain ⟨parity, hcoeff⟩ := nonzeroCoeff
  apply no_parity_square pivot base dirs phase quad parity (coeff parity) hcoeff
  intro vertex
  rw [← chart, expand]
  fin_cases parity
  · have hweight : weight (paritySquare 0 vertex) % 2 = 0 := paritySquare_weight 0 vertex
    simp [parityKet, hweight]
  · have hweight : weight (paritySquare 1 vertex) % 2 = 1 := paritySquare_weight 1 vertex
    simp [parityKet, hweight]
