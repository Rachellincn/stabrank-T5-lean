import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.FiniteImag
import LeanWorkspace.Proofs.O2.Nonzero4
import LeanWorkspace.Proofs.O2.NormalizeRays
import LeanWorkspace.Proofs.O2.SortedRuns

open Matrix
open scoped BigOperators

open O2

private abbrev K := ZMod 65537

private instance : Fact (Nat.Prime 65537) := ⟨fermat_prime_gaussian_reduction.1⟩

private def basis (index : Fin 16) : Bits 4 :=
  fun bit => if index.val.testBit bit.val then 1 else 0

private theorem basis_index : ∀ index : Fin 16, bitIndex (basis index) = index.val := by decide

private theorem basis_surjective (point : Bits 4) : ∃ index, basis index = point := by
  let choices : Fin 4 → Fin 2 := fun bit => ⟨(point bit).val, ZMod.val_lt _⟩
  have allPoints : ∀ digits : Fin 4 → Fin 2, ∃ index : Fin 16,
      ∀ bit : Fin 4, (basis index bit).val = (digits bit).val := by decide
  obtain ⟨index, hindex⟩ := allPoints choices
  exact ⟨index, funext fun bit => ZMod.val_injective 2 (hindex bit)⟩

private theorem basis_zero : basis 0 = 0 := by
  funext bit
  exact (by decide : ∀ bit : Fin 4, basis 0 bit = 0) bit

private theorem basis_one : basis 1 = Pi.single (0 : Fin 4) 1 := by
  funext bit
  exact (by decide : ∀ bit : Fin 4, basis 1 bit = (Pi.single (0 : Fin 4) 1 : Bits 4) bit) bit

private def cubeCoord (origin low middle high : ZMod 2) (side : Fin 8) : ZMod 2 :=
  origin + (if side.val.testBit 0 then low else 0) +
    (if side.val.testBit 1 then middle else 0) + (if side.val.testBit 2 then high else 0)

private def cubeDiff : (Fin 8 → ZMod 4) →+ ZMod 4 where
  toFun values := values 0 + values 3 + values 5 + values 6 -
    (values 1 + values 2 + values 4 + values 7)
  map_zero' := by decide
  map_add' first second := by
    simp only [Pi.add_apply]
    ring

private theorem cube_linear : ∀ (origin low middle high : ZMod 2) (coeff : ZMod 4),
    cubeDiff (fun side => coeff * (cubeCoord origin low middle high side).val) = 0 := by decide

private theorem cube_quadratic : ∀ (origin low middle high origin' low' middle' high' : ZMod 2)
    (coeff : ZMod 2), cubeDiff (fun side => 2 *
      ((coeff.val * (cubeCoord origin low middle high side).val *
        (cubeCoord origin' low' middle' high' side).val : ℕ) : ZMod 4)) = 0 := by decide

private theorem cube_phase {dim : ℕ} (phase : Fin dim → ZMod 4)
    (quad : Fin dim → Fin dim → ZMod 2) (origin low middle high : Bits dim) :
    cubeDiff (fun side => quadraticPhase phase quad
      (fun bit => cubeCoord (origin bit) (low bit) (middle bit) (high bit) side)) = 0 := by
  let coord (side : Fin 8) (bit : Fin dim) :=
    cubeCoord (origin bit) (low bit) (middle bit) (high bit) side
  have expand : (fun side => quadraticPhase phase quad (coord side)) =
      (∑ bit, fun side => phase bit * (coord side bit).val) +
      ∑ first, ∑ second, fun side => if first < second then
        (2 : ZMod 4) * ((quad first second).val * (coord side first).val *
          (coord side second).val : ℕ) else 0 := by
    funext side
    simp only [quadraticPhase, Pi.add_apply, Finset.sum_apply, Nat.cast_sum]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun first _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun second _ => ?_
    split <;> rfl
  change cubeDiff (fun side => quadraticPhase phase quad (coord side)) = 0
  rw [expand, map_add]
  simp only [map_sum, coord, cube_linear, Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun first _ => Finset.sum_eq_zero fun second _ => ?_
  by_cases horder : first < second
  · simpa only [horder, ite_true, coord] using
      cube_quadratic (origin first) (low first) (middle first) (high first)
        (origin second) (low second) (middle second) (high second) (quad first second)
  · simp [horder, ← Pi.zero_def]

private def phaseParity : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private theorem square_phase {dim : ℕ} (phase : Fin dim → ZMod 4)
    (quad : Fin dim → Fin dim → ZMod 2) (coords : Fin 4 → Bits dim)
    (hsum : ∑ vertex, coords vertex = 0) :
    2 ∣ ∑ vertex, (quadraticPhase phase quad (coords vertex)).val := by
  have phaseSum : (∑ vertex, phaseParity (quadraticPhase phase quad (coords vertex))) = 0 := by
    simp only [quadraticPhase, map_add, map_mul, map_sum, map_ofNat, map_natCast,
      ZMod.natCast_zmod_val, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun bit _ => ?_
    have hbit : (∑ vertex, coords vertex bit) = 0 := by
      simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hsum bit
    rw [← Finset.mul_sum, hbit, mul_zero]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sum]
  exact phaseSum

private def inSupport {dim : ℕ} (pivot : Fin dim → Fin 4) (base : Bits 4)
    (dirs : Fin dim → Bits 4) (point : Bits 4) : Prop :=
  point = base + ∑ bit, point (pivot bit) • dirs bit

private theorem add_self_bits (point : Bits 4) : point + point = 0 := by
  funext bit
  exact (by decide : ∀ value : ZMod 2, value + value = 0) (point bit)

private theorem support_add_three {dim : ℕ} (pivot : Fin dim → Fin 4) (base : Bits 4)
    (dirs : Fin dim → Bits 4) (first second third : Bits 4)
    (hfirst : inSupport pivot base dirs first) (hsecond : inSupport pivot base dirs second)
    (hthird : inSupport pivot base dirs third) : inSupport pivot base dirs (first + second + third) := by
  unfold inSupport at *
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [← show base + base + base = base by rw [add_self_bits, zero_add]]
  calc
    _ = (base + ∑ bit, first (pivot bit) • dirs bit) +
        (base + ∑ bit, second (pivot bit) • dirs bit) +
        (base + ∑ bit, third (pivot bit) • dirs bit) := by
          exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hfirst hsecond) hthird
    _ = _ := by abel

private theorem support_of_three {dim : ℕ} (pivot : Fin dim → Fin 4) (base : Bits 4)
    (dirs : Fin dim → Bits 4) (first second third fourth : Bits 4)
    (hsum : first + second + third + fourth = 0)
    (hfirst : inSupport pivot base dirs first) (hsecond : inSupport pivot base dirs second)
    (hthird : inSupport pivot base dirs third) : inSupport pivot base dirs fourth := by
  have hf : first + second + third = fourth := by
    rw [← add_zero (first + second + third), ← add_self_bits fourth, ← add_assoc, hsum, zero_add]
  rw [← hf]
  exact support_add_three pivot base dirs first second third hfirst hsecond hthird

private theorem imag_ne_zero : (256 : K) ≠ 0 := by decide

private theorem imag_four : (256 : K) ^ 4 = 1 := by decide

private theorem chart_scaled {dim : ℕ} (pivot : Fin dim → Fin 4) (base : Bits 4)
    (dirs : Fin dim → Bits 4) (phase : Fin dim → ZMod 4) (quad : Fin dim → Fin dim → ZMod 2)
    (scale : K) (hscale : scale ≠ 0) (point : Bits 4) :
    let eval := scale * quadraticKet (256 : K) pivot base dirs phase quad point
    (eval ≠ 0 ↔ inSupport pivot base dirs point) ∧
      (eval ≠ 0 → eval = scale * 256 ^ (quadraticPhase phase quad (fun bit => point (pivot bit))).val) := by
  dsimp only [quadraticKet, inSupport]
  split
  · rename_i hpoint
    exact ⟨⟨fun _ => hpoint, fun _ => mul_ne_zero hscale (pow_ne_zero _ imag_ne_zero)⟩, fun _ => rfl⟩
  · rename_i hpoint
    rw [mul_zero]
    exact ⟨⟨fun hnz => (hnz rfl).elim, fun h => (hpoint h).elim⟩, fun hnz => (hnz rfl).elim⟩

private abbrev Square := Fin 4 → Fin 16
private abbrev Cube := Fin 8 → Fin 16

private def squareTest (eval : Fin 16 → K) (square : Square) : Bool :=
  let count := ∑ vertex : Fin 4, if eval (square vertex) = 0 then 0 else (1 : ℕ)
  let prod := ∏ vertex : Fin 4, eval (square vertex)
  decide (count ≠ 3) && (prod == 0 || prod ^ 2 == 1)

private def cubeTest (eval : Fin 16 → K) (cube : Cube) : Bool :=
  let pos := eval (cube 0) * eval (cube 3) * eval (cube 5) * eval (cube 6)
  let neg := eval (cube 1) * eval (cube 2) * eval (cube 4) * eval (cube 7)
  pos == 0 || neg == 0 || pos == neg

private theorem squareTest_chart (ket : Ket K 4) (hket : IsQuadraticKet 256 ket)
    (scale : K) (hscale : scale ≠ 0) (hscale8 : scale ^ 8 = 1)
    (square : Square) (hsum : ∑ vertex, basis (square vertex) = 0) :
    squareTest (fun point => scale * ket (basis point)) square = true := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, _, _, _, _, rfl⟩ := hket
  let point (vertex : Fin 4) := basis (square vertex)
  let eval (vertex : Fin 4) := scale * quadraticKet (256 : K) pivot base dirs phase quad (point vertex)
  let has (vertex : Fin 4) := inSupport pivot base dirs (point vertex)
  let coords (vertex : Fin 4) : Bits dim := fun bit => point vertex (pivot bit)
  let exponent (vertex : Fin 4) := (quadraticPhase phase quad (coords vertex)).val
  have support (vertex : Fin 4) : eval vertex ≠ 0 ↔ has vertex :=
    (chart_scaled pivot base dirs phase quad scale hscale _).1
  have amplitude (vertex : Fin 4) : eval vertex ≠ 0 → eval vertex = scale * 256 ^ exponent vertex :=
    (chart_scaled pivot base dirs phase quad scale hscale _).2
  have fourSum : point 0 + point 1 + point 2 + point 3 = 0 :=
    (Fin.sum_univ_four point).symm.trans hsum
  simp only [squareTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  change (∑ vertex : Fin 4, if eval vertex = 0 then 0 else (1 : ℕ)) ≠ 3 ∧
    ((∏ vertex, eval vertex) = 0 ∨ (∏ vertex, eval vertex)^2 = 1)
  constructor
  · rw [Fin.sum_univ_four]
    by_cases hzero : eval 0 = 0 <;> by_cases hone : eval 1 = 0 <;>
      by_cases htwo : eval 2 = 0 <;> by_cases hthree : eval 3 = 0 <;>
      simp [hzero, hone, htwo, hthree]
    · exact ((support 0).2 (support_of_three pivot base dirs _ _ _ _
        (by simpa only [add_assoc, add_comm, add_left_comm] using fourSum)
        ((support 1).1 hone) ((support 2).1 htwo) ((support 3).1 hthree))) hzero
    · exact ((support 1).2 (support_of_three pivot base dirs _ _ _ _
        (by simpa only [add_assoc, add_comm, add_left_comm] using fourSum)
        ((support 0).1 hzero) ((support 2).1 htwo) ((support 3).1 hthree))) hone
    · exact ((support 2).2 (support_of_three pivot base dirs _ _ _ _
        (by simpa only [add_assoc, add_comm, add_left_comm] using fourSum)
        ((support 0).1 hzero) ((support 1).1 hone) ((support 3).1 hthree))) htwo
    · exact ((support 3).2 (support_of_three pivot base dirs _ _ _ _ fourSum
        ((support 0).1 hzero) ((support 1).1 hone) ((support 2).1 htwo))) hthree
  · by_cases hall : ∀ vertex, eval vertex ≠ 0
    · right
      have hcoords : ∑ vertex, coords vertex = 0 := by
        funext bit
        simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hsum (pivot bit)
      obtain ⟨half, hhalf⟩ := square_phase phase quad coords hcoords
      simp only [fun vertex => amplitude vertex (hall vertex), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
      change (scale ^ 4 * (256 : K) ^ (∑ vertex, exponent vertex)) ^ 2 = 1
      rw [hhalf, mul_pow, ← pow_mul, hscale8, one_mul, ← pow_mul,
        show (2 * half) * 2 = 4 * half by omega, pow_mul, imag_four, one_pow]
    · push Not at hall
      obtain ⟨vertex, hvertex⟩ := hall
      exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ vertex) hvertex)

private theorem pow_imag_add : ∀ (left right : ZMod 4),
    (256 : K) ^ (left + right).val = 256 ^ left.val * 256 ^ right.val := by decide

private theorem cubeTest_chart (ket : Ket K 4) (hket : IsQuadraticKet 256 ket)
    (scale : K) (hscale : scale ≠ 0) (cube : Cube)
    (hcoords : ∀ side bit, basis (cube side) bit = cubeCoord (basis (cube 0) bit)
      (basis (cube 1) bit + basis (cube 0) bit) (basis (cube 2) bit + basis (cube 0) bit)
      (basis (cube 4) bit + basis (cube 0) bit) side) :
    cubeTest (fun point => scale * ket (basis point)) cube = true := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, _, _, _, _, rfl⟩ := hket
  let eval (side : Fin 8) := scale * quadraticKet (256 : K) pivot base dirs phase quad (basis (cube side))
  let exponent (side : Fin 8) := quadraticPhase phase quad (fun bit => basis (cube side) (pivot bit))
  have amplitude (side : Fin 8) : eval side ≠ 0 → eval side = scale * 256 ^ (exponent side).val :=
    (chart_scaled pivot base dirs phase quad scale hscale _).2
  simp only [cubeTest, Bool.or_eq_true, beq_iff_eq]
  change (eval 0 * eval 3 * eval 5 * eval 6 = 0 ∨ eval 1 * eval 2 * eval 4 * eval 7 = 0) ∨
    eval 0 * eval 3 * eval 5 * eval 6 = eval 1 * eval 2 * eval 4 * eval 7
  by_cases hpos : eval 0 * eval 3 * eval 5 * eval 6 = 0
  · exact Or.inl (Or.inl hpos)
  by_cases hneg : eval 1 * eval 2 * eval 4 * eval 7 = 0
  · exact Or.inl (Or.inr hneg)
  simp only [mul_ne_zero_iff] at hpos hneg
  have hphase : cubeDiff exponent = 0 := by
    have hexpand : exponent = fun side => quadraticPhase phase quad (fun bit =>
        cubeCoord (basis (cube 0) (pivot bit)) (basis (cube 1) (pivot bit) + basis (cube 0) (pivot bit))
          (basis (cube 2) (pivot bit) + basis (cube 0) (pivot bit))
          (basis (cube 4) (pivot bit) + basis (cube 0) (pivot bit)) side) := by
      funext side
      dsimp [exponent]
      congr 1
      exact funext fun bit => hcoords side (pivot bit)
    rw [hexpand]
    exact cube_phase phase quad _ _ _ _
  change exponent 0 + exponent 3 + exponent 5 + exponent 6 -
    (exponent 1 + exponent 2 + exponent 4 + exponent 7) = 0 at hphase
  right
  rw [amplitude 0 hpos.1.1.1, amplitude 3 hpos.1.1.2, amplitude 5 hpos.1.2, amplitude 6 hpos.2,
    amplitude 1 hneg.1.1.1, amplitude 2 hneg.1.1.2, amplitude 4 hneg.1.2, amplitude 7 hneg.2]
  calc
    _ = scale^4 * 256 ^ (exponent 0 + exponent 3 + exponent 5 + exponent 6).val := by
      simp only [pow_imag_add]
      ring
    _ = scale^4 * 256 ^ (exponent 1 + exponent 2 + exponent 4 + exponent 7).val := by
      rw [sub_eq_zero.mp hphase]
    _ = _ := by
      simp only [pow_imag_add]
      ring

private def squaresAt (point : Fin 16) : List Square :=
  match point.val with
  | 3 => [![0, 1, 2, 3]]
  | 5 => [![0, 1, 4, 5]]
  | 6 => [![0, 2, 4, 6]]
  | 7 => [![0, 1, 6, 7], ![1, 2, 4, 7], ![1, 3, 5, 7], ![2, 3, 6, 7]]
  | 9 => [![0, 1, 8, 9]]
  | 10 => [![0, 2, 8, 10]]
  | 11 => [![0, 1, 10, 11], ![1, 2, 8, 11]]
  | 12 => [![0, 4, 8, 12], ![0, 5, 9, 12], ![0, 6, 10, 12]]
  | 13 => [![1, 4, 8, 13]]
  | 14 => [![1, 2, 13, 14]]
  | _ => []

private def cubesAt (point : Fin 16) : List Cube :=
  match point.val with
  | 7 => [![0, 1, 3, 2, 5, 4, 6, 7]]
  | 14 => [![1, 2, 7, 4, 11, 8, 13, 14]]
  | _ => []

private def correctSquare (point : Fin 16) (square : Square) : Prop :=
  (∀ vertex, square vertex ≤ point) ∧ (∀ bit : Fin 4, (∑ vertex, basis (square vertex) bit) = 0)

private def correctCube (point : Fin 16) (cube : Cube) : Prop :=
  (∀ side, cube side ≤ point) ∧
  (∀ (side : Fin 8) (bit : Fin 4), basis (cube side) bit = cubeCoord (basis (cube 0) bit)
    (basis (cube 1) bit + basis (cube 0) bit) (basis (cube 2) bit + basis (cube 0) bit)
    (basis (cube 4) bit + basis (cube 0) bit) side)

private instance (point : Fin 16) (square : Square) : Decidable (correctSquare point square) :=
  inferInstanceAs (Decidable (_ ∧ _))

private instance (point : Fin 16) (cube : Cube) : Decidable (correctCube point cube) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem correct_squares : ∀ point : Fin 16,
    (squaresAt point).all (fun square => decide (correctSquare point square)) = true := by decide

private theorem correct_cubes : ∀ point : Fin 16,
    (cubesAt point).all (fun cube => decide (correctCube point cube)) = true := by decide

private theorem correct_square_of_mem {point : Fin 16} {square : Square}
    (hmem : square ∈ squaresAt point) : correctSquare point square :=
  of_decide_eq_true (List.all_eq_true.mp (correct_squares point) square hmem)

private theorem correct_cube_of_mem {point : Fin 16} {cube : Cube}
    (hmem : cube ∈ cubesAt point) : correctCube point cube :=
  of_decide_eq_true (List.all_eq_true.mp (correct_cubes point) cube hmem)

private def localTests (eval : Fin 16 → K) (point : Fin 16) : Bool :=
  (squaresAt point).all (squareTest eval) && (cubesAt point).all (cubeTest eval)

private theorem localTests_chart (ket : Ket K 4) (hket : IsQuadraticKet 256 ket)
    (scale : K) (hscale : scale ≠ 0) (hscale8 : scale ^ 8 = 1) (point : Fin 16) :
    localTests (fun index => scale * ket (basis index)) point = true := by
  simp only [localTests, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro square hmem
    apply squareTest_chart ket hket scale hscale hscale8 square
    funext bit
    simpa only [Finset.sum_apply, Pi.zero_apply] using (correct_square_of_mem hmem).2 bit
  · intro cube hmem
    exact cubeTest_chart ket hket scale hscale cube (correct_cube_of_mem hmem).2

private theorem localTests_congr {eval other : Fin 16 → K} (point : Fin 16)
    (heq : ∀ index ≤ point, eval index = other index) : localTests eval point = localTests other point := by
  apply Bool.eq_iff_iff.mpr
  simp only [localTests, Bool.and_eq_true, List.all_eq_true]
  have hsquare (square : Square) (hmem : square ∈ squaresAt point) :
      squareTest eval square = squareTest other square := by
    have hagree (vertex : Fin 4) := heq _ ((correct_square_of_mem hmem).1 vertex)
    simp only [squareTest, hagree]
  have hcube (cube : Cube) (hmem : cube ∈ cubesAt point) : cubeTest eval cube = cubeTest other cube := by
    have hagree (side : Fin 8) := heq _ ((correct_cube_of_mem hmem).1 side)
    simp only [cubeTest, hagree]
  exact and_congr (forall_congr' fun square => forall_congr' fun hmem => by rw [hsquare square hmem])
    (forall_congr' fun cube => forall_congr' fun hmem => by rw [hcube cube hmem])

private def alphabet : Fin 5 → K := ![0, 1, 256, -1, -256]

private def modeFirst : Fin 5 → K := ![0, 1, 1, 1, 1]

private def modeSecond : Fin 5 → K := ![1, 0, -1, 256, -256]

private def modeGap (mode : Fin 5) : K := modeSecond mode - modeFirst mode

private def inverseGap : Fin 5 → K := ![1, 65536, 32768, 32640, 32896]

private theorem mul_inverseGap : ∀ mode : Fin 5, modeGap mode * inverseGap mode = 1 := by decide

private def evenFactor : Fin 16 → K :=
  ![1, 0, 0, 256, 0, 256, 256, 0, 0, 256, 256, 0, 256, 0, 0, -1]

private def oddFactor : Fin 16 → K :=
  ![0, 1, 1, 0, 1, 0, 0, 256, 1, 0, 0, 256, 0, 256, 256, 0]

private theorem evenFactor_eq : ∀ point : Fin 16, evenFactor point = parityKet 256 0 (basis point) :=
  by decide

private theorem oddFactor_eq : ∀ point : Fin 16, oddFactor point = parityKet 256 1 (basis point) :=
  by decide

private def shapeMode (shape : Fin 25) : Fin 5 := ⟨shape.val / 5, by omega⟩

private def shapeOffset (shape : Fin 25) : Fin 5 := ⟨shape.val % 5, by omega⟩

private theorem shape_exists : ∀ mode offset : Fin 5, ∃ shape : Fin 25,
    shapeMode shape = mode ∧ shapeOffset shape = offset := by decide

private def offsetAt (shape : Fin 25) (point : Fin 16) : K :=
  alphabet (shapeOffset shape) * evenFactor point + modeFirst (shapeMode shape) * oddFactor point

private def rawAt (shape : Fin 25) (point : Fin 16) (value : K) : K :=
  modeGap (shapeMode shape) * value + offsetAt shape point

private def fits (shape : Fin 25) (point : Fin 16) (value : K) : Bool :=
  (List.finRange 5).any fun digit => alphabet digit == rawAt shape point value

private def choices (first second third : Fin 25) (point : Fin 16) : List K :=
  let values := if point.val < 2 then [0] else if point.val = 2 then [1] else
    (List.finRange 5).map fun digit => (alphabet digit - offsetAt first point) * inverseGap (shapeMode first)
  values.filter fun value => fits first point value && fits second point value && fits third point value

private def tripleTests (first second third : Fin 25) (row : Fin 16 → K) (point : Fin 16) : Bool :=
  localTests (fun index => rawAt first index (row index)) point &&
  localTests (fun index => rawAt second index (row index)) point &&
  localTests (fun index => rawAt third index (row index)) point

private def extend (row : Fin 16 → K) (point : Fin 16) (value : K) : Fin 16 → K :=
  fun index => if index = point then value else row index

private def search (first second third : Fin 25) : ℕ → List (Fin 16 → K)
  | 0 => [fun _ => 0]
  | step + 1 => if hstep : step < 16 then
      let point : Fin 16 := ⟨step, hstep⟩
      (search first second third step).flatMap fun row =>
        (choices first second third point).filterMap fun value =>
          let next := extend row point value
          if tripleTests first second third next point then some next else none
    else []

private theorem choices_complete {first second third : Fin 25} {row : Fin 16 → K}
    (hzero : row 0 = 0) (hone : row 1 = 0) (htwo : row 2 = 1) (point : Fin 16)
    (hfirst : ∃ digit, rawAt first point (row point) = alphabet digit)
    (hsecond : ∃ digit, rawAt second point (row point) = alphabet digit)
    (hthird : ∃ digit, rawAt third point (row point) = alphabet digit) :
    row point ∈ choices first second third point := by
  obtain ⟨firstDigit, hfirst⟩ := hfirst
  obtain ⟨secondDigit, hsecond⟩ := hsecond
  obtain ⟨thirdDigit, hthird⟩ := hthird
  have hfit (shape : Fin 25) (digit : Fin 5) (hdigit : rawAt shape point (row point) = alphabet digit) :
      fits shape point (row point) = true := by
    exact List.any_eq_true.mpr ⟨digit, List.mem_finRange digit, beq_iff_eq.mpr hdigit.symm⟩
  unfold choices
  apply List.mem_filter.mpr
  refine ⟨?_, by simp [hfit first _ hfirst, hfit second _ hsecond, hfit third _ hthird]⟩
  split
  · rename_i hpoint
    have hcases : point = 0 ∨ point = 1 := by
      have hcases : point.val = 0 ∨ point.val = 1 := by omega
      exact hcases.imp Fin.ext Fin.ext
    rcases hcases with rfl | rfl <;> simp [hzero, hone]
  · split
    · rename_i hpoint
      have hpoint : point = 2 := Fin.ext hpoint
      simp [hpoint, htwo]
    · apply List.mem_map.mpr
      refine ⟨firstDigit, List.mem_finRange _, ?_⟩
      rw [← hfirst, rawAt, add_sub_cancel_right, mul_comm _ (row point), mul_assoc,
        mul_inverseGap, mul_one]

private theorem search_complete {first second third : Fin 25} {row : Fin 16 → K}
    (hchoices : ∀ point, row point ∈ choices first second third point)
    (htests : ∀ point, tripleTests first second third row point = true) (step : ℕ) (hstep : step ≤ 16) :
    ∃ found ∈ search first second third step, ∀ point : Fin 16, point.val < step → found point = row point := by
  induction step with
  | zero => exact ⟨fun _ => 0, List.mem_cons_self, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ step ih =>
    obtain ⟨found, hfound, hagree⟩ := ih (by omega)
    have hlt : step < 16 := by omega
    let point : Fin 16 := ⟨step, hlt⟩
    have hagreeNext (index : Fin 16) (hindex : index ≤ point) :
        extend found point (row point) index = row index := by
      rcases lt_or_eq_of_le hindex with hlt' | rfl
      · exact (ite_eq_right (ne_of_lt hlt')).trans (hagree index hlt')
      · exact ite_eq_left rfl
    have htest : tripleTests first second third (extend found point (row point)) point = true := by
      have hlocal (shape : Fin 25) :
          localTests (fun index => rawAt shape index (extend found point (row point) index)) point =
          localTests (fun index => rawAt shape index (row index)) point :=
        localTests_congr point fun index hi => congrArg (rawAt shape index) (hagreeNext index hi)
      simpa only [tripleTests, hlocal] using htests point
    refine ⟨extend found point (row point), ?_, fun index hi => hagreeNext index (Nat.le_of_lt_succ hi)⟩
    rw [search, dite_eq_left hlt]
    apply List.mem_flatMap.mpr
    refine ⟨found, hfound, List.mem_filterMap.mpr ⟨row point, hchoices point, ?_⟩⟩
    change (if tripleTests first second third (extend found point (row point)) point then
      some (extend found point (row point)) else none) = some (extend found point (row point))
    rw [htest, ite_eq_left rfl]

private def checkFirst (first : Fin 25) : Bool :=
  (List.finRange 25).all fun second => (List.finRange 25).all fun third =>
    if first < second ∧ second < third then (search first second third 15).isEmpty else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem check_first : ∀ first : Fin 25, checkFirst first = true := by
  intro first
  fin_cases first <;> decide

private theorem search_empty {first second third : Fin 25} (hfirst : first < second) (hsecond : second < third) :
    search first second third 15 = [] := by
  have hsecondCheck := List.all_eq_true.mp (check_first first) second (List.mem_finRange second)
  have hthirdCheck := List.all_eq_true.mp hsecondCheck third (List.mem_finRange third)
  exact List.nil_of_isEmpty (by simpa only [hfirst, hsecond, and_self, ite_true] using hthirdCheck)

private theorem alphabet_phase : ∀ phase : ZMod 4, ∃ digit : Fin 5,
    (256 : K) ^ phase.val = alphabet digit := by decide

private theorem ket_alphabet (ket : Ket K 4) (hket : IsQuadraticKet 256 ket) (point : Bits 4) :
    ∃ digit, ket point = alphabet digit := by
  obtain ⟨dim, pivot, base, dirs, phase, quad, _, _, _, _, rfl⟩ := hket
  simp only [quadraticKet]
  split
  · exact alphabet_phase _
  · exact ⟨0, rfl⟩

private theorem alphabet_mul : ∀ first second : Fin 5, ∃ digit : Fin 5,
    alphabet first * alphabet second = alphabet digit := by decide

private theorem classify_pair : ∀ first second : Fin 5, alphabet first ≠ alphabet second →
    ∃ mode scale : Fin 5, alphabet scale ≠ 0 ∧ alphabet scale ^ 8 = 1 ∧
      alphabet scale * alphabet first = modeFirst mode ∧
      alphabet scale * alphabet second = modeSecond mode := by decide

private def projected (ket : Ket K 4) (point : Fin 16) : K := quotientKet 256 ket (basis point)

private theorem projected_eq (ket : Ket K 4) (point : Fin 16) :
    projected ket point = ket (basis point) - ket (basis 0) * evenFactor point -
      ket (basis 1) * oddFactor point := by
  rw [evenFactor_eq, oddFactor_eq, basis_zero, basis_one]
  rfl

private theorem projected_two (ket : Ket K 4) : projected ket 2 = ket (basis 2) - ket (basis 1) := by
  rw [projected_eq, show evenFactor 2 = 0 by decide, show oddFactor 2 = 1 by decide,
    mul_zero, sub_zero, mul_one]

private def normalized (ket : Ket K 4) (point : Fin 16) : K := (projected ket 2)⁻¹ * projected ket point

private def Describes (row : Fin 16 → K) (ket : Ket K 4) (shape : Fin 25) : Prop :=
  ∃ scale : K, scale ≠ 0 ∧ scale ^ 8 = 1 ∧
    (∀ point : Fin 16, ∃ digit : Fin 5, scale * ket (basis point) = alphabet digit) ∧
    (∀ point : Fin 16, rawAt shape point (row point) = scale * ket (basis point))

private theorem describes_normalized (ket : Ket K 4) (hket : IsQuadraticKet 256 ket)
    (hnz : projected ket 2 ≠ 0) : ∃ shape, Describes (normalized ket) ket shape := by
  obtain ⟨first, hfirst⟩ := ket_alphabet ket hket (basis 1)
  obtain ⟨second, hsecond⟩ := ket_alphabet ket hket (basis 2)
  have hne : alphabet first ≠ alphabet second := by
    intro heq
    apply hnz
    rw [projected_two, hfirst, hsecond, heq, sub_self]
  obtain ⟨mode, scale, hscale, hscale8, hmodeFirst, hmodeSecond⟩ := classify_pair first second hne
  have canScale (point : Bits 4) : ∃ digit, alphabet scale * ket point = alphabet digit := by
    obtain ⟨rawDigit, hrawDigit⟩ := ket_alphabet ket hket point
    rw [hrawDigit]
    exact alphabet_mul scale rawDigit
  obtain ⟨offset, hoffset⟩ := canScale (basis 0)
  obtain ⟨shape, hshapeMode, hshapeOffset⟩ := shape_exists mode offset
  refine ⟨shape, alphabet scale, hscale, hscale8, fun point => canScale (basis point), ?_⟩
  have hgap : modeGap (shapeMode shape) = alphabet scale * projected ket 2 := by
    rw [hshapeMode, modeGap, ← hmodeFirst, ← hmodeSecond, ← mul_sub, projected_two, hfirst, hsecond]
  intro point
  have hproject : modeGap (shapeMode shape) * normalized ket point = alphabet scale * projected ket point := by
    rw [hgap, normalized]
    calc
      _ = alphabet scale * ((projected ket 2 * (projected ket 2)⁻¹) * projected ket point) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hnz, one_mul]
  rw [rawAt, hproject, offsetAt, hshapeMode, hshapeOffset, ← hoffset, ← hmodeFirst,
    ← hfirst, projected_eq]
  ring

private theorem describes_same_ray {row : Fin 16 → K} {left right : Ket K 4} {shape : Fin 25}
    (hleft : Describes row left shape) (hright : Describes row right shape) : MinorsZero left right := by
  obtain ⟨leftScale, hleftScale, _, _, hleft⟩ := hleft
  obtain ⟨rightScale, _, _, _, hright⟩ := hright
  have hscale (point : Bits 4) : leftScale * left point = rightScale * right point := by
    obtain ⟨index, rfl⟩ := basis_surjective point
    exact (hleft index).symm.trans (hright index)
  intro first second
  apply mul_left_cancel₀ hleftScale
  rw [← mul_assoc, ← mul_assoc, hscale, hscale]
  ring

private def ValidShape (row : Fin 16 → K) (shape : Fin 25) : Prop :=
  (∀ point, ∃ digit, rawAt shape point (row point) = alphabet digit) ∧
  (∀ point, localTests (fun index => rawAt shape index (row index)) point = true)

private theorem describes_valid {row : Fin 16 → K} {ket : Ket K 4} {shape : Fin 25}
    (hket : IsQuadraticKet 256 ket) (hshape : Describes row ket shape) : ValidShape row shape := by
  obtain ⟨scale, hscale, hscale8, halphabet, hraw⟩ := hshape
  constructor
  · intro point
    rw [hraw]
    exact halphabet point
  · intro point
    simpa only [hraw] using localTests_chart ket hket scale hscale hscale8 point

private theorem no_three_shapes {row : Fin 16 → K} (hzero : row 0 = 0) (hone : row 1 = 0)
    (htwo : row 2 = 1) {first second third : Fin 25} (hfirst : ValidShape row first)
    (hsecond : ValidShape row second) (hthird : ValidShape row third) :
    first = second ∨ first = third ∨ second = third := by
  have impossible {left middle right : Fin 25} (hleft : ValidShape row left) (hmiddle : ValidShape row middle)
      (hright : ValidShape row right) (hlo : left < middle) (hhi : middle < right) : False := by
    have hchoices (point : Fin 16) := choices_complete hzero hone htwo point
      (hleft.1 point) (hmiddle.1 point) (hright.1 point)
    have htests (point : Fin 16) : tripleTests left middle right row point = true := by
      simp [tripleTests, hleft.2 point, hmiddle.2 point, hright.2 point]
    obtain ⟨found, hfound, _⟩ := search_complete hchoices htests 15 (by decide)
    rw [search_empty hlo hhi] at hfound
    exact List.not_mem_nil hfound
  by_contra! hdistinct
  rcases lt_or_gt_of_ne hdistinct.1 with hfs | hsf <;>
    rcases lt_or_gt_of_ne hdistinct.2.1 with hft | htf <;>
    rcases lt_or_gt_of_ne hdistinct.2.2 with hst | hts
  · exact impossible hfirst hsecond hthird hfs hst
  · exact impossible hfirst hthird hsecond hft hts
  · exact (not_lt_of_ge (le_of_lt (lt_trans hfs hst))) htf
  · exact impossible hthird hfirst hsecond htf hfs
  · exact impossible hsecond hfirst hthird hsf hft
  · exact (not_lt_of_ge (le_of_lt (lt_trans hts hsf))) hft
  · exact impossible hsecond hthird hfirst hst htf
  · exact impossible hthird hsecond hfirst hts hsf

private theorem lead_ne_zero {left right : Ket K 4} (point : Bits 4) (hleft : left point ≠ 0)
    (hright : right ≠ 0) (hminors : MinorsZero left right) : right point ≠ 0 := by
  intro hzero
  apply hright
  funext coord
  have hprod := hminors point coord
  rw [hzero, mul_zero] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left hleft

private theorem normalized_eq {left right : Ket K 4} (hleft : projected left 2 ≠ 0)
    (hright : projected right 2 ≠ 0) (hminors : MinorsZero (quotientKet 256 left) (quotientKet 256 right)) :
    normalized left = normalized right := by
  have heq := (normalize_projective_representatives _ _ (basis 2) hleft hright).mp hminors
  funext point
  exact congrFun heq (basis point)

theorem O2.four_qubit_projective_bucket_two (u v w : Ket (ZMod 65537) 4) (hu : IsQuadraticKet (256 : ZMod 65537) u) (hv : IsQuadraticKet (256 : ZMod 65537) v) (hw : IsQuadraticKet (256 : ZMod 65537) w) (lead : Bits 4) (hlead : quotientKet 256 u lead ≠ 0) (hmin : ∀ x, bitIndex x < bitIndex lead → quotientKet 256 u x = 0) (hindex : bitIndex lead = 2) (huv : MinorsZero (quotientKet 256 u) (quotientKet 256 v)) (huw : MinorsZero (quotientKet 256 u) (quotientKet 256 w)) :
    MinorsZero u v ∨ MinorsZero u w ∨ MinorsZero v w := by
  have hbasis : basis 2 = lead := by
    obtain ⟨point, hpoint⟩ := basis_surjective lead
    have htwo : point = 2 := Fin.ext ((basis_index point).symm.trans (hpoint ▸ hindex))
    exact htwo ▸ hpoint
  have hpu : projected u 2 ≠ 0 := by simpa only [projected, hbasis] using hlead
  have hpv : projected v 2 ≠ 0 := lead_ne_zero (basis 2) hpu (four_qubit_quotient_nonzero v hv) huv
  have hpw : projected w 2 ≠ 0 := lead_ne_zero (basis 2) hpu (four_qubit_quotient_nonzero w hw) huw
  obtain ⟨first, hfirst⟩ := describes_normalized u hu hpu
  obtain ⟨second, hsecond⟩ := describes_normalized v hv hpv
  obtain ⟨third, hthird⟩ := describes_normalized w hw hpw
  rw [← normalized_eq hpu hpv huv] at hsecond
  rw [← normalized_eq hpu hpw huw] at hthird
  have hsmall (point : Fin 16) (hpoint : point.val < 2) : normalized u point = 0 := by
    have hquot := hmin (basis point) (by rwa [basis_index, hindex])
    simp [normalized, projected, hquot]
  have htwo : normalized u 2 = 1 := inv_mul_cancel₀ hpu
  rcases no_three_shapes (hsmall 0 (by decide)) (hsmall 1 (by decide)) htwo
      (describes_valid hu hfirst) (describes_valid hv hsecond) (describes_valid hw hthird) with
    rfl | rfl | rfl
  · exact Or.inl (describes_same_ray hfirst hsecond)
  · exact Or.inr (Or.inl (describes_same_ray hfirst hthird))
  · exact Or.inr (Or.inr (describes_same_ray hsecond hthird))
