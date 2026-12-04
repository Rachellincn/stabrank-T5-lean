import Mathlib

namespace O2

open Matrix
open scoped BigOperators

/-- Binary vectors label the computational basis and form the Pauli shift and mask spaces. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- Computational basis amplitudes of an n-qubit ket over R. -/
abbrev Ket (R : Type*) (n : ℕ) := Bits n → R

/-- Action of the Pauli group element i^phase Z^mask X^shift on computational basis amplitudes. -/
def pauli {n : ℕ} (shift mask : Bits n) (phase : ZMod 4) (s : Ket ℂ n) : Ket ℂ n :=
  fun x => Complex.I ^ phase.val * (-1 : ℂ) ^ (dotProduct mask x).val * s (x + shift)

/-- Nonzero stabilizer vector, up to arbitrary nonzero scalar. An n-dimensional binary subspace of projective Pauli labels has one unique fixing phase per label. The fixing lifts form a subgroup of order 2^n since Pauli labels add under products and a nontrivial scalar cannot fix a nonzero ket. Conversely a Pauli stabilizer subgroup of that order projects injectively to such a subspace. -/
def IsStab {n : ℕ} (s : Ket ℂ n) : Prop :=
  s ≠ 0 ∧ ∃ labels : Submodule (ZMod 2) (Bits n × Bits n),
    Module.finrank (ZMod 2) labels = n ∧
      ∀ pair ∈ labels, ∃ phase : ZMod 4, pauli pair.1 pair.2 phase s = s

/-- A span witness using k stabilizer vectors with arbitrary complex coefficients. -/
def StabCover {n : ℕ} (s : Ket ℂ n) (k : ℕ) : Prop :=
  ∃ atoms : Fin k → Ket ℂ n, (∀ j, IsStab (atoms j)) ∧
    s ∈ Submodule.span ℂ (Set.range atoms)

/-- Exact stabilizer rank, the smallest size of a complex stabilizer span witness. Computational basis vectors furnish finite witnesses. -/
noncomputable def stabRank {n : ℕ} (s : Ket ℂ n) : ℕ := sInf {k | StabCover s k}

/-- The positive-real one-qubit normalization constant 1/√2. -/
noncomputable def invSqrtTwo : ℝ := (Real.sqrt 2)⁻¹

/-- The phase exp(iπ/4) = (1+i)/√2. -/
noncomputable def omega : ℂ := (invSqrtTwo : ℂ) * (1 + Complex.I)

/-- The Hamming weight of a computational basis bit string. -/
def weight {n : ℕ} (x : Bits n) : ℕ := ∑ j, (x j).val

/-- The natural number represented by a little-endian binary basis index. -/
def bitIndex {n : ℕ} (x : Bits n) : ℕ := ∑ j, 2 ^ j.val * (x j).val

/-- The normalized tensor power of (|0⟩ + exp(iπ/4)|1⟩)/√2. -/
noncomputable def magic (n : ℕ) : Ket ℂ n :=
  fun x => (invSqrtTwo : ℂ)^n * omega ^ weight x

/-- A Z/4-valued quadratic phase with linear terms and twice the binary cross terms. -/
def quadraticPhase {d : ℕ} (phase : Fin d → ZMod 4)
    (quad : Fin d → Fin d → ZMod 2) (t : Bits d) : ZMod 4 :=
  (∑ j, phase j * (t j).val) +
    2 * ∑ j : Fin d, ∑ k : Fin d,
      if j < k then ((quad j k).val * (t j).val * (t k).val : ℕ) else 0

/-- Affine-support quadratic-phase ket. The pivot entries supply the affine coordinates and the base point has all pivot entries zero. The basis columns restrict to the identity at the pivots. -/
def quadraticKet {R : Type*} [Semiring R] {n d : ℕ} (imag : R)
    (pivot : Fin d → Fin n) (base : Bits n) (dirs : Fin d → Bits n)
    (phase : Fin d → ZMod 4) (quad : Fin d → Fin d → ZMod 2) : Ket R n :=
  fun x =>
    let t : Bits d := fun j => x (pivot j)
    if x = base + ∑ j, t j • dirs j then imag ^ (quadraticPhase phase quad t).val else 0

/-- An affine-support quadratic-phase representative in systematic coordinates. Strictly increasing pivots choose the order of the coordinates. -/
def IsQuadraticKet {R : Type*} [Semiring R] {n : ℕ} (imag : R) (s : Ket R n) : Prop :=
  ∃ (d : ℕ) (pivot : Fin d → Fin n) (base : Bits n) (dirs : Fin d → Bits n)
    (phase : Fin d → ZMod 4) (quad : Fin d → Fin d → ZMod 2),
      d ≤ n ∧ StrictMono pivot ∧ (∀ j, base (pivot j) = 0) ∧
      (∀ j k, dirs j (pivot k) = if j = k then 1 else 0) ∧
      s = quadraticKet imag pivot base dirs phase quad

/-- Even or odd weight part of the unnormalized magic ket after removing the common omega factor on odd weights. -/
def parityKet {R : Type*} [Semiring R] {n : ℕ} (imag : R) (parity : Fin 2) : Ket R n :=
  fun x => if weight x % 2 = parity.val then imag ^ (weight x / 2) else 0

/-- Linear representative of the quotient by the span of the even and odd kets. The representative has zero amplitudes at the zero string and the weight-one string with bit zero set. -/
def quotientKet {R : Type*} [Ring R] {n : ℕ} (imag : R) : Ket R (n+1) →ₗ[R] Ket R (n+1) :=
  LinearMap.id - (LinearMap.proj (0 : Bits (n+1))).smulRight (parityKet imag 0) -
    (LinearMap.proj (Pi.single (0 : Fin (n+1)) 1 : Bits (n+1))).smulRight (parityKet imag 1)

/-- Vanishing of the two-column minors. For two nonzero kets over a field this is equality of projective rays. -/
def MinorsZero {R : Type*} [CommSemiring R] {n : ℕ} (s t : Ket R n) : Prop :=
  ∀ x y, s x * t y = s y * t x

end O2
