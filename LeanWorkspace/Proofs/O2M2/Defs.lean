import LeanWorkspace.Proofs.O2.Milestone

namespace O2M2

open O2 Matrix

/-- The standard binary symplectic pairing of Pauli labels (X shift, Z mask). -/
def pairing {n : ℕ} (left right : Bits n × Bits n) : ZMod 2 :=
  dotProduct left.1 right.2 + dotProduct left.2 right.1

/-- The Pauli action i^phase Z^mask X^shift over a coefficient ring with chosen i. -/
def pauliLinear {R : Type} [CommRing R] {n : ℕ} (imag : R)
    (label : Bits n × Bits n) (phase : ZMod 4) : Ket R n →ₗ[R] Ket R n :=
  LinearMap.pi fun point =>
    (imag ^ phase.val * (-1 : R) ^ (dotProduct label.2 point).val) •
      LinearMap.proj (point + label.1)

/-- Coordinate changes on Pauli labels under a qubit permutation followed by local i-phase bit flips. The third output is the exponent of i, in Z^mask X^shift order. -/
def conjugated {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : Bits n)
    (label : Bits n × Bits n) (phase : ZMod 4) : (Bits n × Bits n) × ZMod 4 :=
  let shift := label.1 ∘ perm
  let mask := label.2 ∘ perm
  ((shift, mask + fun j => flips j * shift j),
    phase + 2 * (dotProduct mask flips).val - (∑ j, (flips j).val * (shift j).val : ℕ))

/-- Permute the qubits, then apply C' = [[0,1],[i,0]] on the selected qubits. -/
noncomputable def localClifford {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : Bits n) :
    Ket ℂ n →ₗ[ℂ] Ket ℂ n :=
  LinearMap.pi fun point =>
    Complex.I ^ (∑ j, (flips j).val * (point j).val) •
      LinearMap.proj ((point + flips) ∘ perm.symm)

/-- The four signed Hermitian Pauli representatives Z₀Z₁Z₂Z₃, X₀X₁Z₂Z₃, X₀X₁X₂X₃, and −X₀X₁X₂X₃. -/
def representative (kind : Fin 4) : (Bits 5 × Bits 5) × ZMod 4 :=
  ((fun j => if j.val < (![0, 2, 4, 4] : Fin 4 → ℕ) kind then 1 else 0,
    fun j => if (![0, 2, 4, 4] : Fin 4 → ℕ) kind ≤ j.val ∧ j.val < 4 then 1 else 0),
    if kind.val = 3 then 2 else 0)

/-- These Pauli labels have a weight-four Z mask, an X shift of weight two with two pure Z positions, or an X shift of weight four with no pure Z positions, respectively. X shifts include Y positions. -/
def branchWeights (label : Bits 5 × Bits 5) : Prop :=
  let shiftWeight := weight label.1
  let pureZ := weight (fun j => (1 - label.1 j) * label.2 j)
  (shiftWeight = 0 ∧ pureZ = 4) ∨ (shiftWeight = 2 ∧ pureZ = 2) ∨
    (shiftWeight = 4 ∧ pureZ = 0)

/-- Restrict a ket to the binary affine hyperplane x₀ = offset + tail·(x₁,…,xₙ). -/
def restrictPlane {R : Type} [Semiring R] {n : ℕ} (tail : Bits n) (offset : ZMod 2) :
    Ket R (n + 1) →ₗ[R] Ket R n :=
  LinearMap.pi fun point => LinearMap.proj (Fin.cons (offset + dotProduct tail point) point)

/-- The unnormalized negative Pauli branch I−P in four-qubit coordinates. For the Z check use its odd-parity hyperplane. For shifted checks use the first-qubit-zero representative of each two-element shift orbit. -/
def branch {R : Type} [CommRing R] (imag : R) (kind : Fin 4) : Ket R 5 →ₗ[R] Ket R 4 :=
  let rep := representative kind
  (restrictPlane (fun j : Fin 4 => if kind.val = 0 ∧ j.val < 3 then 1 else 0)
    (if kind.val = 0 then 1 else 0)).comp (LinearMap.id - pauliLinear imag rep.1 rep.2)

/-- The two even/odd magic-plane columns after negative Pauli projection and decoding. -/
def target {R : Type} [CommRing R] (imag : R) (kind : Fin 4) (parity : Fin 2) : Ket R 4 :=
  branch imag kind (parityKet imag parity)

/-- Little-endian decoding of a computational basis index. -/
def point {n : ℕ} (index : ℕ) : Bits n := fun j => if index.testBit j.val then 1 else 0

/-- Two row coordinates with a nonsingular 2×2 submatrix in each projected magic plane. -/
def pivotRows (kind : Fin 4) : Fin 2 → Bits 4 :=
  fun row => point ((![![0, 8], ![0, 2], ![0, 1], ![1, 3]] : Fin 4 → Fin 2 → ℕ) kind row)

/-- The quotient by a two-column span in pivot coordinates, multiplied by the pivot determinant to avoid division. -/
def quotientPair {R : Type} [CommRing R] {n : ℕ} (cols : Fin 2 → Ket R n)
    (rows : Fin 2 → Bits n) : Ket R n →ₗ[R] Ket R n :=
  let delta := cols 0 (rows 0) * cols 1 (rows 1) - cols 0 (rows 1) * cols 1 (rows 0)
  delta • LinearMap.id -
    (LinearMap.proj (rows 0)).smulRight (cols 1 (rows 1) • cols 0 - cols 0 (rows 1) • cols 1) -
    (LinearMap.proj (rows 1)).smulRight (cols 0 (rows 0) • cols 1 - cols 1 (rows 0) • cols 0)

/-- The denominator-free quotient by the projected magic plane. -/
abbrev branchQuotient {R : Type} [CommRing R] (imag : R) (kind : Fin 4) :=
  quotientPair (target imag kind) (pivotRows kind)

/-- Coefficient field at the Gaussian prime where i maps to 256. -/
abbrev F := ZMod 65537

/-- The projective chart of a nonzero ket whose first nonzero coordinate is scaled to one. The zero vector is represented by itself. -/
def projectiveNormalize (u : Ket F 4) : Ket F 4 :=
  match (List.finRange 16).find? (fun index => u (point index.val) != 0) with
  | none => 0
  | some index => (u (point index.val))⁻¹ • u

/-- Lossless base-65537 encoding of a field ket in computational basis order. -/
def radixKey (u : Ket F 4) : ℕ :=
  ∑ index : Fin 16, (u (point index.val)).val * 65537 ^ index.val

/-- A systematic affine chart for four-qubit stabilizer rays. Only the diagonal and upper triangle of the Z/4 phase polynomial are encoded. -/
def atlas4 : List (Ket F 4) :=
  (List.finRange 4).sublists.flatMap fun pivots =>
    let dim := pivots.length
    let pivot : Fin dim → Fin 4 := pivots.get
    let choices := (List.finRange 16).map (fun index => point (n := 4) index.val)
    let dirs := (List.finRange (16 ^ dim)).map fun code (j : Fin dim) =>
      point (n := 4) (code.val / 16 ^ j.val % 16)
    let dirs := dirs.filter fun dir => (List.finRange dim).all fun j =>
      (List.finRange dim).all fun k => dir j (pivot k) == (if j = k then 1 else 0)
    choices.flatMap fun base =>
      if pivots.all (fun j => base j == 0) then
        dirs.flatMap fun dir =>
          (List.finRange (4 ^ dim)).flatMap fun linear =>
            let phase : Fin dim → ZMod 4 := fun j => (linear.val / 4 ^ j.val % 4 : ℕ)
            (List.finRange (2 ^ (dim * (dim - 1) / 2))).map fun cross =>
              let quad : Fin dim → Fin dim → ZMod 2 := fun j k =>
                if cross.val.testBit (k.val * (k.val - 1) / 2 + j.val) then 1 else 0
              quadraticKet (256 : F) pivot base dir phase quad
      else []

end O2M2
