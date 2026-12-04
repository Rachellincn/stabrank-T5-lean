import LeanWorkspace.Proofs.O2M2.Root
import LeanWorkspace.Proofs.O2M2.Transport
import LeanWorkspace.Proofs.O2M2.BranchAtoms
import LeanWorkspace.Proofs.O2M2.QuotientDimension
import LeanWorkspace.Proofs.O2M2.SortedCertificate
import LeanWorkspace.Proofs.O2.CoverPlane
import LeanWorkspace.Proofs.O2.MapChartQuotient
import LeanWorkspace.Proofs.O2.FiniteImag

namespace O2M3

open O2 Matrix

/-- The coefficient field for reduction modulo the Gaussian prime with i ↦ 256. -/
abbrev F := O2M2.F

/-- The primality witness installs the field structure on the reduction ring. -/
instance : Fact (Nat.Prime 65537) := ⟨O2.fermat_prime_gaussian_reduction.1⟩

/-- Binary X shift and Z mask with the exponent of i in i^phase Z^mask X^shift. -/
abbrev SignedPauli (n : ℕ) := (Bits n × Bits n) × ZMod 4

/-- Exactly the signed Hermitian Pauli operators in the i^phase Z^mask X^shift convention. -/
def HermitianPauli {n : ℕ} (label : SignedPauli n) : Prop :=
  label.2.val % 2 = (dotProduct label.1.1 label.1.2).val

/-- A Pauli projection with coordinates on an affine slice: the pivot bit is offset + tail · x. -/
structure Cut (n : ℕ) where
  label : SignedPauli (n + 1)
  pivot : Fin (n + 1)
  tail : Bits n
  offset : ZMod 2
  deriving DecidableEq

/-- Apply I − P, then read its amplitudes on the specified affine slice. -/
def negativeBranch {R : Type} [CommRing R] {n : ℕ} (imag : R) (cut : Cut n) :
    Ket R (n + 1) →ₗ[R] Ket R n :=
  (LinearMap.pi fun x => LinearMap.proj (cut.pivot.insertNth (cut.offset + dotProduct cut.tail x) x)).comp
    (LinearMap.id - O2M2.pauliLinear imag cut.label.1 cut.label.2)

/-- The X weight, pure-Z weight, and sign exponent of the nine canonical Pauli representatives. -/
def badType (kind : Fin 9) : ℕ × ℕ × ZMod 4 :=
  ![(1,1,0), (1,3,0), (2,0,2), (2,1,0), (2,2,0), (2,3,0), (3,1,0), (4,0,2), (4,1,0)] kind

/-- A Hermitian Pauli of one of the excluded types. C′ swaps X and Y and changes the sign of Z. The sign in the ordinary X,Y,Z tensor convention is i^(phase + number of Y factors). -/
def BadPauli (label : SignedPauli 5) : Prop :=
  HermitianPauli label ∧ ∃ kind : Fin 9,
    weight label.1.1 = (badType kind).1 ∧
    weight (fun j => (1 - label.1.1 j) * label.1.2 j) = (badType kind).2.1 ∧
    ((badType kind).2.1 = 0 →
      label.2 + (weight (fun j => label.1.1 j * label.1.2 j) : ZMod 4) = (badType kind).2.2)

/-- The canonical signed Pauli with its X factors first, then Z factors. Its negative eigenspace is read at first bit zero. -/
def canonicalCut (kind : Fin 9) : Cut 4 :=
  let t := badType kind
  ⟨((fun j => if j.val < t.1 then 1 else 0,
     fun j => if t.1 ≤ j.val ∧ j.val < t.1 + t.2.1 then 1 else 0), t.2.2), 0, 0, 0⟩

/-- The set of standard affine-support quadratic-phase representatives over the coefficient field. -/
def quadraticRays (n : ℕ) : Set (Ket F n) := {u | IsQuadraticKet (256 : F) u}

/-- The columns lie in the span of at most k vectors from the given set. -/
def Covered {K : Type} [Field K] {n : ℕ} (pool : Set (Ket K n))
    (columns : Fin 2 → Ket K n) (k : ℕ) : Prop :=
  ∃ atoms : Finset (Ket K n), atoms.card ≤ k ∧ (↑atoms : Set (Ket K n)) ⊆ pool ∧
    ∀ b, columns b ∈ Submodule.span K (↑atoms : Set (Ket K n))

/-- The two columns obtained by applying the canonical negative Pauli projection and reading its slice. -/
def branchColumns {R : Type} [CommRing R] (imag : R) (kind : Fin 9) (b : Fin 2) : Ket R 4 :=
  negativeBranch imag (canonicalCut kind) (parityKet imag b)

/-- Qubit permutation followed by C′ = [[0,1],[i,0]] at the selected positions, over a ring with chosen i. -/
def clifford {R : Type} [CommRing R] {n : ℕ} (imag : R) (perm : Equiv.Perm (Fin n))
    (flips : Bits n) : Ket R n →ₗ[R] Ket R n :=
  LinearMap.pi fun point => imag ^ (∑ j, (flips j).val * (point j).val) •
    LinearMap.proj ((point + flips) ∘ perm.symm)

/-- Representatives of seven projective orbits, encoded by support and the two bit planes of its i exponents in little-endian computational order. -/
def anchor (kind : Fin 7) (x : Bits 5) : F :=
  let code : ℕ × ℕ × ℕ := ![(2147483648,0,0), (528384,0,0), (528384,524288,524288),
    (4294967295,2523490710,394165992), (4294967295,2523490710,2165774206),
    (4294967295,16776960,3900801512), (4294967295,2857719210,1115783490)] kind
  let index := bitIndex x
  if code.1.testBit index then
    (256 : F) ^ ((if code.2.1.testBit index then 1 else 0) + (if code.2.2.testBit index then 2 else 0) : ℕ)
  else 0

/-- The union of seven projective orbits under qubit permutations and local C′ gates. Nonzero scalar multiples represent the same ray. -/
def survivors : Set (Ket F 5) := {u | ∃ (kind : Fin 7) (perm : Equiv.Perm (Fin 5))
  (flips : Bits 5) (scale : F), scale ≠ 0 ∧ u = scale • clifford 256 perm flips (anchor kind)}

end O2M3
