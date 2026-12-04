import LeanWorkspace.Proofs.O2.Defs

open Matrix
open scoped BigOperators

namespace O2

/-- BinaryChart: Every binary subspace has a basis systematic on a subset of the ambient coordinates. -/
def BinaryChart_stmt : Prop :=
  ∀ {n : ℕ} (D : Submodule (ZMod 2) (Bits n)), ∃ (d : ℕ) (pivot : Fin d → Fin n) (dirs : Fin d → Bits n),
  d ≤ n ∧ StrictMono pivot ∧ (∀ j, dirs j ∈ D) ∧
  (∀ j k, dirs j (pivot k) = if j = k then 1 else 0) ∧
  ∀ x ∈ D, x = ∑ j, x (pivot j) • dirs j

/-- PauliDimensions: The translation image and zero-translation masks have complementary dimensions. The annihilator of those masks has the same dimension as the translation image. -/
def PauliDimensions_stmt : Prop :=
  ∀ {n : ℕ} (labels : Submodule (ZMod 2) (Bits n × Bits n)) (hdim : Module.finrank (ZMod 2) labels = n), let shifts := labels.map (LinearMap.fst (ZMod 2) (Bits n) (Bits n))
let masks := labels.comap (LinearMap.inr (ZMod 2) (Bits n) (Bits n))
let orth := (masks.map (dotProductEquiv (ZMod 2) (Fin n)).toLinearMap).dualCoannihilator
Module.finrank (ZMod 2) shifts + Module.finrank (ZMod 2) masks = n ∧
Module.finrank (ZMod 2) orth = Module.finrank (ZMod 2) shifts

/-- PauliSupport: The support of a nonzero fixed ket is a coset of the translation image. -/
def PauliSupport_stmt : Prop :=
  ∀ {n : ℕ} (s : Ket ℂ n) (labels : Submodule (ZMod 2) (Bits n × Bits n)) (hdim : Module.finrank (ZMod 2) labels = n) (hfix : ∀ pair ∈ labels, ∃ phase : ZMod 4, pauli pair.1 pair.2 phase s = s) (base : Bits n) (hbase : s base ≠ 0), ∀ x : Bits n, s x ≠ 0 ↔ x + base ∈ labels.map (LinearMap.fst (ZMod 2) (Bits n) (Bits n))

/-- PhaseIncrement: Adding the next bit in increasing order adds its linear term and the cross terms with earlier active bits. -/
def PhaseIncrement_stmt : Prop :=
  ∀ {d : ℕ} (phase : Fin d → ZMod 4) (masks : Fin d → Bits d) (x : Bits d) (j : Fin d) (hzero : ∀ k, j ≤ k → x k = 0), let quad : Fin d → Fin d → ZMod 2 := fun row col => masks col row
quadraticPhase phase quad (x + Pi.single j 1) =
  quadraticPhase phase quad x + phase j + 2 * (dotProduct (masks j) x).val

/-- PhaseSweep: The Pauli translation recurrences produce a quadratic phase by activating bits in increasing order. -/
def PhaseSweep_stmt : Prop :=
  ∀ {d : ℕ} (f : Bits d → ℂ) (phase : Fin d → ZMod 4) (masks : Fin d → Bits d) (hstep : ∀ (x : Bits d) (j : Fin d), x j = 0 → f (x + Pi.single j 1) = Complex.I ^ (phase j + 2 * (dotProduct (masks j) x).val).val * f x), ∀ x, f x = Complex.I ^ (quadraticPhase phase (fun row col => masks col row) x).val * f 0

/-- PhasePolar: Polarizing the Z/4 phase yields twice a bilinear form over Z/2. -/
def PhasePolar_stmt : Prop :=
  ∀ {d : ℕ} (phase : Fin d → ZMod 4) (quad : Fin d → Fin d → ZMod 2), ∃ B : Bits d →ₗ[ZMod 2] Bits d, ∀ x y : Bits d,
  quadraticPhase phase quad (x + y) = quadraticPhase phase quad x +
    quadraticPhase phase quad y + 2 * (dotProduct (B y) x).val

/-- StabNormal: Every Pauli stabilizer ray admits a Gaussian-integer affine-quadratic representative. -/
def StabNormal_stmt : Prop :=
  ∀ {n : ℕ} (s : Ket ℂ n) (hs : IsStab s), ∃ (scale : ℂ) (g : Ket GaussianInt n), scale ≠ 0 ∧
  IsQuadraticKet (⟨0, 1⟩ : GaussianInt) g ∧ s = scale • (fun x => (g x : ℂ))

/-- PolarLabels: Every bilinear polarization on the chart coordinates admits a full-dimensional space of ambient Pauli labels realizing its masks. -/
def PolarLabels_stmt : Prop :=
  ∀ {n d : ℕ} (pivot : Fin d → Fin n) (dirs : Fin d → Bits n) (hpivot : StrictMono pivot) (hidentity : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0) (B : Bits d →ₗ[ZMod 2] Bits d), ∃ labels : Submodule (ZMod 2) (Bits n × Bits n),
  Module.finrank (ZMod 2) labels = n ∧
  ∀ pair ∈ labels, ∃ y : Bits d,
    pair.1 = (∑ j, y j • dirs j) ∧
    ∀ t : Bits d, dotProduct pair.2 (∑ j, t j • dirs j) = dotProduct (B y) t

/-- NormalStab: Every affine-quadratic representative is stabilized by an n-dimensional space of Pauli labels. -/
def NormalStab_stmt : Prop :=
  ∀ {n : ℕ} (s : Ket ℂ n) (hs : IsQuadraticKet Complex.I s), IsStab s

/-- MagicParities: Splitting Hamming weight by parity gives the even and odd components of the normalized T power. -/
def MagicParities_stmt : Prop :=
  ∀ (n : ℕ), invSqrtTwo ≠ 0 ∧ omega ^ 2 = Complex.I ∧
  magic n = (invSqrtTwo : ℂ)^n • (parityKet Complex.I 0 + omega • parityKet Complex.I 1)

/-- ParityQuotient: The parity vectors are independent and the quotient representative map kills both. -/
def ParityQuotient_stmt : Prop :=
  ∀ {R : Type} [Field R] (imag : R) (n : ℕ), LinearIndependent R (![parityKet imag 0, parityKet imag 1] : Fin 2 → Ket R (n+1)) ∧
  quotientKet imag (parityKet imag 0 : Ket R (n+1)) = 0 ∧
  quotientKet imag (parityKet imag 1 : Ket R (n+1)) = 0

/-- RationalSelectors: The independent real numbers 1 and 1/√2 admit rational-linear coordinate selectors on ℝ. -/
def RationalSelectors_stmt : Prop :=
  ∃ even odd : ℝ →ₗ[ℚ] ℚ,
  even 1 = 1 ∧ even invSqrtTwo = 0 ∧ odd 1 = 0 ∧ odd invSqrtTwo = 1

/-- GaussianSelector: A rational-linear real coordinate selector, applied to both complex coordinates, commutes with Gaussian-integer multiplication. -/
def GaussianSelector_stmt : Prop :=
  ∀ (f : ℝ →ₗ[ℚ] ℚ) (c : ℂ) (z : GaussianInt), let lift : ℂ → ℂ := fun w => ⟨(f w.re : ℝ), (f w.im : ℝ)⟩
lift (c * (z : ℂ)) = lift c * (z : ℂ)

/-- MagicPlane: A complex span of Gaussian columns that contains the T power contains both parity vectors. -/
def MagicPlane_stmt : Prop :=
  ∀ {n k : ℕ} (g : Fin k → Ket GaussianInt n) (hspan : magic n ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ)))), parityKet Complex.I 0 ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ))) ∧
parityKet Complex.I 1 ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ)))

/-- CoverPlane: A Pauli cover of size k produces k Gaussian chart representatives covering the even and odd vectors over ℂ. -/
def CoverPlane_stmt : Prop :=
  ∀ {n k : ℕ} (hcover : StabCover (magic n) k), ∃ g : Fin k → Ket GaussianInt n,
  (∀ j, IsQuadraticKet (⟨0, 1⟩ : GaussianInt) (g j)) ∧
  parityKet Complex.I 0 ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ))) ∧
  parityKet Complex.I 1 ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ)))

/-- FiniteImag: Reduction at the prime 65537 sends the Gaussian imaginary unit to 256. -/
def FiniteImag_stmt : Prop :=
  Nat.Prime 65537 ∧ ∃ ρ : GaussianInt →+* ZMod 65537, ρ ⟨0, 1⟩ = 256

/-- MapChartQuotient: Ring maps commute with chart evaluation and with removing the two parity coordinates. -/
def MapChartQuotient_stmt : Prop :=
  ∀ {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (imag : R), (∀ {n : ℕ} (u : Ket R n), IsQuadraticKet imag u → IsQuadraticKet (ρ imag) (fun x => ρ (u x))) ∧
(∀ {n : ℕ} (u : Ket R (n+1)) (x : Bits (n+1)),
  ρ (quotientKet imag u x) = quotientKet (ρ imag) (fun y => ρ (u y)) x)

/-- MinorAlphabet: The Gaussian phase alphabet is closed under multiplication and reduction is injective on it. -/
def MinorAlphabet_stmt : Prop :=
  ∀ (ρ : GaussianInt →+* ZMod 65537) (hρ : ρ ⟨0, 1⟩ = 256) (left right other last : GaussianInt) (hleft : left ∈ insert 0 (Set.range (fun e : Fin 4 => (⟨0, 1⟩ : GaussianInt)^e.val))) (hright : right ∈ insert 0 (Set.range (fun e : Fin 4 => (⟨0, 1⟩ : GaussianInt)^e.val))) (hother : other ∈ insert 0 (Set.range (fun e : Fin 4 => (⟨0, 1⟩ : GaussianInt)^e.val))) (hlast : last ∈ insert 0 (Set.range (fun e : Fin 4 => (⟨0, 1⟩ : GaussianInt)^e.val))), ρ left * ρ right = ρ other * ρ last → left * right = other * last

/-- QuotientTransfer: Zero projected columns and zero projected minors descend modulo 65537. Zero minors of the original reduced chart columns lift back to ℂ. -/
def QuotientTransfer_stmt : Prop :=
  ∀ {n : ℕ} (ρ : GaussianInt →+* ZMod 65537) (hρ : ρ ⟨0, 1⟩ = 256) (u v : Ket GaussianInt (n+1)) (hu : IsQuadraticKet (⟨0, 1⟩ : GaussianInt) u) (hv : IsQuadraticKet (⟨0, 1⟩ : GaussianInt) v), let uc : Ket ℂ (n+1) := fun x => (u x : ℂ)
let vc : Ket ℂ (n+1) := fun x => (v x : ℂ)
let uf : Ket (ZMod 65537) (n+1) := fun x => ρ (u x)
let vf : Ket (ZMod 65537) (n+1) := fun x => ρ (v x)
(quotientKet Complex.I uc = 0 → quotientKet 256 uf = 0) ∧
(MinorsZero (quotientKet Complex.I uc) (quotientKet Complex.I vc) →
  MinorsZero (quotientKet 256 uf) (quotientKet 256 vf)) ∧
(MinorsZero uf vf → MinorsZero uc vc)

/-- CoverDimension: Projecting a cover that contains a two-plane in the kernel loses at least two dimensions. -/
def CoverDimension_stmt : Prop :=
  ∀ {F M N : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] {k : ℕ} (atoms : Fin k → M) (plane : Fin 2 → M) (Q : M →ₗ[F] N) (hind : LinearIndependent F plane) (hplane : ∀ j, plane j ∈ Submodule.span F (Set.range atoms)) (hker : ∀ j, Q (plane j) = 0), 2 + Module.finrank F (Submodule.span F (Set.range (fun j => Q (atoms j)))) ≤ k

/-- MinorSpan: Vanishing two-column minors against a nonzero vector characterize its one-dimensional span. -/
def MinorSpan_stmt : Prop :=
  ∀ {F : Type} [Field F] {n : ℕ} (u v : Ket F n) (hv : v ≠ 0), MinorsZero u v ↔ ∃ c : F, u = c • v

/-- SmallQuotient: A two-column parity cover projects to zero, and a three-column parity cover projects into one line. -/
def SmallQuotient_stmt : Prop :=
  ∀ {F : Type} [Field F] {n k : ℕ} (imag : F) (atoms : Fin k → Ket F (n+1)) (he : parityKet imag 0 ∈ Submodule.span F (Set.range atoms)) (ho : parityKet imag 1 ∈ Submodule.span F (Set.range atoms)), 2 ≤ k ∧
(k ≤ 2 → ∀ j, quotientKet imag (atoms j) = 0) ∧
(k ≤ 3 → ∀ j l, MinorsZero (quotientKet imag (atoms j)) (quotientKet imag (atoms l)))

/-- SortedRuns: If a key-sorted list of distinct rows has no constant-key window of length three, each key has at most two distinct payloads. -/
def SortedRuns_stmt : Prop :=
  ∀ (rows : List (ℕ × ℕ)) (hsort : rows.Pairwise (fun prev next => prev.1 ≤ next.1)) (hnodup : rows.Nodup) (hwindow : ∀ (index key : ℕ), (rows[index]?).map Prod.fst = some key → (rows[index+1]?).map Prod.fst = some key → (rows[index+2]?).map Prod.fst ≠ some key) (key first second third : ℕ) (hfirst : (key, first) ∈ rows) (hsecond : (key, second) ∈ rows) (hthird : (key, third) ∈ rows), first = second ∨ first = third ∨ second = third

/-- NormalizeRays: Two nonzero kets with a common nonzero coordinate are projectively equal exactly when their unit-pivot representatives agree. -/
def NormalizeRays_stmt : Prop :=
  ∀ {F : Type} [Field F] {n : ℕ} (u v : Ket F n) (lead : Bits n) (hu : u lead ≠ 0) (hv : v lead ≠ 0), MinorsZero u v ↔ (u lead)⁻¹ • u = (v lead)⁻¹ • v

/-- Nonzero3: No three-qubit affine-quadratic representative lies in the reduced parity plane. -/
def Nonzero3_stmt : Prop :=
  ∀ (u : Ket (ZMod 65537) 3) (hu : IsQuadraticKet (256 : ZMod 65537) u), quotientKet 256 u ≠ 0

/-- Nonzero4: No four-qubit affine-quadratic representative lies in the reduced parity plane. -/
def Nonzero4_stmt : Prop :=
  ∀ (u : Ket (ZMod 65537) 4) (hu : IsQuadraticKet (256 : ZMod 65537) u), quotientKet 256 u ≠ 0

/-- Bucket2: A projected line whose first nonzero entry has basis index 2 comes from at most two distinct raw rays. -/
def Bucket2_stmt : Prop :=
  ∀ (u v w : Ket (ZMod 65537) 4) (hu : IsQuadraticKet (256 : ZMod 65537) u) (hv : IsQuadraticKet (256 : ZMod 65537) v) (hw : IsQuadraticKet (256 : ZMod 65537) w) (lead : Bits 4) (hlead : quotientKet 256 u lead ≠ 0) (hmin : ∀ x, bitIndex x < bitIndex lead → quotientKet 256 u x = 0) (hindex : bitIndex lead = 2) (huv : MinorsZero (quotientKet 256 u) (quotientKet 256 v)) (huw : MinorsZero (quotientKet 256 u) (quotientKet 256 w)), MinorsZero u v ∨ MinorsZero u w ∨ MinorsZero v w

/-- Bucket3to15: A projected line whose first nonzero entry has basis index in 3 through 15 comes from at most two distinct raw rays. -/
def Bucket3to15_stmt : Prop :=
  ∀ (u v w : Ket (ZMod 65537) 4) (hu : IsQuadraticKet (256 : ZMod 65537) u) (hv : IsQuadraticKet (256 : ZMod 65537) v) (hw : IsQuadraticKet (256 : ZMod 65537) w) (lead : Bits 4) (hlead : quotientKet 256 u lead ≠ 0) (hmin : ∀ x, bitIndex x < bitIndex lead → quotientKet 256 u x = 0) (hindex : 3 ≤ bitIndex lead ∧ bitIndex lead < 16) (huv : MinorsZero (quotientKet 256 u) (quotientKet 256 v)) (huw : MinorsZero (quotientKet 256 u) (quotientKet 256 w)), MinorsZero u v ∨ MinorsZero u w ∨ MinorsZero v w

/-- Collision4: Each nonzero four-qubit quotient line has at most two distinct preimage stabilizer rays. -/
def Collision4_stmt : Prop :=
  ∀ (u v w : Ket (ZMod 65537) 4) (hu : IsQuadraticKet (256 : ZMod 65537) u) (hv : IsQuadraticKet (256 : ZMod 65537) v) (hw : IsQuadraticKet (256 : ZMod 65537) w) (huv : MinorsZero (quotientKet 256 u) (quotientKet 256 v)) (huw : MinorsZero (quotientKet 256 u) (quotientKet 256 w)), MinorsZero u v ∨ MinorsZero u w ∨ MinorsZero v w

/-- Lower3: The three-qubit T power cannot be covered by fewer than three Pauli stabilizer vectors. -/
def Lower3_stmt : Prop :=
  ∀ (k : ℕ) (hk : k < 3), ¬ StabCover (magic 3) k

/-- Lower4: The four-qubit T power cannot be covered by fewer than four Pauli stabilizer vectors. -/
def Lower4_stmt : Prop :=
  ∀ (k : ℕ) (hk : k < 4), ¬ StabCover (magic 4) k

/-- Upper3: Three explicit affine-quadratic kets cover the three-qubit T power. -/
def Upper3_stmt : Prop :=
  StabCover (magic 3) 3

/-- Upper4: The products of the two parity states on each two-qubit block give a four-atom Pauli cover. -/
def Upper4_stmt : Prop :=
  StabCover (magic 4) 4

/-- RankAtMinimum: A cover of size k and exclusion of all smaller sizes establish exact rank k. -/
def RankAtMinimum_stmt : Prop :=
  ∀ {n k : ℕ} (s : Ket ℂ n) (hupper : StabCover s k) (hlower : ∀ j < k, ¬ StabCover s j), stabRank s = k

/-- Milestone: In the Pauli-group definition the normalized T tensor powers on three and four qubits have stabilizer ranks 3 and 4, respectively. -/
def Milestone_stmt : Prop :=
  stabRank (magic 3) = 3 ∧ stabRank (magic 4) = 4

end O2
