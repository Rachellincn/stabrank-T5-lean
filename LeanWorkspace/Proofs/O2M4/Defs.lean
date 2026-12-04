import LeanWorkspace.Proofs.O2M3.Root
import Mathlib.Logic.Equiv.Fin.Rotate

namespace O2M4

/-- The six unnormalized kets from Qassim–Pashayan–Gosset (Quantum 5, 606,
2021), equations (4)–(5), in computational-basis coordinates. The first three
are the phase GHZ ket |0⁶⟩ − i|1⁶⟩, the uniform even-parity ket, and that ket
with CZ on every pair of qubits. At even weight w the CZ sign is
(−1)^(w choose 2) = (−1)^(w/2). The last three are their SX translates on
qubit 0. The parameter imag represents i in the chosen coefficient ring. -/
def qpgAtoms {R : Type} [CommRing R] (imag : R) (j : Fin 6) (x : O2.Bits 6) : R :=
  let y := if j.val < 3 then x else x + Pi.single (0 : Fin 6) 1
  let w := O2.weight y
  let evenAtom :=
    match j.val % 3 with
    | 0 => if w = 0 then 1 else if w = 6 then -imag else 0
    | 1 => if w % 2 = 0 then 1 else 0
    | _ => if w % 2 = 0 then (-1 : R) ^ (w / 2) else 0
  if j.val < 3 then evenAtom else imag ^ (x 0).val * evenAtom

/-- Computational-basis postselection against ⟨0| on the last qubit.
The amplitude at x is the input amplitude at x with a zero bit appended. -/
def lastZero {n : ℕ} : O2.Ket ℂ (n + 1) →ₗ[ℂ] O2.Ket ℂ n :=
  LinearMap.pi fun x : O2.Bits n => LinearMap.proj (Fin.snoc x (0 : ZMod 2))

end O2M4
