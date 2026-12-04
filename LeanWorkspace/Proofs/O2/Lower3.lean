import LeanWorkspace.Proofs.O2.Defs
import LeanWorkspace.Proofs.O2.CoverPlane
import LeanWorkspace.Proofs.O2.SmallQuotient
import LeanWorkspace.Proofs.O2.FiniteImag
import LeanWorkspace.Proofs.O2.MapChartQuotient
import LeanWorkspace.Proofs.O2.QuotientTransfer
import LeanWorkspace.Proofs.O2.Nonzero3

open Matrix
open scoped BigOperators

open O2

theorem O2.three_qubit_no_small_pauli_cover (k : ℕ) (hk : k < 3) :
    ¬ StabCover (magic 3) k := by
  intro hcover
  obtain ⟨atoms, hquadratic, heven, hodd⟩ := pauli_cover_gives_gaussian_plane_cover hcover
  have ⟨hsize, hzero, _⟩ := small_parity_cover_has_small_quotient (n := 2) Complex.I
    (fun index coord => (atoms index coord : ℂ)) heven hodd
  let index : Fin k := ⟨0, by omega⟩
  have hcomplexZero := hzero (by omega) index
  obtain ⟨_, ρ, hρ⟩ := fermat_prime_gaussian_reduction
  have hfiniteQuadratic : IsQuadraticKet (256 : ZMod 65537) (fun coord => ρ (atoms index coord)) := by
    simpa only [hρ] using
      (ring_map_chart_and_parity_quotient ρ (⟨0, 1⟩ : GaussianInt)).1 (atoms index) (hquadratic index)
  have hfiniteZero := (transfer_projective_obstructions (n := 2) ρ hρ
    (atoms index) (atoms index) (hquadratic index) (hquadratic index)).1 hcomplexZero
  exact three_qubit_quotient_nonzero _ hfiniteQuadratic hfiniteZero
