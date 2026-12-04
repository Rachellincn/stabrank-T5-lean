import LeanWorkspace.Proofs.O2M2.Defs
import LeanWorkspace.Proofs.O2M2.ChartLow
import LeanWorkspace.Proofs.O2M2.ChartOdd
import LeanWorkspace.Proofs.O2M2.ChartFour
import LeanWorkspace.Proofs.O2M2.PolarSymmetry
import LeanWorkspace.Proofs.O2M2.ChartFixes

open O2 Matrix
open scoped BigOperators

open O2M2

theorem O2M2.every_five_qubit_stabilizer_has_good_pauli (s : O2.Ket ℂ 5) (hs : O2.IsStab s) :
    ∃ (p : O2.Bits 5 × O2.Bits 5) (phase : ZMod 4), branchWeights p ∧ O2.pauli p.1 p.2 phase s = s := by
  obtain ⟨scale, gaussian, _, hgaussian, hscale⟩ := O2.stab_has_quadratic_normal_form s hs
  have himag : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  have hcomplex : O2.IsQuadraticKet Complex.I (fun point => (gaussian point : ℂ)) := by
    rw [← himag]
    exact (O2.ring_map_chart_and_parity_quotient GaussianInt.toComplex
      (⟨0, 1⟩ : GaussianInt)).1 gaussian hgaussian
  obtain ⟨dim, pivot, base, dirs, chartPhase, quad, hdim, hpivot, hbase, hdirs, hchart⟩ :=
    hcomplex
  obtain ⟨polar, hpolar, hsymm⟩ := O2M2.symmetric_polarization chartPhase quad
  have hlabel : ∃ (delta : O2.Bits dim) (mask : O2.Bits 5),
      (∀ j, dotProduct mask (dirs j) = polar delta j) ∧
        branchWeights (∑ j, delta j • dirs j, mask) := by
    obtain hlow | hodd | hfour : dim ≤ 2 ∨ (dim = 3 ∨ dim = 5) ∨ dim = 4 := by omega
    · exact O2M2.good_pauli_label_support_low dim hlow pivot dirs hpivot hdirs polar hsymm
    · exact O2M2.good_pauli_label_support_odd dim hodd pivot dirs hpivot hdirs polar hsymm
    · exact O2M2.good_pauli_label_support_four dim hfour pivot dirs hpivot hdirs polar hsymm
  obtain ⟨delta, mask, hmask, hweights⟩ := hlabel
  obtain ⟨angle, hfix⟩ := O2M2.quadratic_chart_pauli_lift pivot base dirs chartPhase quad
    hbase hdirs polar hpolar delta mask hmask
  refine ⟨(∑ j, delta j • dirs j, mask), angle, hweights, ?_⟩
  rw [hscale, hchart]
  funext point
  have hpoint := congrFun hfix point
  simp only [O2.pauli, Pi.smul_apply, smul_eq_mul] at hpoint ⊢
  rw [mul_left_comm, hpoint]
