/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticTumourControl
import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Transfer
import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Uniqueness

/-!
# Well-posedness of the tumour adjoint system

Under the model and cost hypotheses, for a strong state at an
admissible control the bounded coefficients
determine a backward Euler construction with a simultaneous weak limit.
The limit satisfies the adjoint equations and the required essential
bounds. The integrated difference estimate gives uniqueness of all
three fields up to null sets.
-/

open MeasureTheory Set

namespace WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- **Well-posedness of the tumour adjoint system.** Under `Model.Assumptions` and (C1)–(C3), for
every `ū ∈ U_ad` with strong solution `(μ̄, φ̄, σ̄)`, the adjoint system (5.4)–(5.8) has a solution
`(p, q, r)`, unique up to null sets of `Q`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 5.2. -/
public theorem exists_unique_adjointSolution (M : Model) (hM : M.Assumptions)
    (c : CostData) (hc : c.Assumptions M) (B : ControlBox) (hB : B.Assumptions M) (ū : Control)
    (hū : ū ∈ M.admissibleControls B) (μb φb σb : SpaceTime → ℝ)
    (hy : M.IsStateSolution ū μb φb σb) :
    (∃ p q r : SpaceTime → ℝ, M.IsAdjointSolution c ū μb φb σb p q r) ∧
      ∀ p q r p' q' r' : SpaceTime → ℝ, M.IsAdjointSolution c ū μb φb σb p q r →
        M.IsAdjointSolution c ū μb φb σb p' q' r' → p =ᵐ[volume.restrict M.Q] p' ∧
          q =ᵐ[volume.restrict M.Q] q' ∧ r =ᵐ[volume.restrict M.Q] r' := by
  -- Admissibility already includes the essential bound on the control.
  obtain ⟨D, hd⟩ :=
    Domains.Biology.CancerGenomics.ChemotacticAdjoint.exists_matches hM hc hū hy
  obtain ⟨_, _, w, hw⟩ :=
    Domains.Biology.CancerGenomics.ChemotacticAdjoint.exists_limits D hM.T_pos
  refine ⟨⟨_, _, _, hd.solution hM hw⟩, ?_⟩
  intro p q r p' q' r' h h'
  obtain ⟨v, hv, hp, hq, hr⟩ := hd.fields hM h
  obtain ⟨v', hv', hp', hq', hr'⟩ := hd.fields hM h'
  obtain ⟨h₁, h₂, h₃⟩ := hv.unique hv' hM.domain hM.T_pos
  rw [h₁] at hp
  rw [h₂] at hq
  rw [h₃] at hr
  rw [Model.Q, Domains.Biology.CancerGenomics.ChemotacticAdjoint.cylinder_volume]
  exact ⟨hp.symm.trans hp', hq.symm.trans hq', hr.symm.trans hr'⟩

end WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted
