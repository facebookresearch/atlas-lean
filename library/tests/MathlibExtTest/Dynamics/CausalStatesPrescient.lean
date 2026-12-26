/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.CausalStatesPrescient

/-!
# Information retained by causal states

`MathlibExtTest.Dynamics.CausalStatesPrescient.future_adds_no_information` derives the
mutual-information chain-rule consequence of prescience for arbitrary finite windows:
adding the future block to the causal state gives no further information about the past block.

## References

* C. R. Shalizi and J. P. Crutchfield, *Computational mechanics: Pattern and prediction,
  structure and simplicity*, arXiv:cond-mat/9907176v2 (2000), §V, p. 13, Theorem 1,
  eqs. (42)–(43), and Corollary 1, eq. (44) (finite-block conditional-independence
  consequence), https://arxiv.org/abs/cond-mat/9907176v2; journal edition *Journal of
  Statistical Physics* 104 (2001), no. 3–4, 817–879 (not read; unverified).
-/

@[expose] public section

namespace MathlibExtTest.Dynamics.CausalStatesPrescient

open MeasureTheory ProbabilityTheory InformationTheory
open MathlibExt.Dynamics.ComputationalMechanics

/-- `MathlibExtTest.Dynamics.CausalStatesPrescient.future_adds_no_information` combines
prescience with the mutual-information chain rule for a stationary finite-alphabet process,
a consistent predictive kernel, finitely many causal states, and a finite joint law with
measurable atoms matching the process law. -/
public theorem future_adds_no_information {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure (ℤ → S)) [IsProbabilityMeasure μ]
    (hstat : MeasurePreserving (fun x : ℤ → S => fun i => x (i + 1)) μ μ)
    (κ : Kernel (Past S) (Future S)) (hcons : PredictiveConsistent S μ κ)
    [Fintype (CausalStates S κ)] (L M : ℕ)
    (p : PMF ((Fin L → S) × (Fin M → S) × CausalStates S κ))
    (hmeas : ∀ (u : Fin L → S) (v : Fin M → S) (q : CausalStates S κ), MeasurableSet
      {x : ℤ → S | (∀ i : Fin L, x (-1 - (i.val : ℤ)) = u i) ∧
        (∀ j : Fin M, x (j.val : ℤ) = v j) ∧
        Quotient.mk (causalSetoid S κ) (fun e : {t : ℤ // t < 0} => x e.val) = q})
    (hp : ∀ (u : Fin L → S) (v : Fin M → S) (q : CausalStates S κ), p (u, v, q) = μ
      {x : ℤ → S | (∀ i : Fin L, x (-1 - (i.val : ℤ)) = u i) ∧
        (∀ j : Fin M, x (j.val : ℤ) = v j) ∧
        Quotient.mk (causalSetoid S κ) (fun e : {t : ℤ // t < 0} => x e.val) = q}) :
    finiteMutualInformation p = finiteMutualInformation (p.map fun t => (t.1, t.2.2))
    := by
  rw [finiteMutualInformation_chain_rule,
    WantedExt.Dynamics.CausalStatesPrescient.causalStates_prescient
      μ hstat κ hcons L M p hmeas hp, add_zero]

end MathlibExtTest.Dynamics.CausalStatesPrescient
