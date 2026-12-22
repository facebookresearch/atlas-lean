/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Bridge

@[expose] public section

/-! # From the published triangular lower family to the lower half of JQ Theorem 1

JQ Theorem 3 (credited to Jin et al., the SPM/AP paper) states that the triangular instance of
Example 1, `{Tri(∞)} ∪ {Tri(vᵢ, qᵢ)}`, has `AP ≤ 1` and
`1 + ∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ) ≥ C* - ε`. That computation belongs to the SPM/AP lane and is
recorded here only as the `Prop` `JinTriangularLowerFamily`; it is **not** proved in this lane.

`jqTheorem1Lower_of_jinTriangularLowerFamily` is the proved bridge: that published family, with
the finite `Tri(∞)` approximation of `Bridge.lean`, gives `JQTheorem1Lower` for the Bayes
optimum. It is an implication, not a proof of the lower bound. -/

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- The statement of JQ Theorem 3 / Example 1 that the SPM/AP lane is to prove: for every
`ε > 0` a finite triangular family with the `Tri(∞)` buyer has `AP(p) ≤ 1` at every price and
`1 + ∑ᵢ vᵢ qᵢ ∏_{j<i}(1 - qⱼ) ≥ C* - ε`. -/
def JinTriangularLowerFamily : Prop :=
  ∀ ε > 0, ∃ (m : ℕ) (v q : Fin m → ℝ), (∀ i, 0 < v i) ∧ (∀ i, 0 < q i) ∧ (∀ i, q i < 1) ∧
    (∀ p, 0 ≤ p →
      apRevenueAt (Fin.cons triInf fun i => triLaw (v i) (q i) : Fin (m + 1) → Measure ℝ) p ≤ 1) ∧
    AnonymousPricingConstant.cStar - ε ≤
      1 + ∑ k, v k * q k * ∏ j ∈ Finset.univ.filter (· < k), (1 - q j)

/-- Proved bridge: the published triangular SPM lower family implies the OPT lower half. -/
theorem jqTheorem1Lower_of_jinTriangularLowerFamily (h : JinTriangularLowerFamily) :
    JQTheorem1Lower := by
  intro ε hε
  obtain ⟨m, v, q, hv, hq0, hq1, hAP, hsum⟩ := h (ε / 2) (by linarith)
  obtain ⟨hreg, M, hM, hrev⟩ := exists_candidate_tri_lower v q hv hq0 hq1 (ε := ε / 2)
    (by linarith)
  refine ⟨m + 1, _, hreg, 1, one_pos, hAP, M, hM, ?_⟩
  linarith

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
