/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ThreeRegimeDosing

/-!
# Regular interior dosing arcs under Michaelis–Menten saturation

Take the channel objective `a w + φ w / (1 + w)` of one treatment channel, with exposure weight
`a > 0`, switching potential `φ` and dose bound `m ≥ 0`. On an open time interval on which a dose
minimizes its channel objective on `[0, m]` at each time and lies in `(0, m)`, the switching
potential is negative, the dose is `-1 + √(-φ / a)`, the channel objective is stationary there
with positive second derivative, and the dose is continuous on the interval when the switching
potential is. `regular_interior_dosing_arcs` states this for the chemotherapy and immunotherapy
channels together.
-/

namespace WantedExt.Biology.RegularInteriorDosingWanted

open Domains.Biology.CancerGenomics.ThreeRegimeDosing

-- An interior minimizer of one channel objective: the switching potential is negative, and the
-- minimizer is the stationary point `-1 + √(-φ / a)`, where the second derivative is positive.
private theorem interior_channel {a φ m w : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hmin : IsMinOn (channelObjective a φ) (Set.Icc 0 m) w) (hw : w ∈ Set.Ioo 0 m) :
    φ < 0 ∧ w = -1 + Real.sqrt (-φ / a) ∧ HasDerivAt (channelObjective a φ) 0 w ∧
      0 < deriv (deriv (channelObjective a φ)) w := by
  have hf : channelObjective a φ = fun u ↦ a * u + φ * (u / (1 + u)) := by
    funext u
    rw [channelObjective, mul_div_assoc]
  rw [hf] at hmin ⊢
  have hw' : w = Real.saturatingArgmin a φ m :=
    (Real.isMinOn_saturating_iff ha hm (Set.Ioo_subset_Icc_self hw)).1 hmin
  -- A minimizer strictly inside `(0, m)` rules out the two boundary regimes.
  have h₂ : φ < -a := by
    by_contra h
    rw [Real.saturatingArgmin_of_neg_le (not_lt.1 h)] at hw'
    exact hw.1.ne' hw'
  have h₁ : -a * (1 + m) ^ 2 < φ := by
    by_contra h
    rw [Real.saturatingArgmin_of_le ha hm (not_lt.1 h)] at hw'
    exact hw.2.ne hw'
  obtain ⟨heq, -, hzero, hpos⟩ := Real.saturatingArgmin_interior ha hm h₁ h₂
  have h1w : 1 + w ≠ 0 := by linarith [hw.1]
  refine ⟨by linarith, hw'.trans heq, ?_, hpos w (by linarith [hw.1])⟩
  have h0 : a + φ / (1 + w) ^ 2 = 0 := by
    rw [← Real.deriv_saturating a φ h1w, hw']
    exact hzero
  have hd := Real.hasDerivAt_saturating a φ h1w
  rwa [h0] at hd

/-- Regular interior dosing arcs for chemotherapy and immunotherapy with
Michaelis–Menten saturation. In the model of
`WantedExt.Biology.ThreeRegimeDosingWanted.three_regime_pointwise_minimizers`, with
exposure weights `A, B > 0` and dose bounds `uMax, vMax ≥ 0`, on any open time interval
on which an optimal control lies strictly inside its bounds — i.e. at each time the
dose minimizes its channel objective on the admissible interval (PMP pointwise
minimization of the Hamiltonian) and takes values in `(0, uMax)` (respectively
`(0, vMax)`) — the switching potential is negative, the channel objective is stationary
with strictly positive second derivative (the strict Legendre condition), and the
optimal dose is the explicit interior value `-1 + √(-Φ/A)` (respectively
`-1 + √(-Φ/B)`). Stationarity together with the strict Legendre condition determines
the control locally from `∂H/∂u = 0`, so the interval is a regular interior arc rather
than a singular one. Continuity of the switching potentials along state–costate
trajectories is the source's setting (continuous state and adjoint variables); under
it, the explicit formula yields continuously modulated dosing arcs. Zero bounds are
allowed (the interiority hypothesis is then vacuous); no sign restriction is imposed
on the switching potentials beyond the conclusion.

Sources: Bereket Sitotaw Kidane, Md Samiul Haque Motayed, and Shuo Wang,
"Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with
Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B
38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072;
arXiv:2609.11213, https://doi.org/10.48550/arXiv.2609.11213,
Section 3 ("Implications for optimal-control structure" and "Structural contrast:
control-affine vs. saturating pharmacodynamics"). Locators refer to the arXiv version. -/
public theorem regular_interior_dosing_arcs
    (A B uMax vMax : ℝ)
    (hA : 0 < A) (hB : 0 < B) (huMax : 0 ≤ uMax) (hvMax : 0 ≤ vMax)
    (Φu Φv uStar vStar : ℝ → ℝ)
    (ut1 ut2 vt1 vt2 : ℝ)
    (hu : ∀ t ∈ Set.Ioo ut1 ut2,
      IsMinOn (channelObjective A (Φu t)) (Set.Icc 0 uMax) (uStar t) ∧
      uStar t ∈ Set.Ioo 0 uMax)
    (hv : ∀ t ∈ Set.Ioo vt1 vt2,
      IsMinOn (channelObjective B (Φv t)) (Set.Icc 0 vMax) (vStar t) ∧
      vStar t ∈ Set.Ioo 0 vMax)
    (hΦu : ContinuousOn Φu (Set.Ioo ut1 ut2))
    (hΦv : ContinuousOn Φv (Set.Ioo vt1 vt2)) :
    (∀ t ∈ Set.Ioo ut1 ut2,
      Φu t < 0 ∧
      uStar t = -1 + Real.sqrt (-Φu t / A) ∧
      HasDerivAt (channelObjective A (Φu t)) 0 (uStar t) ∧
      0 < deriv (deriv (channelObjective A (Φu t))) (uStar t)) ∧
    (∀ t ∈ Set.Ioo vt1 vt2,
      Φv t < 0 ∧
      vStar t = -1 + Real.sqrt (-Φv t / B) ∧
      HasDerivAt (channelObjective B (Φv t)) 0 (vStar t) ∧
      0 < deriv (deriv (channelObjective B (Φv t))) (vStar t)) ∧
    ContinuousOn uStar (Set.Ioo ut1 ut2) ∧
    ContinuousOn vStar (Set.Ioo vt1 vt2) := by
  have hU := fun t ht ↦ interior_channel hA huMax (hu t ht).1 (hu t ht).2
  have hV := fun t ht ↦ interior_channel hB hvMax (hv t ht).1 (hv t ht).2
  refine ⟨hU, hV, ?_, ?_⟩
  · exact (continuousOn_const.add (hΦu.neg.div_const A).sqrt).congr fun t ht ↦ (hU t ht).2.1
  · exact (continuousOn_const.add (hΦv.neg.div_const B).sqrt).congr fun t ht ↦ (hV t ht).2.1

end WantedExt.Biology.RegularInteriorDosingWanted
