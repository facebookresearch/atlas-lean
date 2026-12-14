/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.PathwiseSuperhedging
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Superhedging distances localized by quadratic variation

The functions are defined on representatives. No assertion of the metric laws or
of descent to equivalence classes is needed to form the raw distance functions.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PathwiseSuperhedging

variable {T : ℝ≥0} {d : ℕ} {E : Type*}

local instance (T : ℝ≥0) : Fact ((0 : ℝ≥0) ≤ T) := ⟨zero_le⟩

/-- Two functionals agree for typical paths if the paths where they disagree form a null set.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§2.4, electronic reprint p. 10)][perkowski2016pathwise]. -/
def TypicalEq (X Y : PricePath T d → E) : Prop := Typical fun ω => X ω = Y ω

/-- Two processes agree for typical paths simultaneously at all times.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, electronic reprint p. 14)][perkowski2016pathwise]. -/
def TypicalProcessEq (X Y : Time T → PricePath T d → E) : Prop :=
  Typical fun ω => ∀ t, X t ω = Y t ω

/-- The functional distance on representatives prices the pointwise absolute gap clipped at one.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§2.4, electronic reprint p. 10)][perkowski2016pathwise]. -/
noncomputable def functionalDistance (X Y : PricePath T d → ℝ) : ℝ≥0∞ :=
  superhedgingExpectation fun ω => min (ENNReal.ofReal |X ω - Y ω|) 1

/-- The process distance on representatives prices the uniform gap clipped at one.
For Euclidean-valued processes the extended distance is the Euclidean norm of the
pointwise difference. Allowing an arbitrary extended metric is a generalization.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, the definition of the uniform distance, electronic reprint p. 14)][perkowski2016pathwise]. -/
noncomputable def uniformDistance [PseudoEMetricSpace E]
    (X Y : Time T → PricePath T d → E) : ℝ≥0∞ :=
  superhedgingExpectation fun ω => min (⨆ t, edist (X t ω) (Y t ω)) 1

/-- The dyadic grid for coordinate `i` starts at time zero. Each next time is the first time
the coordinate differs from its value at the previous grid time by at least `2⁻ⁿ`. If there
is no hit by the horizon or the previous time is infinity, the next time is infinity. In
particular, when `T = 0` there is no positive-scale hit. This definition does not assert
the stopping-time theorem for the raw natural filtration.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, before Eq. (3), electronic reprint p. 11)][perkowski2016pathwise]. -/
noncomputable def dyadicTime (n : ℕ) (i : Fin d) : ℕ → PricePath T d → WithTop (Time T)
  | 0, _ => start T
  | k + 1, ω =>
    let prev := dyadicTime n i k ω
    if prev = ⊤ then ⊤ else
      hittingAfter (fun (t : Time T) (_ : Unit) => |ω t i - ω prev.untopA i|)
        (Set.Ici ((2 : ℝ)⁻¹ ^ n)) prev.untopA ()

/-- For each coordinate `i`, sum its squared increments between consecutive times `k` and
`k + 1` of its own dyadic grid, starting at `k = 0` and stopping both endpoints at the
horizon. Sum these contributions over the coordinates. The nonnegative extended-real sums
are defined even before proving that each grid eventually reaches infinity.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, Lemmas 3.2 and 3.4, electronic reprint pp. 12–13)][perkowski2016pathwise]. -/
noncomputable def terminalVariation (n : ℕ) (ω : PricePath T d) : ℝ≥0∞ :=
  ∑ i, ∑' k, ENNReal.ofReal (
    (stoppedProcess (fun t (w : PricePath T d) => w t i) (dyadicTime n i (k + 1)) (finish T) ω -
      stoppedProcess (fun t (w : PricePath T d) => w t i) (dyadicTime n i k) (finish T) ω) ^ 2)

/-- The terminal quadratic-variation event requires the approximations to converge
and the finite limit to be at most the given cap. A path with no finite limit is excluded.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, Lemma 3.4, electronic reprint p. 13)][perkowski2016pathwise]. -/
def variationAtMost (c : ℝ≥0) : Set (PricePath T d) :=
  {ω | ∃ q : ℝ≥0, q ≤ c ∧ Tendsto (fun n => terminalVariation n ω) atTop (𝓝 (q : ℝ≥0∞))}

/-- The distance with variation cap `c` prices the clipped uniform gap only on the
event where terminal quadratic variation exists and is at most `c`. Allowing a zero
cap generalizes the source's `c > 0`.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, electronic reprint pp. 13–14)][perkowski2016pathwise]. -/
noncomputable def cappedDistance [PseudoEMetricSpace E] (c : ℝ≥0)
    (X Y : Time T → PricePath T d → E) : ℝ≥0∞ :=
  superhedgingExpectation <|
    (variationAtMost c).indicator fun ω => min (⨆ t, edist (X t ω) (Y t ω)) 1

/-- The localized distance sums the capped distances at caps `2ⁿ`, weighted by
`2⁻ⁿ`, beginning at exponent one. The index `k = 0` represents exponent one.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, electronic reprint p. 14)][perkowski2016pathwise]. -/
noncomputable def localizedDistance [PseudoEMetricSpace E]
    (X Y : Time T → PricePath T d → E) : ℝ≥0∞ :=
  ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) * cappedDistance ((2 : ℝ≥0) ^ (k + 1)) X Y

/-- Restricting the clipped gap to the variation event cannot increase its price.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, the capped distance bound, electronic reprint p. 14)][perkowski2016pathwise]. -/
lemma cappedDistance_le_uniformDistance [PseudoEMetricSpace E] (c : ℝ≥0)
    (X Y : Time T → PricePath T d → E) : cappedDistance c X Y ≤ uniformDistance X Y := by
  apply superhedgingExpectation_mono
  intro ω
  by_cases h : ω ∈ variationAtMost c <;> simp [h]

/-- The localized distance is no greater than the uniform distance, since its
nonnegative weights sum to one and every capped distance is bounded by the uniform one.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, the localized distance bound, electronic reprint p. 14)][perkowski2016pathwise]. -/
lemma localizedDistance_le_uniformDistance [PseudoEMetricSpace E]
    (X Y : Time T → PricePath T d → E) : localizedDistance X Y ≤ uniformDistance X Y := by
  calc
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) * uniformDistance X Y := by
      apply tsum_le_tsum
      intro k
      change _ * cappedDistance ((2 : ℝ≥0) ^ (k + 1)) X Y ≤ _ * uniformDistance X Y
      gcongr
      exact cappedDistance_le_uniformDistance _ X Y
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp), one_mul]

end PathwiseSuperhedging
