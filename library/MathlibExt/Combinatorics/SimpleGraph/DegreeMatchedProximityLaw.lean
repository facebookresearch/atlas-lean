/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.Combinatorics.SimpleGraph.NetworkProximity

/-! # Sampling law for degree-matched network proximity

On a finite connected graph with two nonempty vertex sets, a realization of the reference
sample determines the statistics in `NetworkProximity`. We distinguish the law of this sample
from the uniform distribution on the indices of a realized sample. We use the existing total
definitions of the statistics, so the probability identities also hold outside this domain.
-/

open MeasureTheory

namespace SimpleGraph.NetworkProximity

variable {V : Type*}

/-- The empirical probability distribution of closest proximities for a sample of positive
size `B`. Each index has weight `1 / B`, so repeated observations retain their multiplicity. -/
@[expose] public noncomputable def empiricalProximity (G : SimpleGraph V) {B : ℕ} [NeZero B]
    (draws : Fin B → Finset V × Finset V) : ProbabilityMeasure ℝ :=
  ⟨(Measure.uniformOfFinset (Finset.univ : Finset (Fin B))).map
    (fun b => closestProximity G (draws b).1 (draws b).2), by
      constructor
      rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
        Set.preimage_univ, Measure.uniformOfFinset_apply]
      simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne B)) (ENNReal.natCast_ne_top B)⟩

/-- By `Measure.map_apply` and `Measure.uniformOfFinset_apply`, the empirical probability
at or below the observed proximity for a sample of positive size is exactly the uncorrected
lower-tail fraction, including ties. -/
public theorem empiricalProximity_real_Iic (G : SimpleGraph V) (C T : Finset V) {B : ℕ}
    [NeZero B] (draws : Fin B → Finset V × Finset V) :
    (empiricalProximity G draws).toMeasure.real (Set.Iic (closestProximity G C T)) =
      empiricalLowerTailFraction G C T draws := by
  classical
  rw [empiricalProximity, ProbabilityMeasure.toMeasure, Measure.real,
    Measure.map_apply (measurable_of_finite _) measurableSet_Iic,
    Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.card_univ, Fintype.card_fin]
  unfold empiricalLowerTailFraction
  congr 2

/-- Joint law of the optional proximity z-score and the empirical lower-tail probability
for a finite graph and a sample of positive size `B`. The input `μ` is any joint distribution
of `B` pairs with the exact degree multisets of `C` and `T`. No independence is assumed.
The score is absent for zero dispersion. The empirical permutation probability uses the
ties-included convention of `empiricalLowerTailFraction`, without a correction or a claim
of statistical calibration. -/
@[expose] public noncomputable def degreeMatchedProximityLaw [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C T : Finset V) {B : ℕ} [NeZero B]
    (μ : PMF {d : Fin B → Finset V × Finset V // IsDegreeMatchedSample G C T d}) :
    PMF (Option ℝ × ℝ) :=
  μ.map fun d => (proximityZScore G C T d.val,
    (empiricalProximity G d.val).toMeasure.real (Set.Iic (closestProximity G C T)))

/-- For any joint law of a positive number of exactly degree-matched pairs on a finite graph,
the probability of a defined score strictly below `-3/2` and an empirical lower-tail fraction
strictly below `1/20` is the probability of `IsProximal` under that law.
This uses `PMF.toOuterMeasure_map_apply` and `empiricalProximity_real_Iic`. -/
public theorem degreeMatchedProximityLaw_thresholds [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C T : Finset V) {B : ℕ} [NeZero B]
    (μ : PMF {d : Fin B → Finset V × Finset V // IsDegreeMatchedSample G C T d}) :
    (degreeMatchedProximityLaw G C T μ).toOuterMeasure
      {r | ∃ z, r.1 = some z ∧ z < -3 / 2 ∧ r.2 < 1 / 20} =
      μ.toOuterMeasure {d | IsProximal G C T d.val} := by
  rw [degreeMatchedProximityLaw, PMF.toOuterMeasure_map_apply]
  congr 1
  ext d
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, empiricalProximity_real_Iic,
    IsProximal, d.property, true_and]

end SimpleGraph.NetworkProximity
