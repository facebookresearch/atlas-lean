/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.PopulationGenetics.Coalescent.UniformClockTreePrior

@[expose] public section

namespace WantedExt.Biology.UniformClockTreePriorWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open scoped ENNReal

/-- Decode ranked partitions back to the original labels after sorting tip ages. -/
noncomputable def labelledPartitions {n : ℕ} (b : Fin n → ℝ) (H : RankedHistory n) :
    List (Finset (Finset (Fin n))) := by
  classical
  exact (partitionsOf H).map fun P =>
    P.image fun B => B.image fun i => (tipOrder b).getD i.val i

/-- The measure pairing the labelled tip-age vector `b` from `tipLaw f extant` with a
ranked clock tree from `generatedLaw h` at the sorted ages of `b`. For a measurable kernel
and a root probability density `h`, this is a joint probability law if the oldest age is
nonnegative and the root tail is positive for almost every draw under the tip law.
The vector `b` stays unsorted; `labelledPartitions b` recovers the original labels. -/
noncomputable def fullPrior {n : ℕ} (f : Fin n → TipAgePrior)
    (extant : Finset (Fin n)) (h : ℝ → ℝ) :
    Measure ((Fin n → ℝ) × RankedClockTree n) :=
  (tipLaw f extant).bind fun b =>
    (generatedLaw h (sortedTips b)).map fun tree => (b, tree)

end WantedExt.Biology.UniformClockTreePriorWanted
