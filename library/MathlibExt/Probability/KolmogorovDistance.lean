/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF

/-! # Kolmogorov distance between probability laws on the real line -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- **Kolmogorov distance.** For two Borel probability measures $P,Q$ on $\mathbb R$, take the
supremum in $[0,\infty]$ of the absolute difference of their distribution functions:

$$
d_K(P,Q) = \sup_{x\in\mathbb R} |P((-\infty,x]) - Q((-\infty,x])|.
$$

Source: [K. Bartoszek and T. Erhardsson, *Normal approximation for mixtures of normal
distributions and the evolution of phenotypic traits*, Advances in Applied Probability 53
(2021), 162–188 (not read; unverified); numbering of arXiv:1912.03561v2
(version read: §1, p. 2; §2, (2.1), p. 5)][bartoszek2021normal]. -/
noncomputable def kolmogorovDistance (P Q : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, edist (cdf (P : Measure ℝ) x) (cdf (Q : Measure ℝ) x)

end ProbabilityTheory
