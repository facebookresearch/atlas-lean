/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

/-!
# The law of a sequence of independent coins

`independentCoins q` is the law on sequences of booleans under which the coordinates are independent
and each is true with probability `q`.
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory ProbabilityTheory

/-- **Law of independent coins.** For $q \in [0, 1]$, the product probability measure on sequences
$(\omega_s)_{s \ge 0}$ of booleans under which the $\omega_s$ are independent, each true with
probability $q$ and false with probability $1 - q$.

Source: introduced here. -/
noncomputable abbrev independentCoins (q : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => bernoulliMeasure true false q

end MathlibExt.Probability
