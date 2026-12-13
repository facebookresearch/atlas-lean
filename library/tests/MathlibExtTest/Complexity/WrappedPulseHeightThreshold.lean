/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WrappedPulseHeightThreshold
import Mathlib.Tactic

-- Two independent Bernoulli pulses, counted modulo three. For two independent repetitions
-- at the same q with the same phase origin, the probability that the counter labels agree
-- is the sum of the squared residue probabilities. The phase origin need not be known.
example (q : ℚ) :
    let H := fun x : ℚ => 1-3*x+3*x^2
    let K := fun x : ℚ => ((1-x)^2)^2+(2*x*(1-x))^2+(x^2)^2
    (3*K q-1)/2=(H q)^2 ∧ K (1/5)=K (4/5) ∧ K (1/5)≠K (1/2) ∧
      K (1/4)≠K (1/5) ∧ K (1/4)≠K (1/2) := by
  intro H K; exact ⟨by dsimp [H,K]; ring,by norm_num [K],by norm_num [K],
    by norm_num [K],by norm_num [K]⟩
