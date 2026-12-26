/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Lower

/-!
# The reciprocal sum over even pseudoprimes

Bound finite sums by grouping the even pseudoprimes according
to the largest prime factor of their halves. The uniform bound
gives summability and the upper estimate. Three explicit terms
give the lower estimate.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.EvenPseudoprimesWanted

/--
**Cheng–Kinlaw–Nguyen reciprocal-sum bounds.** The sum of the
reciprocals of all even pseudoprimes lies strictly between `0.000011`
and `0.0059`.

Source: Xuyan Cheng, Paul Kinlaw, and Duc Nguyen, "The Reciprocal Sum
of Even Pseudoprimes," Journal of Integer Sequences 29 (2026), main
theorem, `https://cs.uwaterloo.ca/journals/JIS/VOL29/Kinlaw/kinlaw11.tex`.
-/
public theorem evenPseudoprime_reciprocal_sum_bounds :
    (11 : ℝ) / 1000000 <
        ∑' N : MathlibExt.NumberTheory.evenPseudoprimes,
          (1 : ℝ) / (N.val : ℝ) ∧
      ∑' N : MathlibExt.NumberTheory.evenPseudoprimes,
          (1 : ℝ) / (N.val : ℝ) <
        (59 : ℝ) / 10000 :=
  ⟨EvenPseudoprimeSum.lower, EvenPseudoprimeSum.upper⟩

end MathlibExt.NumberTheory.EvenPseudoprimesWanted
