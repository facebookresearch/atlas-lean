/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum

namespace MathlibExt.NumberTheory

example : Summable (fun n : evenPseudoprimes => 1 / (n.val : ℝ)) :=
  EvenPseudoprimeSum.summable

example :
    (11 : ℝ) / 1000000 <
        ∑' N : MathlibExt.NumberTheory.evenPseudoprimes,
          (1 : ℝ) / (N.val : ℝ) ∧
      ∑' N : MathlibExt.NumberTheory.evenPseudoprimes,
          (1 : ℝ) / (N.val : ℝ) <
        (59 : ℝ) / 10000 :=
  EvenPseudoprimesWanted.evenPseudoprime_reciprocal_sum_bounds

end MathlibExt.NumberTheory
