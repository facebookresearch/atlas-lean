/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.KummerCongruence
import Mathlib.Tactic.NormNum

namespace MetaMathlibExtTest

-- Apply Kummer's congruence directly from its local hypotheses.
example {p m n t : ℕ} [Fact (Nat.Prime p)]
    (hm : ¬(p - 1) ∣ m) (hn : ¬(p - 1) ∣ n)
    (hcong : m ≡ n [MOD (p - 1) * p ^ t]) :
    ((1 - (p : ℚ) ^ (m - 1)) * bernoulli m / (m : ℚ)) =
      ((1 - (p : ℚ) ^ (n - 1)) * bernoulli n / (n : ℚ)) ∨
    (t : ℤ) + 1 ≤ padicValRat p
      (((1 - (p : ℚ) ^ (m - 1)) * bernoulli m / (m : ℚ)) -
        ((1 - (p : ℚ) ^ (n - 1)) * bernoulli n / (n : ℚ))) :=
  MetaMathlibExt.kummer_congruence hm hn hcong

-- Exercise the first nontrivial congruent pair for p = 5.
example :
    ((1 - (5 : ℚ) ^ (2 - 1)) * bernoulli 2 / (2 : ℚ)) =
      ((1 - (5 : ℚ) ^ (6 - 1)) * bernoulli 6 / (6 : ℚ)) ∨
    (0 : ℤ) + 1 ≤ padicValRat 5
      (((1 - (5 : ℚ) ^ (2 - 1)) * bernoulli 2 / (2 : ℚ)) -
        ((1 - (5 : ℚ) ^ (6 - 1)) * bernoulli 6 / (6 : ℚ))) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply MetaMathlibExt.kummer_congruence (p := 5) (m := 2) (n := 6) (t := 0)
  · norm_num
  · norm_num
  · norm_num [Nat.ModEq]

end MetaMathlibExtTest

-- At p = 7, k = 4, b = 3 this specializes to a nontrivial finite floor sum.
example : ((3 : ℤ)^4 - 1) * (bernoulli 4).num ≡
    4 * (3 : ℤ)^3 * (bernoulli 4).den *
      ((∑ j ∈ Finset.range 7, j^3 * (3*j/7) : ℕ) : ℤ) [ZMOD 7] :=
  MetaMathlibExt.voronoi_bernoulli_prime_congruence (p := 7) (k := 4) (b := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
