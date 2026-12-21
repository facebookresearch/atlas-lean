/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialMinusculePolynomialAIsRealRooted
import Mathlib.Tactic.NormNum

/-!
# Tests of real-rootedness of type-A minuscule polynomials

We apply real-rootedness to the explicit nonzero polynomials $N_3$ and $N_4$.

Source: Ming-Jian Ding and Jiang Zeng, *Some New Results on the Minuscule Polynomials
of Type A*, Journal of Integer Sequences 28 (2025), Article 25.1.2, Theorem 5 (first part)
(arXiv:2308.16782v3, which carries the same definition (1.1) and results).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace MinusculePolynomialMinusculePolynomialAIsRealRooted

open Polynomial MetaMathlibExt

example (z : ℂ) (hz : z ∈ (C 8 * X + C 8 * X ^ 2 : ℂ[X]).roots) : z.im = 0 := by
  have h : (C 8 * X + C 8 * X ^ 2 : ℂ[X]).IsRealRooted := by
    simpa [minusculePolynomialA_three] using minusculePolynomialA_isRealRooted 3
  exact h z hz

example (z : ℂ) (hz : z ∈ (C 20 * X + C 56 * X ^ 2 + C 20 * X ^ 3 : ℂ[X]).roots) :
    z.im = 0 := by
  have hfour : minusculePolynomialA 4 = C 20 * X + C 56 * X ^ 2 + C 20 * X ^ 3 := by
    rw [minusculePolynomialA]
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
  have h : (C 20 * X + C 56 * X ^ 2 + C 20 * X ^ 3 : ℂ[X]).IsRealRooted := by
    simpa [hfour] using minusculePolynomialA_isRealRooted 4
  exact h z hz

end MinusculePolynomialMinusculePolynomialAIsRealRooted
end MathlibExtTest.Combinatorics.Enumerative
