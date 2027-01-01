/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.BalancingRepdigit
public import MathlibExt.NumberTheory.BalancingRepdigitBalancingNumConcatTwoRepdigits
public import MathlibExt.NumberTheory.BalancingRepdigitBalancingNumRepdigitDiff
public import MathlibExt.NumberTheory.BalancingRepdigitLucasBalancingNumRepdigitDiff

namespace MetaMathlibExt

@[expose] public section

/-- **Lucas-balancing numbers that are concatenations of three repdigits.** For every natural
number $k$, if the decimal expansion of the Lucas-balancing number $C_k$ consists of exactly
three runs of equal digits, that is, $C_k$ is three blocks of repeated digits in which adjacent
blocks have different digits, then $C_k = 3363$.

Source: Mohapatra, Bhoi and Panda, *Balancing and Lucas-Balancing Numbers as the Difference of Two
Repdigits*, INTEGERS 25 (2025), Article A15, Lemma 6 (`integers-2025-A15-lem-6`). -/
public theorem_wanted lucasBalancingNum_concatThreeRepdigits (k : ℕ)
    (h : IsConcatThreeRepdigits (lucasBalancingNum k).toNat) :
    lucasBalancingNum k = 3363

end

end MetaMathlibExt
