/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.OfFn
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

namespace WantedExt.Probability.BlockMaximaAndThresholdExcesses

/-- The pair of extraction lists for an ordered record of exactly `m * b` real observations
with positive block size `b`: the list `B` of the `m` consecutive block maxima and the list
`E` of strict threshold excesses. Each maximum is an attained upper bound for its block;
`finProdFinEquiv (j, r)` indexes observation `j * b + r`. The excess list retains precisely
the observations greater than `u`, subtracts `u`, and preserves observation order and
multiplicity. The block count may be zero, and observations and the threshold may be
negative.

QRM gives the block-maxima and strict-excess rules ([§5.1.4, p. 16][blocks] and
[§5.2.2, p. 28, items 1–3][excesses]). Here the excesses are listed in input order, and
zero blocks are allowed.

[blocks]: https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=16
[excesses]: https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=28 -/
public def_wanted extractBlockMaximaAndStrictThresholdExcesses
    (b m : ℕ) (hb : 0 < b) (u : ℝ) (x : Fin (m * b) → ℝ) :
    { p : List ℝ × List ℝ //
      ∃ hB : p.1.length = m,
        (∀ j : Fin m,
          (∀ r : Fin b, x (finProdFinEquiv (j, r)) ≤ p.1.get (j.cast hB.symm)) ∧
          ∃ r : Fin b, p.1.get (j.cast hB.symm) = x (finProdFinEquiv (j, r))) ∧
        p.2 = (List.ofFn x).filterMap (fun v => if u < v then some (v - u) else none) }

end WantedExt.Probability.BlockMaximaAndThresholdExcesses
