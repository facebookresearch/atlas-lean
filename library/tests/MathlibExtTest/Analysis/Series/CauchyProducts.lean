/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.CauchyProducts

open AdditiveCombinatorics RealSeries
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

example : alternatingInvSqrt 0 = 1 := by norm_num [alternatingInvSqrt]

-- Only the second factor is assumed absolutely convergent.
example {b : ℕ → ℝ} {s t : ℝ} (ha : OrderedHasSum alternatingInvSqrt s)
    (hb : OrderedHasSum b t) (habs : Summable fun n => |b n|) :
    OrderedHasSum (sumConv alternatingInvSqrt b) (s * t) :=
  orderedHasSum_sumConv ha hb (Or.inr habs)

example : ¬ ∃ t, OrderedHasSum (sumConv alternatingInvSqrt alternatingInvSqrt) t :=
  fun ⟨t, ht⟩ => not_orderedHasSum_sumConv_alternatingInvSqrt t ht
