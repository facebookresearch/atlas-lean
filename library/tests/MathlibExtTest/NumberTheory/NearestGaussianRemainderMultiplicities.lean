/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NearestGaussianRemainderMultiplicities

open MetaMathlibExt Ideal

example : let β : GaussianInt := ⟨2,-4⟩; let f := Ideal.Quotient.mk (span {β})
    let n (q : GaussianInt ⧸ span {β}) :=
      {z : GaussianInt | f z=q ∧ ∀ t, f t=q → z.norm≤t.norm}.ncard
    {q | n q=1}.ncard=17 ∧ {q | n q=2}.ncard=2 ∧ {q | n q=4}.ncard=1 := by
  have H := the_one_two_and_four_nearest_remainders_in_a_gaussian_residue_ring
    (⟨2,-4⟩:GaussianInt) (by decide)
  exact ⟨H.2.1,H.2.2.1,H.2.2.2.1⟩
