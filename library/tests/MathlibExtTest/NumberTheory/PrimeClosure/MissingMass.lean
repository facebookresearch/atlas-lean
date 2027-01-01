/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.MissingMass

open Finset MathlibExt.NumberTheory.PrimeClosure

example {W K b N : ℕ} {c d ε : ℝ} {S : Finset ℕ}
    (H : Bounds W K c d ε) (hc : 0 < c) (hd : d = c / 1000) (hb : Reduced W b)
    (hk : 1000 ≤ K) (hn : K ≤ 7 * N / 10)
    (hm : ∑ n ∈ range N, missing S c W b n ≤ d * N) :
    ∃ n ∈ third N, W * n + b ∈ S := by
  have hp : 0 < N := by omega
  have ht := H.third_mass hc hd hb hk hn hm
  by_contra! he
  have hz (n) (hn : n ∈ third N) : retained S c W b n = 0 :=
    by_contra fun h => he n hn (retained_support h)
  rw [sum_eq_zero hz, hd] at ht
  exact (by positivity : 0 < c / 1000 * N).not_ge ht
