/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RamanujanGraphShortCycleDensityAMR11Problem0011

/-! The sum of the short-cycle probabilities at two successive times tends to zero. -/

namespace MathlibExtTest.Probability.RamanujanGraphShortCycleDensityAMR11Problem0011

open Filter
open MathlibExt.Probability.RamanujanGraphShortCycleDensityAMR11Problem0011Wanted

example {V : Type} {G : SimpleGraph V} {d : ℕ} (hInf : Infinite V) (hc : G.Connected)
    (hd : ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = d)
    (o : V) (hR : IsRamanujan G d o) :
    let q (n : ℕ) :=
      (Nat.card {p : (y : V) × G.Walk o y //
        p.2.length = n ∧ OnShortNontrivialCycle G 3 p.1} : ℝ) / (d : ℝ) ^ n
    Tendsto (fun n => q n + q (n + 1)) atTop (nhds 0) := by
  intro q
  have h : Tendsto q atTop (nhds 0) :=
    ramanujanShortCycleProbabilityTendsToZero_holds V G d hInf hc hd o hR 3 (by decide)
  simpa using h.add (h.comp (tendsto_add_atTop_nat 1))

end MathlibExtTest.Probability.RamanujanGraphShortCycleDensityAMR11Problem0011
