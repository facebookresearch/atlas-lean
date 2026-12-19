/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.LogisticComparison

/-! Tests for `Domains.Biology.Dynamics.LogisticComparison.le_logistic_of_hasDerivWithinAt`.

* The constant `1/2` and the decaying exponential `t ↦ e^{-t} / 2` are subsolutions of
  `y' = y (1 - y)` with initial value `1/2`, so they stay below the logistic solution from `1/2`.
* With `tendsto_logistic_atTop`, a subsolution of `y' = 2 y (1 - y / 3)` with `y 0 = 1` is
  eventually below `3 + 1`.
-/

open Set Filter Topology MathlibExt.Biology.Dynamics.Logistic
open Domains.Biology.Dynamics.LogisticComparison

namespace DomainsTest.Biology.Dynamics.LogisticComparison

/-- A constant subsolution. -/
example (t : ℝ) (ht : 0 ≤ t) : (1 / 2 : ℝ) ≤ logistic 1 1 (1 / 2) t :=
  le_logistic_of_hasDerivWithinAt (y := fun _ => 1 / 2) (y' := fun _ => 0) zero_le_one one_pos
    (by norm_num) (fun t _ => hasDerivWithinAt_const t _ _) (fun _ _ => by norm_num) rfl t ht

/-- A decaying subsolution: `y' = -y ≤ y (1 - y)` for `0 < y ≤ 2`. -/
example (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) / 2 ≤ logistic 1 1 (1 / 2) t := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.exp (-s) / 2)
      (-(Real.exp (-s) / 2)) (Ici 0) s := by
    intro s _
    exact ((hasDerivAt_neg s).exp.div_const 2).hasDerivWithinAt.congr_deriv (by ring)
  refine le_logistic_of_hasDerivWithinAt (y := fun s => Real.exp (-s) / 2) zero_le_one one_pos
    (by norm_num) hd (fun s hs => ?_) (by simp) t ht
  have h1 : 0 < Real.exp (-s) := Real.exp_pos _
  have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

/-- Combined with the convergence of the logistic solution, a subsolution is eventually below
`K + 1`. -/
example (y y' : ℝ → ℝ) (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (y' t) (Ici 0) t)
    (hle : ∀ t, 0 ≤ t → y' t ≤ 2 * y t * (1 - y t / 3)) (h0 : y 0 = 1) :
    ∀ᶠ t in atTop, y t ≤ 3 + 1 := by
  have hc := le_logistic_of_hasDerivWithinAt (by norm_num) (by norm_num) one_pos hy hle h0
  have hT := (tendsto_logistic_atTop (r := 2) (K := 3) (x₀ := 1) (by norm_num) one_pos).eventually
    (Iio_mem_nhds (show (3 : ℝ) < 3 + 1 by norm_num))
  filter_upwards [hT, eventually_ge_atTop 0] with t ht ht0
  exact (hc t ht0).trans ht.le

end DomainsTest.Biology.Dynamics.LogisticComparison
