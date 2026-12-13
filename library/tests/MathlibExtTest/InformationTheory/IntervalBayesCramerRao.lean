/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.IntervalBayesCramerRao

open MeasureTheory InformationTheory

-- A constant observation has no sampling information, leaving just the prior Fisher term.
example {a b : ℝ} (ab : a < b) (h h' : ℝ → ℝ) (dh : ∀ x, HasDerivAt h (h' x) x)
    (ch : Continuous h') (ha : h a = 0) (hb : h b = 0) (hn : (∫ x in a..b, (h x)^2) = 1) :=
  interval_bayes_cramer_rao ab h h' (fun (_ : Unit) _ => 1) (fun _ _ => 0) dh
    (fun _ _ => hasDerivAt_const _ _) ch (fun _ => continuous_const) ha hb hn (by simp)
    (fun _ => 0)
