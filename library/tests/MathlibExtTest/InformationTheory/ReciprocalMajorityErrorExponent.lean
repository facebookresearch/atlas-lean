/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReciprocalMajorityErrorExponent
import Mathlib.Tactic

open InformationTheory Set

-- One hundredth total reading error limits the two-source error, even without a pooled anchor.
example (a b c d : ℝ) (ha : a∈Icc (-1:ℝ) 1) (hb : b∈Icc (-1:ℝ) 1)
    (hc : c∈Icc (-1:ℝ) 1) (hd : d∈Icc (-1:ℝ) 1) :
    let f:=fun x y : ℝ => x+(1-x^2)*y/2
    |f a b-f c d|+|f b a-f d c|≤1/100 → |a-c|+|b-d|<3/10 := by
  intro f err; have cap:=reciprocal_majority_error_exponent.1 a ha b hb c hc d hd
  change (|a-c|+|b-d|)^2≤8*(|f a b-f c d|+|f b a-f d c|) at cap
  by_contra! low; nlinarith only [cap,err,mul_self_le_mul_self (by norm_num : 0≤(3/10:ℝ)) low]
