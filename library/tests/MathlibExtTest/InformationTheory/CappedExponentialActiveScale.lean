/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CappedExponentialActiveScale
import Mathlib.Tactic

open InformationTheory Real

-- Calibrate a linear tail to an exponential detector with 50% activity at cap one.
-- A second cap at 5/4 now distinguishes the two, even without fitting either model.
example : let a := exp (-1 : ℝ)
    let q := 1-3*a/2
    let k := 1-2*a
    max 0 (q-k*(5/4)) < (1/2)*exp (-(5/4 : ℝ)) := by
  intro a q k
  apply capped_exponential_active_scale (1/2) q k 1 (by norm_num) (by norm_num)
  · dsimp only [q,k,a]; ring
  · dsimp only [q,k,a]; ring
  · norm_num
