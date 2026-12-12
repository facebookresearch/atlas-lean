/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinomialPilotStopBias
import Mathlib.Tactic

open InformationTheory

-- For independent Bernoulli(p) tosses, stop after one success on the pilot, otherwise take one
-- more toss. The
-- expected pooled proportion overestimates an interior p by p(1-p)/2.
example (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    (1-p)*(p/2)+p-p = p*(1-p)/2 := by
  let h := fun k : ℕ => if k=0 then (0:ℝ) else 1
  have e := (binomial_pilot_stop_bias p 0 1 (by decide) hp h).1
  norm_num [h] at e
  linarith only [e]
