/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.AnalyticMeanVariance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-!
# A generating function specified only near one

A variable equally likely to be zero or two has mean and variance one. Changing the generating
function away from one should affect neither coefficient.
-/

open Filter Topology MetaMathlibExt

example {f : ℂ → ℂ} (hf : f =ᶠ[𝓝 1] fun z => (1 + z ^ 2) / 2) :
    analyticMean f = 1 ∧ analyticVariance f = 1 := by
  have hd : deriv f =ᶠ[𝓝 1] id := by
    refine hf.deriv.trans (Eventually.of_forall fun z => ?_)
    have h := ((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_pow 2 z)).div_const 2
    refine h.deriv.trans ?_
    norm_num
  unfold analyticMean analyticVariance
  rw [hf.eq_of_nhds, hd.eq_of_nhds, hd.deriv_eq, deriv_id]
  norm_num
