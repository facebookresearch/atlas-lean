/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BoundedJitterUniformFit
import Mathlib.Tactic

open InformationTheory

-- When the cap is one half and the mean magnitude a quarter, the minimax pad is interior
-- even to the smaller bracket (1/10,1/6), not either end of that bracket.
example : ∃ k : ℝ, 1/10<k ∧ k<1/6 ∧
    (1-1/4)*k/(1+k)=(1/4)*(1/2-k)/(2*(1/2)) := by
  obtain ⟨k,hk,q,e,_⟩ := (@bounded_jitter_uniform_fit (1/4) (1/2)
    (by norm_num) (by norm_num) (by norm_num)).2.2
  refine ⟨k,?_,?_,e⟩
  · by_contra! bad; nlinarith only [q,bad,mul_self_le_mul_self hk.1.le bad]
  · by_contra! bad; nlinarith only [q,bad,sq_nonneg k]
