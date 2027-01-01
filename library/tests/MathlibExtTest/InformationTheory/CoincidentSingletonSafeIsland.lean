/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CoincidentSingletonSafeIsland
import Mathlib.Tactic

open InformationTheory Set Real

-- At ratio 13/5 the upper band has both endpoints strictly above one.
example (t : ℝ) (tt : 1 < t) :
    (∀ c∈Ioo (0:ℝ) 1,0≤deriv (fun q : ℝ => exp (-(1+13/5-q)*t)*
      (t*q+t^2*(1-q)*(13/5-q))) c) ↔ t∈Icc (5/4:ℝ) (25/16) := by
  have h := (coincident_singleton_safe_island (13/5) (by norm_num)).1 t tt
  apply h.trans
  have e : ((13/5-1:ℝ)^2*t^2-2*(13/5+1)*t+5)*25=(4*t-5)*(16*t-25) := by ring
  constructor
  · intro g; have neg : (4*t-5)*(16*t-25)≤0 := by linarith only [e,g]
    rcases mul_nonpos_iff.mp neg with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  · rintro ⟨l,u⟩; have neg := mul_nonpos_of_nonneg_of_nonpos
      (show 0≤4*t-5 by linarith only [l]) (show 16*t-25≤0 by linarith only [u])
    linarith only [e,neg]
