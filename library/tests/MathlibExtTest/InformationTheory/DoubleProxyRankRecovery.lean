/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DoubleProxyRankRecovery
import Mathlib.Tactic

open Finset InformationTheory

-- Known class prevalence and proxy covariance suffice even without the proxy error rates.
example {ι : Type*} [Fintype ι] (f g : ι → ℝ) (k : ι → ι → ℝ) (anti : ∀ i j,k i j= -k j i)
    (s t a b : ℝ) (st : t<s) (ab : b<a) :
    let R := fun (x y : ι → ℝ) => ∑ i,∑ j,x i*y j*k i j
    let score := fun u v : ℝ => R (fun i => (1/2)*u*f i+(1-1/2)*v*g i)
      (fun i => (1/2)*(1-u)*f i+(1-1/2)*(1-v)*g i)
    let pos := fun u v : ℝ => (1/2)*u+(1-1/2)*v
    (1/2)*s*a+(1-1/2)*t*b-pos s t*pos a b=1/16 →
      score s t= -1/16 → score a b= -1/16 → R f g= -1/2 := by
  intro R score pos cov x y
  have h := (double_proxy_rank_recovery f g k anti (1/2) s t a b
    (by constructor <;> norm_num) st ab).2.2.2.2.2
  change R f g=(if score s t<0 then -1 else 1)*Real.sqrt (score s t*score a b/ _) at h
  rw [x,y,cov] at h
  norm_num [Real.sqrt_div] at h
  exact h.trans (by norm_num)
