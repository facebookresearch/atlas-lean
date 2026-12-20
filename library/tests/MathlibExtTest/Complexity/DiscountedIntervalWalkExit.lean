/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DiscountedIntervalWalkExit
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Filter
open scoped Topology

example (N j : ℕ) (hj : j ≤ N) :
    let u := (1/2:ℝ)
    let F := fun k : ℕ => Nat.rec (motive := fun _ => ℕ → ℝ)
      (fun j : ℕ => if j=0 ∨ j=N then (1:ℝ) else 0)
      (fun _ g j => if j=0 ∨ j=N then 1 else (4/5:ℝ)*(g (j-1)+g (j+1))/2) k
    Tendsto (fun k => F k j) atTop (𝓝 ((u^j+u^(N-j))/(1+u^N))) := by
  simpa only [show (2*(1/2:ℝ))/(1+(1/2:ℝ)^2)=4/5 by norm_num] using
    (discounted_interval_walk_exit N (1/2:ℝ) ⟨by norm_num,by norm_num⟩).2 j hj
