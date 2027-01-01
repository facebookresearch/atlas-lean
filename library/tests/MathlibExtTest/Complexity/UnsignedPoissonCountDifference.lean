/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnsignedPoissonCountDifference
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Use the Poisson raw-moment (Touchard polynomial) recurrence for each
-- independent count. Expand their *difference* before folding at even order;
-- no symmetry of the signed difference is assumed.
example (a b : ℝ) :
    let T := fun (u : ℝ) (n : ℕ) => match n with
      | 0 => 1 | 1 => u | 2 => u^2+u | 3 => u^3+3*u^2+u
      | 4 => u^4+6*u^3+7*u^2+u | 5 => u^5+10*u^4+25*u^3+15*u^2+u
      | _ => u^6+15*u^5+65*u^4+90*u^3+31*u^2+u
    let F := fun k : ℕ => ∑ i∈range (k+1),(k.choose i:ℝ)*T a i*(-1)^(k-i)*T b (k-i)
    let s := a+b; let x := (a-b)^2
    (∀ u (j : Fin 6),T u (j.val+1)=u*(∑ i∈range (j.val+1),(j.val.choose i:ℝ)*T u i)) ∧
      F 2=s+x ∧ F 4=x^2+6*x*s+3*s^2+4*x+s ∧
      F 6=x^3+15*x^2*s+45*x*s^2+15*s^3+20*x^2+75*x*s+15*s^2+16*x+s := by
  intro T F s x; refine ⟨?_,?_,?_,?_⟩
  · intro u j; fin_cases j <;> norm_num [T,sum_range_succ,Nat.choose] <;> ring
  all_goals
    norm_num [F,T,s,x,sum_range_succ,Nat.choose]
    ring
