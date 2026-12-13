/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BootstrapMajorityBankSpectrum
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Fully enumerate both layers: first the random five-vote bank, then the
-- resampled jury. Its three- and five-vote improvements agree with a pair
-- of geometric modes, not in general the improvement of a fixed coin at the
-- parent mean (at p = 1/2 both improvements are zero).
example (p : ℝ) :
    let B := fun (m i : ℕ) (t : ℝ) => (m.choose i:ℝ)*t^i*(1-t)^(m-i)
    let win := fun n x => ∑ j∈range (n+1),if n<2*j then B n j x else 0
    let read := fun n => ∑ i∈range 6,B 5 i p*win n ((i:ℝ)/5)
    let a := (B 5 3 p-B 5 2 p)/5; let b := 3*(B 5 4 p-B 5 1 p)/5
    read 1=p ∧ read 3-read 1=a*(6/25)+b*(4/25) ∧
      read 5-read 3=3*(a*(6/25)^2+b*(4/25)^2) := by
  intro B win read a b; refine ⟨?_,?_,?_⟩ <;>
    norm_num [read,win,a,b,B,sum_range_succ,Nat.choose] <;> ring

-- At only three bank members the bias and a strictly interior gain really
-- can be traded at *every* normalized improvement: there is just one
-- interior squared magnitude. The always-unanimous banks contribute zero.
example (j : ℕ) :
    let power := fun (p : ℚ) => ∑ i∈range 4,(3:ℕ).choose i*p^i*(1-p)^(3-i)*
      (2*(i:ℚ)/3-1)*(4*((i:ℚ)/3)*(1-i/3))^(j+1)
    (1/2)*power (3/4)=(81/128)*power (2/3) := by
  intro power; norm_num [power,sum_range_succ,Nat.choose,pow_succ]; ring
