/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.PureBirthCounterMomentRigidity
public meta import CSLibExt.Algorithms.Lean.Probability.PureBirthCounterMomentRigidity

import Mathlib.Tactic
open BirthCount
private def p (i : Nat) : ℚ := if i=0 then 1 else 1/2
private def reading (i : Nat) : ℚ := if i=0 then 0 else if i=1 then 1 else 3
#guard mean p 2 reading 0 == 2
#guard mean p 2 (fun i => (reading i)^2) 0 == 5
-- A prefix with means n and variances n(n−1)/2 through tick 2 forces the hazard
-- at level one to be one half.
example (r f : Nat → ℚ) (pr : ∀ i,0<r i ∧ r i≤1)
    (h : ∀ n≤2,mean r n f 0=n)
    (v : ∀ n≤2,mean r n (fun i => f i^2) 0-(mean r n f 0)^2=(n:ℚ)*(n-1)/2) : r 1=1/2 := by
  have law := rigidity 2 r f pr 1 0 h (by intro n hn; simpa using v n hn)
  have z := law.2 0 (by decide); have o := law.2 1 (by decide)
  have one : f 1=1 := by have := z.1; simp [law.1] at this; exact this
  have eq := o.2; rw [one] at eq; linarith
