/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoAxisCircleFolds
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Function

example :
    (∀ p q : ℤ → ℝ,Periodic p 12 → Periodic q 12 → (∀ x,0<p x) → (∀ x,0<q x) →
      (∀ x,p x+p (-x)=q x+q (-x)) → (∀ x,p x+p (2-x)=q x+q (2-x)) → p=q) ∧
    ¬(∀ p q : ℤ → ℝ,Periodic p 12 → Periodic q 12 → (∀ x,0<p x) → (∀ x,0<q x) →
      (∀ x,p x+p (-x)=q x+q (-x)) → (∀ x,p x+p (3-x)=q x+q (3-x)) → p=q) := by
  constructor
  · intro p q pn qn pp pq a b
    apply (two_axis_circle_folds 12 2).2.mpr (by decide) p q pn qn pp pq
    exact ⟨funext (by simpa only [zero_sub] using a),funext b⟩
  · intro all; apply (by decide : ¬((Nat.gcd 12 3:ℤ)∣(2:ℤ)))
    apply (two_axis_circle_folds 12 3).2.mp
    intro p q pn qn pp pq h; apply all p q pn qn pp pq
    · intro x; simpa only [zero_sub] using congrFun h.1 x
    · exact fun x => congrFun h.2 x
