/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DeletionMarginalEntropyFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (hn : 0<n) (p : BoolCube n → ℝ) (pos : ∀ x,0<p x) (one : ∑ x,p x=1)
    (unbalanced : (∏ x with cubeChi n univ x=1,p x)≠(∏ x with cubeChi n univ x= -1,p x)) :
    ∃ b : BoolCube n → ℝ,(∀ x i,b x+b (flipCoord x i)=p x+p (flipCoord x i)) ∧
      -(∑ x,p x*log (p x)) < -(∑ x,b x*log (b x)) := by
  obtain ⟨b,ok,_,balance,all⟩ := deletion_marginal_entropy_fit hn p pos one
  have h := all p ⟨fun x => (pos x).le,one,fun _ _ => rfl⟩
  refine ⟨b,ok.2.2,h.2.1.lt_of_ne ?_⟩; intro eq; exact unbalanced ((h.2.2.1.mp eq) ▸ balance)
