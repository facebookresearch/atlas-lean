/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeDeletionMarginalInterval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (hn : 0 < n) (p : BoolCube n → ℝ) (pos : ∀ x,0<p x) (mass : (𝔼 x,p x)=1) :
    ∃ q : BoolCube n → ℝ,q≠p ∧ (∀ x,0≤q x) ∧ (𝔼 x,q x)=1 ∧
      ∀ x i,q x+q (flipCoord x i)=p x+p (flipCoord x i) := by
  obtain ⟨a,b,_,_,_,_,crit⟩ := cube_deletion_marginal_interval hn p (fun x => (pos x).le) mass
  have notUnique : ¬∀ q : BoolCube n → ℝ, ((∀ x,0≤q x) ∧ (𝔼 x,q x)=1 ∧
      ∀ x i,q x+q (flipCoord x i)=p x+p (flipCoord x i)) → q=p := by
    intro unique; exact (pos a).ne' (crit.mp unique).1
  obtain ⟨q,fail⟩ := not_forall.mp notUnique
  by_cases ok : (∀ x,0≤q x) ∧ (𝔼 x,q x)=1 ∧ ∀ x i,q x+q (flipCoord x i)=p x+p (flipCoord x i)
  · exact ⟨q,fun e => fail (fun _ => e),ok⟩
  · exact (fail (fun h => (ok h).elim)).elim
