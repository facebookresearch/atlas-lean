/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CommutingMaskCalibration
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (g : Bool × Bool → ℝ) (c d : ℝ) :
    let v := fun (x : Bool) => if x then (1:ℝ) else -1
    let f := fun x : Bool × Bool => v x.1*(2+v x.2)
    let S := fun x : Bool × Bool => (!x.1,x.2); let T := fun x : Bool × Bool => (x.1,!x.2)
    let M := fun (s : Bool × Bool → Bool × Bool) (u : ℝ) (g : Bool × Bool → ℝ) x =>
      ((1+u)*g x+(1-u)*g (s x))/2
    M S c g=(fun x => f x/2) → M T d g=(fun x => v x.1*(2+v x.2/3)) →
      c=1/2 ∧ d=1/3 ∧ f=g := by
  intro v f S T M a b
  have h := commuting_mask_calibration S T (by rintro ⟨x,y⟩; cases x <;> rfl)
    (by rintro ⟨x,y⟩; cases y <;> rfl) (fun _ => rfl) f g (1/2) (1/3) c d (by norm_num)
    (true,true) (true,true) (by norm_num [S,T,f,v]) (by norm_num [S,T,f,v])
  have l : M S (1/2) f=M S c g := by rw [a]; funext ⟨x,y⟩; cases x <;> cases y <;> norm_num [M,S,f,v]
  have r : M T (1/3) f=M T d g := by rw [b]; funext ⟨x,y⟩; cases x <;> cases y <;> norm_num [M,T,f,v]
  obtain ⟨u,w,eq⟩ := h.mp ⟨l,r⟩; exact ⟨u.symm,w.symm,eq⟩
