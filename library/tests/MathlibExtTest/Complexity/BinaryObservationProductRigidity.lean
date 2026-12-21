/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryObservationProductRigidity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 2 → Bool) (w : Fin 2 → Bool → ℝ) (pos : ∀ i t,0<w i t)
    (both : ∀ i : Fin 2,∃ x y : BoolCube 2,x i=y i ∧ f x≠f y) :
    ¬∀ b : Bool,∃ (s : ℝ) (g : Fin 2 → Bool → ℝ),0≤s ∧ (∀ i v,0≤g i v) ∧
      ∀ x,(if f x=b then ∏ i,w i (x i) else 0)=s*∏ i,g i (x i) := by
  intro h; rcases (binary_observation_product_rigidity f w pos).mp h with ⟨b,c⟩|⟨i,v,c⟩
  · obtain ⟨x,y,_,ne⟩ := both 0; exact ne ((c x).trans (c y).symm)
  · obtain ⟨x,y,eq,ne⟩ := both i; exact ne (by rw [c x,c y,eq])
