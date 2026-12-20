/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MissingWalshDensityMoment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (T : Finset (Fin n)) (ne : T.Nonempty) (c : Finset (Fin n) → ℝ) (c0 : c ∅=1) :
    let P := fun x => ∑ S : Finset (Fin n), (if S=T then 0 else c S)*cubeChi n S x
    ∃ a b : BoolCube n, ∀ t : ℝ, -P a ≤ t → t ≤ P b → ∃ g : BoolCube n → ℝ,
      (∀ x,0 ≤ g x) ∧ (𝔼 x,g x)=1 ∧ boolFourierCoeff n g T=t := by
  obtain ⟨a,b,_,_,_,_,h⟩ := missing_walsh_density_moment T ne c c0
  intro P; refine ⟨a,b,?_⟩; intro t l u
  obtain ⟨g,nn,m,coeff,_⟩ := (h t).1.mpr ⟨l,u⟩; exact ⟨g,nn,m,coeff⟩
