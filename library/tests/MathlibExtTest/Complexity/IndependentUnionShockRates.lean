/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IndependentUnionShockRates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (h : Finset (Fin n) → ℝ) (pos : ∀ S,0<h S) (unit : h univ=1) :
    let C := fun (r : Finset (Fin n) → ℝ) (S : Finset (Fin n)) =>
      ∑ A : Finset (Finset (Fin n)),if ∀ T∈A,T⊆S then
        (∏ T : Finset (Fin n),if T∈A then 1-Real.exp (-r T) else Real.exp (-r T)) else 0
    let ok := fun r => r ∅=0 ∧ (∀ T,0≤r T) ∧ ∀ S,C r S=h S
    ∀ a b,ok a → ok b → a=b := by
  intro C ok a b ha hb; obtain ⟨r,_,_,_,unique⟩ := independent_union_shock_rates h pos unit
  exact ((unique a).mp ha).1.trans ((unique b).mp hb).1.symm
