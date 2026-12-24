/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IndependentParityReadouts
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (m : Fin 2 → ℝ) (hm : ∀ i,|m i|<1) (zero : m 0=0) :
    let A := fun j : Bool => if j then ({0,1} : Finset (Fin 2)) else {0}
    let s := fun b : Bool => if b then (1:ℝ) else -1
    let P := fun x : Fin 2 → Bool => ∏ i,(1+m i*s (x i))/2
    let Y := fun j (x : Fin 2 → Bool) => ∏ i∈A j,s (x i)
    (∀ B : Finset Bool,(∑ x,P x*(∏ j∈B,Y j x))=∏ j∈B,(∑ x,P x*Y j x)) → m 1=0 := by
  intro A s P Y h; have crit := (independent_parity_readouts m hm A).mp h
  have fair j (_ : j∈(univ : Finset Bool)) : ∃ i∈A j,m i=0 :=
    ⟨0,by cases j <;> simp [A],zero⟩
  obtain ⟨i,mi,odd⟩ := crit.1 univ univ_nonempty fair
  fin_cases i
  · have e : (univ.filter (fun j : Bool => (0 : Fin 2)∈A j))=univ :=
      filter_eq_self.mpr (fun j _ => by cases j <;> simp [A])
    change Odd ((univ.filter (fun j : Bool => (0 : Fin 2)∈A j)).card) at odd
    rw [e,card_univ,Fintype.card_bool] at odd; norm_num at odd
  · exact mi
