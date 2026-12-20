/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OrderedTwoCenterQuantization
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- On three equally weighted atoms 0,1,2, a threshold can attain total loss 1/2.
-- Its loss is also certified against every code, even a nonmonotone reassignment.
example : let v : Fin 3 → ℝ := ![0, 1, 2]
    let risk := fun g : Fin 3 → ℝ => ∑ i, (v i-g i)^2
    ∃ a b : ℝ, a ≤ b ∧
      risk (fun x => if 2*v x ≤ a+b then a else b) ≤ 1/2 ∧
      ∀ (f : Fin 3 → Bool) (c : Bool → ℝ),
        risk (fun x => if 2*v x ≤ a+b then a else b) ≤ risk (c ∘ f) := by
  intro v risk
  obtain ⟨a,b,hab,h⟩ := ordered_two_center_quantization (fun _ : Fin 3 => (1:ℝ)) v
    (fun _ => zero_le_one)
  simp only [one_mul] at h
  refine ⟨a,b,hab,?_,h⟩
  let f : Fin 3 → Bool := ![false,false,true]
  let c := fun j : Bool => if j then (2:ℝ) else 1/2
  have e : risk (c ∘ f) = 1/2 := by norm_num [risk,v,c,f,Fin.sum_univ_three,Function.comp_def]
  exact (h f c).trans_eq e
