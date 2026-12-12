/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConditionalCountContrastInformation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (w b : I → ℝ) (pw : ∀ i,0<w i)
    (distinct : Function.Injective w) (a d : ℝ) :
    let W := fun S : Finset I => ∏ i∈S,w i
    let E := fun (g : Finset I → ℝ) => (∑ S,W S*g S)/(∑ S,W S)
    let Y := fun S : Finset I => ∑ i∈S,b i
    let L := fun k => (univ : Finset I).powersetCard k
    let m := fun k => (∑ S∈L k,W S*Y S)/(∑ S∈L k,W S)
    E (fun S => (Y S-(a+d*(S.card:ℝ)))^2)=E (fun S => (Y S-m S.card)^2) →
      a=0 ∧ ∀ i,b i=d := by
  intro W E Y L m eq
  obtain ⟨z,classes⟩ := ((conditional_count_contrast_information w b pw).2 a d).mp eq
  refine ⟨z,?_⟩; intro i; have e := classes (w i) (mem_image.mpr ⟨i,mem_univ i,rfl⟩)
  have only : univ.filter (fun j => w j=w i)={i} := by ext j; simp [distinct.eq_iff]
  simpa [only] using e
