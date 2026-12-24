/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusThirtyRamifiedClassesFormTheKleinFourGroup

open MetaMathlibExt NumberField Ideal Module
open scoped nonZeroDivisors

example {K : Type*} [Field K] [NumberField K] (h : finrank ℚ K = 2) (s : 𝓞 K)
    (hs : s ^ 2 = -30) : classNumber K = 4 ∧
      ∃ a b c : (Ideal (𝓞 K))⁰, a.val.IsPrime ∧ b.val.IsPrime ∧ c.val.IsPrime ∧
        a.val*b.val*c.val=span {s} ∧ ClassGroup.mk0 a * ClassGroup.mk0 b = ClassGroup.mk0 c := by
  obtain ⟨a,b,c,_,_,_,pa,pb,pc,_,_,_,T,C,_,_,_,_,_,_,xy,_⟩ :=
    minus_thirty_ramified_classes_form_the_klein_four_group h s hs
  exact ⟨C,a,b,c,pa,pb,pc,T,xy⟩
