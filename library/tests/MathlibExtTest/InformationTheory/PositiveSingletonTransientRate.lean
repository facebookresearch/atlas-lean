/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PositiveSingletonTransientRate
import Mathlib.Tactic

open InformationTheory Set

-- Half and one third retention may share an actual peak over the first three exposures.
example : let F := fun r b a h : ℝ => fun n : ℕ => b+(a+(n:ℝ)*h)*r^n
    ∃ b>0,∃ B>0,∃ a>0,∃ A>0,∃ h>0,∃ H>0,
      (∀ n≤2,F (1/2) b a h n=F (1/3) B A H n) ∧ F (1/2) b a h 3≠F (1/3) B A H 3 := by
  intro F
  obtain ⟨pin,b,Bp⟩ := positive_singleton_transient_rate (1/2) (1/3)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
  obtain ⟨bp,B,Bpos,a,ap,A,Ap,h,hp,H,Hp,reads,_,_⟩ := Bp
  refine ⟨b,bp,B,Bpos,a,ap,A,Ap,h,hp,H,Hp,reads,?_⟩; intro eq
  have impossible := pin b a h B A H hp Hp (by
    intro n hn; by_cases small : n≤2
    · exact reads n small
    · have three : n=3 := by omega
      simpa only [three] using eq)
  norm_num at impossible
