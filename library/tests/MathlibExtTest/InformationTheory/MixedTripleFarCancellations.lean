/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MixedTripleFarCancellations
import Mathlib.Tactic

open InformationTheory Set

-- Even a tenfold calibration window can miss two exact cancellations for equal stratum weights.
example : let J:=fun a b c : ℝ => (1/3)*a+(1-2*(1/3))*b+(1/3)*c
    let H:=fun p : ℝ=>p*(1-p)
    let D:=fun x t : ℝ=>let a:=x*t/(1+x*t); let b:=t/(1+t); let c:=t/(x+t)
      J (a*H a) (b*H b) (c*H c)/J (H a) (H b) (H c)-J a b c
    ∃ x∈Ioo (0:ℝ) (1/10),∃ t>10,1/t<1/10 ∧ D x 10>0 ∧ D x t=0 ∧ D x (1/t)=0 := by
  intro J H D; obtain ⟨x,xi,U,_,pos,_,t,ti,_,z,ref⟩:=mixed_triple_far_cancellations
    (1/3) 10 (by constructor <;> norm_num) (by norm_num)
  exact ⟨x,xi,t,ti.1,one_div_lt_one_div_of_lt (by norm_num) ti.1,pos,z,ref⟩
