/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoBitRootDivisibilityCutoff
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Convolve the two-bit mask distribution itself on the xor group, rather than
-- assuming the power rule for Fourier means. The second step fills the absent cell.
example :
    let p := (![3/4,1/8,1/8,0] : Fin 4 → ℚ)
    let c := fun z : Fin 4 => ∑ i,p i*p (i ^^^ z)
    (∀ i,0<c i) ∧ (∑ i,c i)=1 ∧ c 0+c 1-c 2-c 3=(3/4)^2 ∧
      c 0-c 1+c 2-c 3=(3/4)^2 ∧ c 0-c 1-c 2+c 3=(1/2)^2 := by
  intro p c; constructor
  · intro i; fin_cases i <;> norm_num [c,p,Fin.sum_univ_succ,Fin.xor]
  · norm_num [c,p,Fin.sum_univ_succ,Fin.xor]

-- Walsh means of arbitrary one-step masks multiply under actual xor convolution.
example (p q : Fin 4 → ℝ) :
    let K := fun z : Fin 4 => ∑ i,p i*q (i ^^^ z)
    let W := fun (v : Fin 4 → ℝ) => (v 0+v 1-v 2-v 3,v 0-v 1+v 2-v 3,v 0-v 1-v 2+v 3)
    W K=((W p).1*(W q).1,(W p).2.1*(W q).2.1,(W p).2.2*(W q).2.2) := by
  intro K W; norm_num [K,W,Fin.sum_univ_succ,Fin.xor,Prod.mk.injEq]; exact ⟨by ring,by ring,by ring⟩
