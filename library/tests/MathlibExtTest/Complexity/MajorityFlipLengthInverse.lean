/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MajorityFlipLengthInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (n : ℕ) (p a : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (pa : 0 < a) :
    let f := fun j => a*((2*j+1).choose j : ℝ)*
      (p^j*(1-p)^(j+1)*p^2+p^(j+1)*(1-p)^j*(1-p)^2)
    (f (n+2),f (n+3),f (n+4))=(5/32,35/256,63/512) → n=0 ∧ p=1/2 ∧ a=1 := by
  intro f obs
  have h := majority_flip_length_inverse n 0 p (1/2) a 1 hp (by norm_num) pa (by norm_num)
  obtain ⟨eq,g,s⟩ := h.mp (by change (f (n+2),f (n+3),f (n+4))=_; rw [obs]; norm_num [Nat.choose])
  refine ⟨eq,?_,g⟩; rcases s with l|l <;> linarith only [l]
