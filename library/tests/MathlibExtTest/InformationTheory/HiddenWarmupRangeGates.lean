/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HiddenWarmupRangeGates
import Mathlib.Tactic

open InformationTheory

-- The one-gate twins cannot also match after halving the range threshold.
example :
    let O := fun (h p : ℝ) (N : ℕ) (a b : ℝ) (k : ℕ) =>
      a+b*p^k*((N+k:ℝ)*h^(N+k-1)-(N+k-1:ℝ)*h^(N+k))
    ¬∃ a b c d : ℝ, 0<b ∧ 0<d ∧ ∀ k≤4,
      O ((1/2)/2) 1 3 a b k=O ((2/3)/2) (3/4) 2 c d k := by
  have h := @hidden_warmup_range_gates (1/2) (2/3) 1 (3/4) 3 2
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only
  rintro ⟨a,b,c,d,pb,pd,e⟩
  obtain ⟨B,D,bp,dp,eqn⟩ := h.2.2
  have falsehood := h.2.1.mp ⟨⟨0,B,0,D,bp,dp,fun k _ => eqn k⟩,⟨a,b,c,d,pb,pd,e⟩⟩
  omega
