/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnusedMiddleSymbolFrontier
import Mathlib.Tactic

open InformationTheory

-- At swap probability 3/4 every real decoder incurs centered loss at least -5/32.
example (a l m r : ℝ) (ai : a ∈ Set.Icc (0 : ℝ) 1) :
    let C := fun x y z : ℝ => a/2*(x^2+z^2)+(1-a)*y^2-a*(2-a)/2*(z-x);
    -(5/32:ℝ) ≤ (1/4)*C l m r+(3/4)*max (C m l r) (C l r m) := by
  intro C
  have h := (unused_middle_symbol_frontier (3/4) (by constructor <;> norm_num)).mpr
    (by norm_num) a ai l m r
  norm_num at h ⊢
  exact h
