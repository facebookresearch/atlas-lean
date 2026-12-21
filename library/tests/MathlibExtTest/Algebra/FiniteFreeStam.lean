/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.FiniteFreeStam

/-!
# Tests for the finite free Stam inequality

These examples use the public proposition and specialize the inequality to a repeated-root input.
-/

open Polynomial MathlibExt.Algebra.FiniteAdditiveConvolutionWanted

example : fourPropAll := fourPropAll_holds

example (p : ℝ[X]) (hp : p.degree = 4) (hr : p.roots.card = 4) (hm : p.Monic) :
    1 / Phi p ≤ 1 / Phi (finiteAdditiveConvolution 4 p (X ^ 4)) := by
  have h := fourPropAll_holds p (X ^ 4) 4 hp hr (by simp) (by simp) hm (monic_X.pow 4)
  exact (le_self_add.trans h)
