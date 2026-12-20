/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoDrawQuadraticFooling
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {R : Type*} [Fintype R] [Nonempty R] (gen : R → BoolCube n) (S : Finset (Fin n))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (bias : ∀ U : Finset (Fin n), U.Nonempty → |𝔼 r, cubeChi n U (gen r)| ≤ ε) :
    |(𝔼 r, 𝔼 s, cubeChi n S (cubeMul (gen r) (gen s))) - (𝔼 x, cubeChi n S x)| ≤
      3 * Real.sqrt ε := by
  apply two_draw_quadratic_fooling gen _ (cubeChi_eq_one_or_neg_one S) _ h0 h1 bias
  intro u v
  refine ⟨decide (cubeChi n S u = cubeChi n S v),∅,?_⟩
  intro x; rcases cubeChi_eq_one_or_neg_one S u with hu|hu <;>
    rcases cubeChi_eq_one_or_neg_one S v with hv|hv <;>
    rcases cubeChi_eq_one_or_neg_one S x with hx|hx <;> norm_num [cubeChi_cubeMul,hx,hu,hv]
