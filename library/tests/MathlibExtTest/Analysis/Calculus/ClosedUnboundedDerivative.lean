/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.ClosedUnboundedDerivative

open Set Filter Topology

-- Uniform limits of pairs `(fₙ, fₙ')` are again of the form `(f, f')`.
example (p : ℕ → C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) (q : C(Icc (0 : ℝ) 1, ℝ) ×
    C(Icc (0 : ℝ) 1, ℝ)) (hp : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (IccExtend zero_le_one (p n).1) (IccExtend zero_le_one (p n).2 x) (Icc 0 1) x)
    (hlim : Tendsto p atTop (𝓝 q)) :
    ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (IccExtend zero_le_one q.1)
      (IccExtend zero_le_one q.2 x) (Icc 0 1) x :=
  ClosedUnboundedDerivative.isClosed_graph_and_not_bounded.1.mem_of_tendsto hlim
    (Eventually.of_forall hp)

-- Some continuously differentiable `f` has `‖f'‖ > 100 ‖f‖`.
example : ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ), (∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (IccExtend zero_le_one p.1) (IccExtend zero_le_one p.2 x) (Icc 0 1) x) ∧
      100 * ‖p.1‖ < ‖p.2‖ := by
  by_contra h
  push Not at h
  exact ClosedUnboundedDerivative.isClosed_graph_and_not_bounded.2 ⟨100, h⟩
