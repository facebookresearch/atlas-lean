/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LacunaryIrrationalAvoidance

open MathlibExt.NumberTheory.LacunaryIrrationalNotDenseErdosProblem464Wanted

-- In particular this applies to the binary lacunary sequence.
example : ∃ θ : ℝ, Irrational θ ∧ ¬ Set.Icc (0 : ℝ) (1 / 2) ⊆
    closure (Set.range fun k : ℕ => |θ * (2 ^ k : ℕ) - round (θ * (2 ^ k : ℕ))|) := by
  apply lacunaryIrrationalNotDense_holds (fun k : ℕ => 2 ^ k) (fun _ => by positivity)
  exact ⟨1, by norm_num, fun k => by norm_num [pow_succ, mul_comm]⟩
