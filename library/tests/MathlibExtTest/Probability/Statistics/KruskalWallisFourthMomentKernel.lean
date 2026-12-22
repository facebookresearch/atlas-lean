/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.KruskalWallisFourthMomentKernel

open MathlibExt.Probability.Statistics.KruskalWallis
open MathlibExt.Probability.Statistics.ExchangeableQuadraticForm

-- Interlaced pairs exercise a nonadjacent equality partition at N=2.
example :
    let y : Fin 2 → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - 3 / 2
    permAverage (fun σ => y (σ 0) * y (σ 1) * y (σ 0) * y (σ 1)) = 1 / 16 := by
  have h := centered_rank_fourth_moment_kernel (N := 2) (by decide) 0 1 0 1
  norm_num [fourthMomentKernel] at h ⊢
  exact h

-- The repeated middle index gives the three-distinct pattern at N=3.
example :
    let y : Fin 3 → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - 2
    permAverage (fun σ => y (σ 0) * y (σ 1) * y (σ 2) * y (σ 1)) = 0 := by
  have h := centered_rank_fourth_moment_kernel (N := 3) (by decide) 0 1 2 1
  norm_num [fourthMomentKernel] at h ⊢
  exact h

-- A separated singleton exercises the 3+1 pattern and its negative moment.
example :
    let y : Fin 4 → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - 5 / 2
    permAverage (fun σ => y (σ 0) * y (σ 1) * y (σ 0) * y (σ 0)) = -(41 / 48) := by
  have h := centered_rank_fourth_moment_kernel (N := 4) (by decide) 0 1 0 0
  norm_num [fourthMomentKernel] at h ⊢
  exact h

#print axioms centered_rank_fourth_moment_kernel
