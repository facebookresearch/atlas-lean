/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DerandomizedSquare
import MathlibExtTest.Combinatorics.RotationMap
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MathlibExtTest.Combinatorics.RotationMap RozenmanVadhan

namespace MathlibExtTest.Combinatorics.DerandomizedSquare

-- The small graph choosing a uniformly random label recovers the ordinary square bound,
-- even at μ = 0, where dividing by the small graph's parameter would fail.
example {V K : Type*} [Fintype V] [Fintype K] [Nonempty K] [DecidableEq V] [DecidableEq K]
    {G : RotationMap V K} {lam : ℝ} (hG : G.IsNDLambdaGraph lam) :
    let H : RotationMap K K := ⟨Prod.swap, Prod.swap_swap⟩
    (derandomized_square V K K G H).1.IsNDLambdaGraph (lam ^ 2) := by
  intro H
  have hH : H.IsNDLambdaGraph 0 := by
    refine ⟨le_rfl, fun x hx => ?_⟩
    have hz : H.adjMatrix.mulVec x = 0 := by
      funext i
      rw [adjMatrix_mulVec_apply]
      exact hx
    simp [hz]
  simpa using hG.derandomized_square hH zero_le_one

-- The mixed term improves the additive estimate 1/2 to 7/16.
example {V K L : Type*} [Fintype V] [Fintype K] [Fintype L] [Nonempty K] [Nonempty L]
    [DecidableEq V] [DecidableEq K] {G : RotationMap V K} {H : RotationMap K L}
    (hG : G.IsNDLambdaGraph (1 / 2)) (hH : H.IsNDLambdaGraph (1 / 4)) :
    (derandomized_square V K L G H).1.walkLambda ≤ 7 / 16 := by
  have h := (spectral_improvement hG hH (by norm_num) (by norm_num)).2.1
  norm_num at h ⊢
  exact h

-- A matching on the two labels has parameter one, so the bound is one.
example : (derandomized_square (Fin 5) Bool Unit cycle5 swap2).1.IsNDLambdaGraph 1 := by
  simpa using cycle5.isNDLambdaGraph_one.derandomized_square swap2.isNDLambdaGraph_one le_rfl

end MathlibExtTest.Combinatorics.DerandomizedSquare
