/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.RegularPathExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

open RegularPathExtension Set

-- Starting at the left endpoint integrates over a zero-length interval.
example (γ : ℝ → ℝ) : tangentExtension (a := -1) (b := 2) (by norm_num) γ (-1) = γ (-1) := by
  simp [tangentExtension]

-- The right tangent to t² at 1 has height 3 at t=2, not the continued quadratic value 4.
-- At the other end the tangent is stationary, which is allowed in the general theorem.
example : let G := tangentExtension (a := (0 : ℝ)) (b := 1) zero_le_one (fun t : ℝ => t ^ 2)
    G (-1) = 0 ∧ G 2 = 3 ∧ deriv G 1 = 2 := by
  have hγ : ContDiffOn ℝ 1 (fun t : ℝ => t ^ 2) (Icc 0 1) := by fun_prop
  obtain ⟨-, -, hd, hl, hr⟩ := tangentExtension_spec zero_lt_one hγ
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      derivWithin (fun u : ℝ => u ^ 2) (Icc 0 1) t = 2 * t := by
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  refine ⟨?_, ?_, ?_⟩
  · rw [hl _ (by norm_num), hv _ (by norm_num)]; norm_num
  · rw [hr _ (by norm_num), hv _ (by norm_num)]; norm_num
  · rw [(hd 1).deriv]; simpa using hv 1 (by norm_num)

-- Obtain one regular extension of the diagonal linear path, with the widened interval containing
-- the left endpoint as an interior point and nonzero ambient derivative there.
example : ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℝ → Fin 2 → ℝ,
    ContDiffOn ℝ 1 G (Ioo (-ε) (1 + ε)) ∧ G 0 = 0 ∧ deriv G 0 ≠ 0 := by
  let γ := fun t : ℝ => fun _ : Fin 2 => t
  have hγ : ContDiffOn ℝ 1 γ (Icc 0 1) := by dsimp [γ]; fun_prop
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : derivWithin γ (Icc 0 1) t ≠ 0 := by
    have hd : HasDerivAt γ (fun _ : Fin 2 => (1 : ℝ)) t := hasDerivAt_pi.mpr fun _ => hasDerivAt_id' _
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    intro h; have := congrFun h 0; norm_num at this
  obtain ⟨ε, hε, G, heq, hC, hvel⟩ := exists_regular_extension zero_lt_one hγ hreg
  refine ⟨ε, hε, G, by simpa using hC, heq (show (0 : ℝ) ∈ Icc 0 1 by norm_num), ?_⟩
  exact hvel 0 ⟨by linarith, by linarith⟩
