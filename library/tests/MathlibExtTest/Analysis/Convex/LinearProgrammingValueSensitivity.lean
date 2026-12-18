/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LinearProgrammingValueSensitivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Ineq

/-!
# Tests for the LP supporting-price inequality

For $0 \le x \le r$, compute the optima for objectives $2x$ and $-x$ independently,
including the singleton feasible set at $r = 0$ and the empty set at $r = -1$.
Then apply the public inequality to the corresponding optimal dual vectors.
-/

namespace LinearProgrammingValueSensitivityTest

open MathlibExt.Analysis.Convex.LPDuality
open scoped Matrix

private abbrev Feasible (r : ℝ) :=
  {x : Fin 1 → ℝ // 0 ≤ x ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x ≤ ![r]}

private noncomputable def value (c r : ℝ) : EReal :=
  ⨆ x : Feasible r, (↑((![c] : Fin 1 → ℝ) ⬝ᵥ x.val) : EReal)

private theorem feasible_iff {r : ℝ} {x : Fin 1 → ℝ} :
    (0 ≤ x ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x ≤ ![r]) ↔ 0 ≤ x 0 ∧ x 0 ≤ r := by
  simp [Pi.le_def, Fin.forall_fin_one]

-- The largest objective is attained at x = r, including at r = 0.
private theorem positive_value {r : ℝ} (hr : 0 ≤ r) : value 2 r = (↑(2 * r) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun x => EReal.coe_le_coe_iff.mpr ?_
    simpa [dotProduct] using mul_le_mul_of_nonneg_left (feasible_iff.mp x.property).2 (by norm_num :
      (0 : ℝ) ≤ 2)
  · let x : Feasible r := ⟨![r], feasible_iff.mpr ⟨hr, le_rfl⟩⟩
    exact le_iSup_of_le x (by simp [x, dotProduct])

example : value 2 2 = (↑(4 : ℝ) : EReal) ∧ value 2 3 = (↑(6 : ℝ) : EReal) ∧ value 2 0 = 0 := by
  constructor
  · calc
      value 2 2 = (↑(2 * 2 : ℝ) : EReal) := positive_value (by norm_num)
      _ = ↑(4 : ℝ) := by norm_num
  constructor
  · calc
      value 2 3 = (↑(2 * 3 : ℝ) : EReal) := positive_value (by norm_num)
      _ = ↑(6 : ℝ) := by norm_num
  · simpa using positive_value (r := 0) le_rfl

-- For r = -1 the inequalities 0 ≤ x and x ≤ -1 are incompatible.
private theorem infeasible_value : value 2 (-1) = ⊥ := by
  refine le_antisymm (iSup_le fun x => ?_) bot_le
  have hx := feasible_iff.mp x.property
  exact ((by norm_num : ¬ (0 : ℝ) ≤ -1) (hx.1.trans hx.2)).elim

-- For the negative objective, x = 0 is optimal and the resource constraint need not bind.
private theorem negative_value {r : ℝ} (hr : 0 ≤ r) : value (-1) r = 0 := by
  change value (-1) r = (↑(0 : ℝ) : EReal)
  apply le_antisymm
  · refine iSup_le fun x => EReal.coe_le_coe_iff.mpr ?_
    simpa [dotProduct] using neg_nonpos.mpr (feasible_iff.mp x.property).1
  · let x : Feasible r := ⟨![0], feasible_iff.mpr ⟨le_rfl, hr⟩⟩
    exact le_iSup_of_le x (by simp [x, dotProduct])

example : value (-1) 2 = 0 ∧ value (-1) 3 = 0 :=
  ⟨negative_value (by norm_num), negative_value (by norm_num)⟩

-- At b = 2, dual feasibility forces z ≥ 2, so y = 2 minimizes 2z.
private theorem tight_client (r : ℝ) : value 2 r ≤ value 2 2 + (↑(2 * (r - 2)) : EReal) := by
  have h := lp_value_le_add_optimal_dual_dot (1 : Matrix (Fin 1) (Fin 1) ℝ)
    ![2] ![2] ![2]
    ⟨![2], feasible_iff.mpr ⟨by norm_num, le_rfl⟩⟩
    ⟨4, fun x hx hAx => by
      have h₂ := mul_le_mul_of_nonneg_left (feasible_iff.mp ⟨hx, hAx⟩).2 (by norm_num :
        (0 : ℝ) ≤ 2)
      norm_num [dotProduct] at h₂ ⊢
      exact h₂⟩
    (by norm_num [Pi.le_def, Fin.forall_fin_one]) (by simp)
    (fun z _ hz => by
      have hz₂ : (2 : ℝ) ≤ z 0 := by simpa using hz 0
      have h₂ := mul_le_mul_of_nonneg_left hz₂ (by norm_num : (0 : ℝ) ≤ 2)
      simpa [dotProduct] using h₂) ![r]
  change value 2 r ≤ value 2 2 + (↑((![2] : Fin 1 → ℝ) ⬝ᵥ (![r] - ![2])) : EReal) at h
  simpa [dotProduct, Pi.sub_apply] using h

example : value 2 3 ≤ value 2 2 + (↑(2 : ℝ) : EReal) := by
  have h := tight_client 3
  rwa [show (2 : ℝ) * (3 - 2) = 2 by norm_num] at h

example : (⊥ : EReal) ≤ value 2 2 + (↑(-6 : ℝ) : EReal) := by
  have h := tight_client (-1)
  rwa [show (2 : ℝ) * (-1 - 2) = -6 by norm_num, infeasible_value] at h

-- With objective -x the minimum of the dual objective 2z is at y = 0.
example : value (-1) 3 ≤ value (-1) 2 := by
  have h := lp_value_le_add_optimal_dual_dot (1 : Matrix (Fin 1) (Fin 1) ℝ)
    ![2] ![-1] ![0]
    ⟨![0], feasible_iff.mpr ⟨le_rfl, by norm_num⟩⟩
    ⟨0, fun x hx _ => by simpa [dotProduct] using neg_nonpos.mpr (hx 0)⟩
    (by simp [Pi.le_def]) (by norm_num [Pi.le_def, Fin.forall_fin_one])
    (fun z hz _ => by
      simpa [dotProduct] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hz 0)) ![3]
  change value (-1) 3 ≤ value (-1) 2 + (↑((![0] : Fin 1 → ℝ) ⬝ᵥ (![3] - ![2])) : EReal) at h
  simpa [dotProduct] using h

end LinearProgrammingValueSensitivityTest
