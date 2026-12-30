/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.KellyLearners
import Mathlib.Tactic

/-!
# Tests for learners in the lottery contest

* With two players, the efforts $(1/4, 1/4)$ form a pure Nash equilibrium in which each player earns
  $1/4$, and the efforts $(1/2, 1/2)$ do not.
* With three players, the equilibrium effort is $2/9$.
* With two players, every coarse correlated equilibrium with integrable efforts has both efforts
  equal to $1/4$ almost surely, and every coarse correlated $1/32$-equilibrium with integrable
  efforts has mean total effort in $[9/32, 25/32]$.

The examples on coarse correlated equilibria assume a probability law with integrable efforts and
the equilibrium property; every other hypothesis is proved.
-/

open MeasureTheory
open scoped NNReal
open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.KellyLearners
open Kelly

namespace MathlibExtTest.GameTheory.MechanismDesign.KellyLearners

-- With two players, the efforts (1/4, 1/4) form a pure Nash equilibrium paying 1/4 each.
example : (contest 2).IsPriceAnticipatingEquilibrium (fun _ => 1 / 4) ∧
    ∀ j, (contest 2).payoff (fun _ => 1 / 4) j = 1 / 4 := by
  have h := isPriceAnticipatingEquilibrium_iff (n := 2) le_rfl (fun _ => 1 / 4)
  have hb : ∀ j : Fin 2, (((fun _ => (1 / 4 : ℝ≥0)) j : ℝ≥0) : ℝ) = ((2 : ℕ) - 1) / (2 : ℕ) ^ 2 :=
    fun j => by norm_num
  refine ⟨h.1.2 hb, fun j => ?_⟩
  rw [h.2 hb j]
  norm_num

-- With two players, the efforts (1/2, 1/2) do not form a pure Nash equilibrium.
example : ¬ (contest 2).IsPriceAnticipatingEquilibrium (fun _ => 1 / 2) := by
  intro h
  have := ((isPriceAnticipatingEquilibrium_iff (n := 2) le_rfl (fun _ => 1 / 2)).1.1 h) 0
  norm_num at this

-- With three players, the equilibrium effort is 2/9.
example (b : Fin 3 → ℝ≥0) :
    (contest 3).IsPriceAnticipatingEquilibrium b ↔ ∀ j, (b j : ℝ) = 2 / 9 := by
  rw [(isPriceAnticipatingEquilibrium_iff (n := 3) (by norm_num) b).1]
  norm_num

-- With two players, every coarse correlated equilibrium has both efforts equal to 1/4.
example {μ : Measure (Fin 2 → ℝ≥0)} [IsProbabilityMeasure μ]
    (hint : ∀ j, Integrable (fun b : Fin 2 → ℝ≥0 => (b j : ℝ)) μ)
    (hcce : ∀ j (w : ℝ≥0), ∫ b, (contest 2).payoff (Function.update b j w) j ∂μ ≤
      ∫ b, (contest 2).payoff b j ∂μ) :
    ∀ᵐ b ∂μ, ∀ j, (b j : ℝ) = 1 / 4 := by
  filter_upwards [ae_eq_of_isCCE le_rfl hint hcce] with b hb j
  rw [hb j]
  norm_num

-- With two players and ε = 1/32, the mean total effort lies in [9/32, 25/32].
example {μ : Measure (Fin 2 → ℝ≥0)} [IsProbabilityMeasure μ]
    (hint : ∀ j, Integrable (fun b : Fin 2 → ℝ≥0 => (b j : ℝ)) μ)
    (hcce : ∀ j (w : ℝ≥0), ∫ b, (contest 2).payoff (Function.update b j w) j ∂μ ≤
      ∫ b, (contest 2).payoff b j ∂μ + 1 / 32) :
    9 / 32 ≤ ∫ b, totalBid b ∂μ ∧ ∫ b, totalBid b ∂μ ≤ 25 / 32 := by
  have h := abs_sqrt_sub_le le_rfl hint (by norm_num) hcce
  have he : √(((2 : ℕ) - 1) * (1 / 32 : ℝ) / (2 : ℕ)) = 1 / 8 := by
    rw [show ((2 : ℕ) - 1) * (1 / 32 : ℝ) / (2 : ℕ) = (1 / 8) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [he, abs_le] at h
  have hM0 : 0 ≤ ∫ b, totalBid b ∂μ := integral_nonneg fun b => totalBid_nonneg b
  set M := ∫ b, totalBid b ∂μ
  have hs : √(((2 : ℕ) - 1) * M / (2 : ℕ)) = √(M / 2) := by norm_num
  have hc : (((2 : ℕ) : ℝ) - 1) / (2 : ℕ) = 1 / 2 := by norm_num
  rw [hs, hc] at h
  have h1 : 3 / 8 ≤ √(M / 2) := by linarith [h.1]
  have h2 : √(M / 2) ≤ 5 / 8 := by linarith [h.2]
  have hsq := Real.sq_sqrt (show 0 ≤ M / 2 by positivity)
  constructor <;> nlinarith [Real.sqrt_nonneg (M / 2)]

end MathlibExtTest.GameTheory.MechanismDesign.KellyLearners
