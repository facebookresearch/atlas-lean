/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.DOOLoss
import CSLibExtTest.MachineLearning.OptimisticOptimization.AssumptionsTests
import CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the loss of DOO

The dyadic partition of `[0, 1)` with `K = 2`, the semi-metric `|x - y|`, `δ(h) = 2^{-h-1}` and
the constant `ν = 1` of its well-shaped cells, and a constant function `f`, locally smooth around
a maximizer: for every `d ≥ 0` and `C > 0` that satisfy the `1`-near-optimality condition up to
`δ(0) = 1/2` for `f`, every run of DOO has loss at most `δ(h(n))`. On a one-point space with
`K = 1` and `δ(h) = 2^{-h}`, where `d = 0` and `C = 1` satisfy the condition for every `f`,
`h(3) = 2`, every run with budget `3` has loss at most `δ(2)`, and runs exist for every budget.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.DOOLossTests

open Set Finset Cslib.MachineLearning.OptimisticOptimization
open CSLibExtTest.MachineLearning.OptimisticOptimization
open CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests

/-! ## The dyadic partition of `[0, 1)` -/

/-- On a nonempty type, a constant function is locally smooth around a maximizer with respect to
every semi-metric. -/
theorem const_isLocallySmoothAroundMax {Y : Type*} [Nonempty Y] (ℓ : SemiMetric Y) (c : ℝ) :
    IsLocallySmoothAroundMax ℓ (fun _ ↦ c) :=
  ⟨Classical.arbitrary Y, fun x ↦ ⟨le_rfl, by simpa using ℓ.nonneg x _⟩⟩

/-- On the dyadic partition with `|x - y|` and `δ(h) = 2^{-h-1}`, for a constant function `f` and
every `d ≥ 0` and `C > 0` that satisfy the `1`-near-optimality condition up to `1/2` for `f`,
every run of DOO with budget `n` has loss at most `δ(h(n))`. -/
example (c : ℝ) {d C : ℝ}
    (hcond : NearOptimalityCondition absDist (fun _ ↦ c) 1 (halfLength 0) d C)
    (hd : 0 ≤ d) (hC : 0 < C) {n : ℕ} {e : ℕ → Node 2} {r : Node 2}
    (hrun : dyadic.IsDOORun (fun _ ↦ c) halfLength n e r) :
    ∃ hn, IsLeast {h : ℕ | (n : ℝ) ≤ C * ∑ l ∈ range (h + 1), Real.rpow (halfLength l) (-d)} hn ∧
      loss (fun _ ↦ c) (dyadic.center r.1 r.2) ≤ halfLength hn :=
  hrun.exists_isLeast_and_loss_le (const_isLocallySmoothAroundMax absDist c)
    dyadic_boundsDiameters dyadic_wellShaped hcond hd hC

/-! ## A one-point space

The partition `unitPartition` of `Unit` with `K = 1` and its semi-metric `unitMetric`, from the
tests of the number of near-optimal cells. -/

/-- `δ(h) = 2^{-h}`. -/
noncomputable def δ (h : ℕ) : ℝ := 1 / 2 ^ h

theorem δ_pos (h : ℕ) : 0 < δ h := by
  unfold δ
  positivity

/-- `δ(h) = 2^{-h}` bounds the diameters of the cells of `unitPartition`: it is positive and
nonincreasing, and the semi-metric vanishes on `Unit`, a point. -/
theorem δ_boundsDiameters : unitPartition.BoundsDiameters unitMetric δ := by
  refine ⟨δ_pos, fun h ↦ ?_, fun h i x _ ↦ ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  · rw [Subsingleton.elim x (unitPartition.center h i), SemiMetric.apply_self]
    exact (δ_pos h).le

/-- With `d = 0` and `C = 1`, `h(3) = 2`: `3 ≤ 1 * ∑_{l=0}^{h} δ(l)^0 = h + 1` exactly when
`h ≥ 2`. -/
theorem isLeast_three :
    IsLeast {h : ℕ | ((3 : ℕ) : ℝ) ≤ 1 * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-0)} 2 := by
  have hsum : ∀ h : ℕ, ∑ l ∈ range (h + 1), Real.rpow (δ l) (-0) = h + 1 := fun h ↦ by
    simp
  refine ⟨?_, fun h hh ↦ ?_⟩
  · simp only [mem_ofPred_eq, hsum]
    norm_num
  · simp only [mem_ofPred_eq, hsum, one_mul] at hh
    have : (2 : ℝ) ≤ h := by push_cast at hh; linarith
    exact_mod_cast this

/-- Every run of DOO with budget `3` on the one-point space has loss at most `δ(2) = 1/4`, for
every `f`. -/
example (f : Unit → ℝ) {e : ℕ → Node 1} {r : Node 1}
    (hrun : unitPartition.IsDOORun f δ 3 e r) : loss f (unitPartition.center r.1 r.2) ≤ δ 2 := by
  have hf : IsLocallySmoothAroundMax unitMetric f :=
    ⟨(), fun x ↦ by rw [Subsingleton.elim x ()]; simp⟩
  obtain ⟨hn, hleast, hle⟩ := hrun.exists_isLeast_and_loss_le hf δ_boundsDiameters
    (unit_wellShaped δ 1) ((unit_nearOptimalityCondition f).mono (by norm_num [δ])) le_rfl
    one_pos
  rwa [hleast.unique isLeast_three] at hle

/-- For every `f` and every budget `n`, in particular the budget `3` above, a run of DOO exists,
so the preceding bound is not vacuous. -/
example (f : Unit → ℝ) (n : ℕ) : ∃ e r, unitPartition.IsDOORun f δ n e r :=
  HierarchicalPartition.exists_isDOORun unitPartition f δ n

end CSLibExtTest.MachineLearning.OptimisticOptimization.DOOLossTests
