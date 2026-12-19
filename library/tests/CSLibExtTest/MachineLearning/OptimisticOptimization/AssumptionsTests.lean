/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions
public import CSLibExtTest.MachineLearning.OptimisticOptimization.HierarchicalPartitionTests
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the assumptions of deterministic optimistic optimization

The dyadic partition of `[0, 1)` with `K = 2` and the semi-metric `|x - y|`: the function
`δ(h) = 2^{-h-1}` bounds the diameters of the cells, and the cells are well shaped for `δ` with
constant `ν = 1`. For the semi-metric `|x - y|` on `ℝ`, the function `-|x|` is locally smooth
around its maximizer `0`, while a function that jumps down from its maximum at `0` is not. The
`ε`-optimal points of `-|x|` are those with `|x| ≤ ε`, and there are none for `ε < 0`. On a
finite type, `d = 0` and `C` the number of points satisfy the near-optimality condition, and the
near-optimality dimension is `0`. On two points at distance `1`, with a constant objective and
`ε₀ = d = C = 1`, the disjointness of the balls decides the condition: it fails for `η = 1`, as
the balls of radius `1` are disjoint singletons, and holds for `η = 2`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open Set Cslib.MachineLearning.OptimisticOptimization

/-! ## The dyadic partition of `[0, 1)` -/

-- The semi-metric, `δ`, the bounded diameters and the well-shaped cells are public, for the tests
-- of near-optimal cells; the value of the semi-metric and `two_pow_mul_halfLength` are public too,
-- for the tests of the loss of StoSOO.

/-- The semi-metric `ℓ(x, y) = |x - y|` on `[0, 1)`. -/
public noncomputable def absDist : SemiMetric (Ico (0 : ℝ) 1) where
  toFun x y := |(x : ℝ) - y|
  nonneg' _ _ := abs_nonneg _
  symm' _ _ := abs_sub_comm _ _
  eq_zero_iff' x y := by rw [abs_eq_zero, sub_eq_zero, Subtype.ext_iff]

public theorem absDist_apply (x y : Ico (0 : ℝ) 1) : absDist x y = |(x : ℝ) - y| := by
  rfl

/-- `δ(h) = 2^{-h-1}`, half the length of the dyadic intervals of depth `h`. -/
public noncomputable def halfLength (h : ℕ) : ℝ := 1 / 2 ^ (h + 1)

/-- In the coordinates of depth `h`, the center of the cell `(h, i)` is `i + 1/2` and the
distance to it is multiplied by `2^h`. -/
theorem two_pow_mul_absDist (h : ℕ) (i : Fin (2 ^ h)) (x : Ico (0 : ℝ) 1) :
    2 ^ h * absDist (dyadic.center h i) x = |(2 * i + 1) / 2 - 2 ^ h * (x : ℝ)| := by
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [absDist_apply, dyadic_center, ← two_pow_mul_dyadicCenter, ← mul_sub, abs_mul,
    abs_of_pos h2]

/-- A point lies in the dyadic cell `(h, i)` when `i ≤ 2^h x < i + 1`. -/
theorem mem_dyadic_cell_iff (h : ℕ) (i : Fin (2 ^ h)) (x : Ico (0 : ℝ) 1) :
    x ∈ dyadic.cell h i ↔ (i : ℝ) ≤ 2 ^ h * x ∧ 2 ^ h * (x : ℝ) < i + 1 := by
  rw [dyadic_cell, mem_preimage, mem_Ico, div_le_iff₀ (by positivity),
    lt_div_iff₀ (by positivity), mul_comm (x : ℝ)]

public theorem two_pow_mul_halfLength (h : ℕ) : (2 : ℝ) ^ h * halfLength h = 1 / 2 := by
  rw [halfLength, pow_succ]
  field_simp

/-- `δ(h) = 2^{-h-1}` bounds the diameters of the dyadic cells for `|x - y|`. -/
public theorem dyadic_boundsDiameters : dyadic.BoundsDiameters absDist halfLength := by
  refine ⟨fun h ↦ by unfold halfLength; positivity, fun h ↦ ?_, fun h i x hx ↦ ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  · have hx' := (mem_dyadic_cell_iff h i x).1 hx
    have key : 2 ^ h * absDist (dyadic.center h i) x ≤ 2 ^ h * halfLength h := by
      rw [two_pow_mul_absDist, two_pow_mul_halfLength, abs_le]
      constructor <;> linarith [hx'.1, hx'.2]
    exact le_of_mul_le_mul_left key (by positivity)

/-- The dyadic cells are well shaped for `|x - y|` and `δ(h) = 2^{-h-1}`, with constant `1`. -/
public theorem dyadic_wellShaped : dyadic.WellShaped absDist halfLength 1 := by
  intro h i x hx
  rw [one_mul, SemiMetric.mem_ball] at hx
  have key : 2 ^ h * absDist (dyadic.center h i) x < 2 ^ h * halfLength h :=
    mul_lt_mul_of_pos_left hx (by positivity)
  rw [two_pow_mul_absDist, two_pow_mul_halfLength, abs_lt] at key
  rw [mem_dyadic_cell_iff]
  constructor <;> linarith [key.1, key.2]

/-! ## Local smoothness around a maximizer -/

/-- The semi-metric `ℓ(x, y) = |x - y|` on `ℝ`. -/
noncomputable def absDistReal : SemiMetric ℝ where
  toFun x y := |x - y|
  nonneg' _ _ := abs_nonneg _
  symm' _ _ := abs_sub_comm _ _
  eq_zero_iff' x y := by rw [abs_eq_zero, sub_eq_zero]

theorem absDistReal_apply (x y : ℝ) : absDistReal x y = |x - y| := rfl

/-- `-|x|` is locally smooth around its maximizer `0` for `|x - y|`. -/
theorem isLocallySmoothAroundMax_neg_abs : IsLocallySmoothAroundMax absDistReal (fun x ↦ -|x|) :=
  ⟨0, fun x ↦ ⟨by simp [abs_nonneg], by simp [absDistReal_apply]⟩⟩

/-- So `-|x|` attains its maximum. -/
example : ∃ x₀ : ℝ, IsMaxOn (fun x ↦ -|x|) univ x₀ := isLocallySmoothAroundMax_neg_abs.exists_max

/-- The function equal to `1` at `0` and to `0` elsewhere is not locally smooth around a
maximizer for `|x - y|`: its only maximizer is `0`, and it drops by `1` at the distance `1 / 2`. -/
example : ¬ IsLocallySmoothAroundMax absDistReal (fun x ↦ if x = 0 then 1 else 0) := by
  rintro ⟨xstar, h⟩
  by_cases hx : xstar = 0
  · have := (h (1 / 2)).2
    simp only [hx, absDistReal_apply] at this
    norm_num at this
  · have := (h 0).1
    simp only [hx, ite_true, ite_false] at this
    norm_num at this

/-! ## Sets of `ε`-optimal points -/

/-- The `ε`-optimal points of `-|x|`, whose maximum is `0` at `0`, are those with `|x| ≤ ε`. -/
example (ε x : ℝ) : x ∈ epsilonOptimalSet (fun x : ℝ ↦ -|x|) ε ↔ |x| ≤ ε := by
  rw [mem_epsilonOptimalSet_of_isMaxOn (x₀ := 0) (isMaxOn_univ_iff.2 fun y ↦ by simp [abs_nonneg]),
    abs_zero, neg_zero, zero_sub, neg_le_neg_iff]

/-- For `ε < 0`, a value of the extension, there is no `ε`-optimal point. -/
example (ε : ℝ) (hε : ε < 0) : epsilonOptimalSet (fun x : ℝ ↦ -|x|) ε = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ by
    rw [mem_epsilonOptimalSet_of_isMaxOn (x₀ := 0)
      (isMaxOn_univ_iff.2 fun y ↦ by simp [abs_nonneg])] at hx
    simp only [abs_zero, neg_zero, zero_sub] at hx
    linarith [abs_nonneg x]

/-! ## The near-optimality condition on a finite type -/

/-- On a finite type, `d = 0` and `C` the number of points satisfy the near-optimality
condition, for every semi-metric, function, `η` and `ε₀`. -/
theorem nearOptimalityCondition_fintype {Y : Type*} [Fintype Y] (ℓ : SemiMetric Y) (f : Y → ℝ)
    (η ε₀ : ℝ) : NearOptimalityCondition ℓ f η ε₀ 0 (Fintype.card Y) := by
  intro ε _ _ S _ _
  rw [neg_zero, Real.rpow_zero, mul_one]
  exact_mod_cast S.card_le_univ

/-- On a nonempty finite type, the near-optimality dimension is `0`. -/
example {Y : Type*} [Fintype Y] [Nonempty Y] (ℓ : SemiMetric Y) (f : Y → ℝ) (η : ℝ) :
    IsNearOptimalityDimension ℓ f η 0 :=
  ⟨⟨le_rfl, 1, one_pos, Fintype.card Y, by exact_mod_cast Fintype.card_pos,
    nearOptimalityCondition_fintype ℓ f η 1⟩, fun _ hd ↦ hd.1⟩

/-! ## Two points at distance `1`: the disjointness of the balls matters -/

/-- The discrete semi-metric on `Bool`: two points at distance `1`. -/
def discreteBool : SemiMetric Bool where
  toFun x y := if x = y then 0 else 1
  nonneg' x y := by split_ifs <;> norm_num
  symm' x y := by simp only [eq_comm]
  eq_zero_iff' x y := by split_ifs with h <;> simp [h]

theorem discreteBool_apply (x y : Bool) : discreteBool x y = if x = y then 0 else 1 := rfl

/-- For the constant objective `0`, every point is `ε`-optimal for `ε ≥ 0`. -/
theorem mem_epsilonOptimalSet_zero {ε : ℝ} (hε : 0 ≤ ε) (x : Bool) :
    x ∈ epsilonOptimalSet (fun _ : Bool ↦ (0 : ℝ)) ε := by
  rw [mem_epsilonOptimalSet_of_isMaxOn (x₀ := true) (isMaxOn_univ_iff.2 fun _ ↦ le_rfl)]
  linarith

/-- For `η = 1`, `ε₀ = d = C = 1`, the condition fails: at `ε = 1` the open balls of radius `1`
about the two points are singletons, so they are disjoint, and the two points exceed the bound
`1 * 1 ^ (-1) = 1`. -/
theorem not_nearOptimalityCondition_discreteBool :
    ¬ NearOptimalityCondition discreteBool (fun _ ↦ 0) 1 1 1 1 := by
  intro h
  have hdisj : ((Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint
      fun x ↦ discreteBool.ball x (1 * 1) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.2 fun z hzx hzy ↦ ?_
    rw [SemiMetric.mem_ball, discreteBool_apply] at hzx hzy
    have h₁ : x = z := by
      by_contra hne
      simp [hne] at hzx
    have h₂ : y = z := by
      by_contra hne
      simp [hne] at hzy
    exact hxy (h₁.trans h₂.symm)
  have := h 1 one_pos le_rfl Finset.univ (fun x _ ↦ mem_epsilonOptimalSet_zero zero_le_one x) hdisj
  norm_num at this

/-- For `η = 2` and `ε₀ = d = C = 1`, the condition holds. For `ε ≤ 1/2` the bound
`1 * ε ^ (-1) = 1 / ε` is at least `2`, the number of points. For `ε > 1/2` the open balls of
radius `2 ε > 1` contain both points, so a set with disjoint balls has at most one point, and
`1 ≤ 1 / ε` as `ε ≤ 1`. -/
theorem nearOptimalityCondition_discreteBool :
    NearOptimalityCondition discreteBool (fun _ ↦ 0) 2 1 1 1 := by
  intro ε hε hε₁ S _ hdisj
  rw [one_mul, Real.rpow_neg hε.le, Real.rpow_one]
  by_cases hhalf : ε ≤ 1 / 2
  · have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast (S.card_le_univ.trans_eq (by rfl))
    have h2 : (2 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ two_pos hε]
      linarith
    linarith
  · have hle : S.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ by
      by_contra hab
      have hb' : a ∈ discreteBool.ball b (2 * ε) := by
        rw [SemiMetric.mem_ball, discreteBool_apply]
        split_ifs <;> linarith
      have ha' : a ∈ discreteBool.ball a (2 * ε) := discreteBool.mem_ball_self (by positivity)
      exact Set.disjoint_left.1 (hdisj ha hb hab) ha' hb'
    have : (1 : ℝ) ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε₁
    have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith

end CSLibExtTest.MachineLearning.OptimisticOptimization
