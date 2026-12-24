/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanRank

/-!
# Tests for the Bellman rank of a contextual decision process

The test process has horizon `1`, context `0` on the first level and `1` on the second, actions
`Bool`, the initial context `0`, and every context moves to `1` with reward `0`. Every value
function plays the policy `π_f = true` (`polTrue`).

* At step `0`, the last step, the average Bellman error of a value function `f` is `f(0, true)`,
  whatever the roll-in policy: the reward is `0` and the term `f(x_1, a_1)` is dropped, even for
  the constant function `1`, which does not vanish on the second level.
* The class `{0, 1}` of the two constant value functions has a Bellman error matrix whose column
  of `1` is `1` and whose column of `0` is `0`. It factors as `(1, 1)ᵀ (0, 1)` with row-norm
  products at most `1`, so the Bellman rank with norm parameter `1` is `1`, as the matrix is not
  `0`; with norm parameter `1 / 2`, the entry `1` exceeds every row-norm product, so the Bellman
  rank is `⊤`.
* The class `{0}` has Bellman rank `0` for every norm parameter `ζ ≥ 0`, and every class has
  Bellman rank `0` in a process with horizon `0`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.BellmanRankTest

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision ContextualDecisionProcess

/-- The levels: context `0` on the first level, context `1` on the second. -/
def testLevel : Fin 2 → Fin (1 + 1) := fun i => if i = 0 then 0 else 1

/-- The process starting in `0` and moving every context to `1`, with reward `0`. -/
noncomputable def testModel : ContextualDecisionProcess (Fin 2) Bool testLevel where
  init := PMF.pure 0
  trans _ _ := PMF.pure 1
  reward _ _ := Measure.dirac 0
  isProbabilityMeasure_reward _ _ := inferInstance
  ae_reward_mem_Icc _ _ := (ae_dirac_iff measurableSet_Icc).mpr ⟨le_rfl, zero_le_one⟩
  level_eq_zero_of_mem_support_init x hx := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    rfl
  level_eq_succ_of_mem_support_trans x a x' hx hx' := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx'
    subst hx'
    have hx0 : x = 0 := by
      by_contra h
      simp [testLevel, h] at hx
    subst hx0
    simp [testLevel]

/-- Every value function plays the action `true`. -/
def polTrue : (Fin 2 → Bool → ℝ) → Fin 2 → Bool := fun _ _ => true

/-- The constant value function `c`. -/
def constFun (c : ℝ) : Fin 2 → Bool → ℝ := fun _ _ => c

theorem stepLaw_testModel (x : Fin 2) (a : Bool) :
    testModel.stepLaw x a = Measure.dirac ((0 : ℝ), (1 : Fin 2)) := by
  simp [stepLaw, testModel, PMF.toMeasure_pure, Measure.dirac_prod_dirac]

-- At the last step the error is `f(0, a_0)`: the reward is `0` and the next value is dropped.
theorem bellmanError_testModel (f : Fin 2 → Bool → ℝ) (π π' : Fin 2 → Bool) :
    testModel.bellmanError f π π' 0 = f 0 (π' 0) := by
  have hctx : (testModel.contextLaw π 0).toMeasure = Measure.dirac 0 := by
    simp [contextLaw, testModel, PMF.toMeasure_pure]
  simp [bellmanError, hctx, stepLaw_testModel, integral_dirac]

-- The constant function `1` has error `1` although it does not vanish on the second level.
example (π : Fin 2 → Bool) : testModel.bellmanError (constFun 1) π (fun _ => true) 0 = 1 := by
  simp [bellmanError_testModel, constFun]

/-- The class of the two constant value functions `0` and `1`. -/
def constClass : Set (Fin 2 → Bool → ℝ) := {constFun 0, constFun 1}

-- The entry of the Bellman error matrix at step `0` is `f(0, true)`, the value of the column.
theorem bellmanErrorMatrix_testModel (𝓕 : Set (Fin 2 → Bool → ℝ)) (f' f : 𝓕) :
    testModel.bellmanErrorMatrix polTrue 𝓕 0 f' f = f.1 0 true := by
  simp [bellmanErrorMatrix, bellmanError_testModel, polTrue]

-- With horizon `1`, the Bellman rank is the bounded-norm factorization rank at step `0`.
theorem bellmanRank_testModel (𝓕 : Set (Fin 2 → Bool → ℝ)) (ζ : ℝ) :
    testModel.bellmanRank polTrue 𝓕 ζ =
      (testModel.bellmanErrorMatrix polTrue 𝓕 0).boundedFactorizationRank ζ := by
  rw [bellmanRank_eq_iSup_boundedFactorizationRank, iSup_unique]
  rfl

-- The two constant functions have Bellman rank `1` with norm parameter `1`.
example : testModel.bellmanRank polTrue constClass 1 = 1 := by
  rw [bellmanRank_testModel]
  refine le_antisymm ?_ ?_
  · refine le_trans (Matrix.boundedFactorizationRank_le (k := 1) (Matrix.of fun _ _ => 1)
      (Matrix.of fun f _ => f.1 0 true) ?_ fun f' f => ?_) (by simp)
    · ext f' f
      simp [Matrix.mul_apply, bellmanErrorMatrix_testModel]
    · obtain ⟨f, hf⟩ := f
      rcases hf with rfl | hf
      · simp [EuclideanSpace.norm_eq, constFun]
      · rw [Set.mem_singleton_iff] at hf
        subst hf
        simp [EuclideanSpace.norm_eq, constFun]
  · rw [Order.one_le_iff_ne_zero]
    intro h0
    have h := congrFun (congrFun (Matrix.eq_zero_of_boundedFactorizationRank_eq_zero h0)
      ⟨constFun 1, by simp [constClass]⟩) ⟨constFun 1, by simp [constClass]⟩
    simp [bellmanErrorMatrix_testModel, constFun] at h

-- With norm parameter `1 / 2`, the entry `1` admits no factorization: the Bellman rank is `⊤`.
example : testModel.bellmanRank polTrue constClass (1 / 2) = ⊤ := by
  rw [bellmanRank_testModel]
  refine Matrix.boundedFactorizationRank_eq_top_of_lt_abs (i := ⟨constFun 0, by simp [constClass]⟩)
    (j := ⟨constFun 1, by simp [constClass]⟩) ?_
  rw [bellmanErrorMatrix_testModel]
  norm_num [constFun]

-- The class of the zero function has Bellman rank `0` for every norm parameter `ζ ≥ 0`.
example (ζ : ℝ) (hζ : 0 ≤ ζ) : testModel.bellmanRank polTrue {constFun 0} ζ = 0 := by
  rw [bellmanRank_testModel]
  have h0 : testModel.bellmanErrorMatrix polTrue {constFun 0} 0 = 0 := by
    ext f' f
    obtain ⟨f, hf⟩ := f
    rw [Set.mem_singleton_iff] at hf
    subst hf
    simp [bellmanErrorMatrix_testModel, constFun]
  rw [h0]
  exact Matrix.boundedFactorizationRank_zero hζ

-- The trivial σ-algebra `⊥` on `Fin 2` does not have measurable singletons, so the definitions
-- do not apply to a process whose contexts carry it.
example : ¬ @MeasurableSingletonClass (Fin 2) ⊥ := by
  intro h
  have h0 := @MeasurableSingletonClass.measurableSet_singleton (Fin 2) ⊥ h 0
  rw [MeasurableSpace.measurableSet_bot_iff] at h0
  rcases h0 with h0 | h0
  · exact Set.singleton_ne_empty 0 h0
  · have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h0 ▸ Set.mem_univ 1
    simp at h1

-- In a process with horizon `0`, every class has Bellman rank `0`.
example {X A : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {level : X → Fin (0 + 1)}
    (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A)
    (𝓕 : Set (X → A → ℝ)) (ζ : ℝ) : M.bellmanRank pol 𝓕 ζ = 0 :=
  M.bellmanRank_of_horizon_eq_zero pol 𝓕 ζ rfl

end Cslib.Algorithms.Lean.MarkovDecision.BellmanRankTest
