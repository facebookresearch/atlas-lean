/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.NoisyEvaluations
import Mathlib.Tactic.Finiteness

/-!
# Noisy evaluations tests

Checks on concrete instances: the mean payoff and the best mean payoff of rewards that are point
masses (constant, and equal to the evaluated point on `X = [0, 1]`, whose best mean payoff is `1`),
the mean-payoff function on an empty space, the mean payoffs `1/2` and the best mean payoff `1/2` of
two arms with no σ-algebra, one paying `1/2` and one paying `0` or `1`, deterministic and constant
strategies, the budget zero, the mass of a set `A × B × E` of histories of one evaluation, the law
of the first evaluated point, the dependence of the interaction on the first kernels only, and the
conditional law and mean of a reward for a deterministic strategy.

A two-round fixture on `X = Bool` checks that the second kernel reads the observed history: the
first point is fair, the reward is `1` with probability `1/4` at `false` and `3/4` at `true`
(and `0` otherwise), and the second point is `true` exactly when the first reward is `1`. The
interaction over two rounds gives the history `(false, 1, true, 1)` the mass `3/32` and the
history `(false, 1, false, 1)` the mass `0`.

The fixtures `halfRewards`, `identityRewards` and `twoArmLaws` are public so that other test modules
can use them.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open MeasureTheory ProbabilityTheory unitInterval Cslib.MachineLearning.OptimisticOptimization
open scoped ENNReal

/-! ## Mean payoff -/

@[expose] public section

/-- Rewards that always equal `1/2`. -/
noncomputable def halfRewards (X : Type*) [MeasurableSpace X] : NoisyEvaluations X where
  kernel := Kernel.const X (Measure.dirac ⟨1 / 2, by norm_num, by norm_num⟩)
  isMarkovKernel_kernel := inferInstance

example {X : Type*} [MeasurableSpace X] (x : X) : meanPayoff (halfRewards X) x = 1 / 2 := by
  simp [meanPayoff, halfRewards]

/-- On `X = [0, 1]`, the reward of an evaluation at `x` is `x` itself. -/
noncomputable def identityRewards : NoisyEvaluations I where
  kernel := Kernel.deterministic id measurable_id
  isMarkovKernel_kernel := inferInstance

theorem meanPayoff_identityRewards (x : I) : meanPayoff identityRewards x = x := by
  simp [meanPayoff, identityRewards, Kernel.deterministic_apply]

end

/-- The mean payoff `x ↦ x` on `[0, 1]` has best mean payoff `f* = 1`, attained at `1`. -/
example : bestMeanPayoff identityRewards = 1 := by
  refine le_antisymm (bestMeanPayoff_mem_Icc identityRewards).2 ?_
  simpa [meanPayoff_identityRewards] using meanPayoff_le_bestMeanPayoff identityRewards 1

/-- The best mean payoff of rewards that always equal `1/2` is `1/2`. -/
example {X : Type*} [MeasurableSpace X] [Nonempty X] : bestMeanPayoff (halfRewards X) = 1 / 2 := by
  simp [bestMeanPayoff, meanPayoff, halfRewards]

example : Measurable (meanPayoff identityRewards) :=
  (measurable_meanPayoff_and_mem_Icc identityRewards).1

example (x : I) : meanPayoff identityRewards x ∈ Set.Icc (0 : ℝ) 1 :=
  (measurable_meanPayoff_and_mem_Icc identityRewards).2 x

/-- On an empty space the mean-payoff function is still measurable with values in `[0, 1]`. -/
example (ν : NoisyEvaluations Empty) :
    Measurable (meanPayoff ν) ∧ ∀ x, meanPayoff ν x ∈ Set.Icc (0 : ℝ) 1 :=
  measurable_meanPayoff_and_mem_Icc ν

/-! ## A family of reward laws on a set with no σ-algebra -/

@[expose] public section

/-- Two arms, with no σ-algebra. -/
inductive TwoArms
  | first
  | second
  deriving Inhabited

/-- The first arm always pays `1/2`; the second pays `0` or `1` with probability `1/2` each. -/
noncomputable def twoArmLaws : TwoArms → Measure I
  | .first => Measure.dirac ⟨1 / 2, by norm_num, by norm_num⟩
  | .second => (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

/-- Both arms have mean payoff `1/2`. -/
theorem meanPayoff_twoArmLaws (a : TwoArms) : meanPayoff twoArmLaws a = 1 / 2 := by
  cases a
  · simp [meanPayoff, twoArmLaws]
  · rw [meanPayoff, twoArmLaws, integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [ENNReal.toReal_inv]

end

/-- The best mean payoff of the two arms is `1/2`. -/
example : bestMeanPayoff twoArmLaws = 1 / 2 := by
  simp [bestMeanPayoff, meanPayoff_twoArmLaws]

/-! ## Strategies -/

/-- The strategy that always evaluates `x₀`, given by constant Dirac kernels. -/
noncomputable def constStrategy {X : Type*} [MeasurableSpace X] (x₀ : X) : Strategy X where
  kernel t := Kernel.const (History X t) (Measure.dirac x₀)
  isMarkovKernel_kernel _ := inferInstance

example {X : Type*} [MeasurableSpace X] (x₀ : X) : (constStrategy x₀).IsDeterministic :=
  ⟨fun _ _ ↦ x₀, fun _ ↦ measurable_const, fun _ _ ↦ rfl⟩

/-- The strategy whose kernels are the deterministic kernels of measurable maps `s t` is
deterministic. -/
example {X : Type*} [MeasurableSpace X] (s : ∀ t, History X t → X)
    (hs : ∀ t, Measurable (s t)) :
    (⟨fun t ↦ Kernel.deterministic (s t) (hs t), fun _ ↦ inferInstance⟩ :
      Strategy X).IsDeterministic :=
  Strategy.isDeterministic_of_kernel_eq _ s hs fun _ ↦ rfl

/-! ## The interaction -/

example {X : Type*} [MeasurableSpace X] (ν : NoisyEvaluations X) (π : Strategy X) :
    interaction ν π 0 = Measure.dirac default :=
  interaction_zero ν π

example {X : Type*} [MeasurableSpace X] (ν : NoisyEvaluations X) (π : Strategy X) (n : ℕ) :
    IsProbabilityMeasure (interaction ν π n) :=
  inferInstance

/-- One evaluation of the strategy that always evaluates `x₀`, with rewards `x ↦ x`: the mass of
the histories whose point lies in `B` and whose reward lies in `E` is `1` when `x₀ ∈ B ∩ E` (the
reward of an evaluation at `x₀` is `x₀`). -/
example (x₀ : I) {B E : Set I} (hB : MeasurableSet B) (hE : MeasurableSet E) (hx₀B : x₀ ∈ B)
    (hx₀E : x₀ ∈ E) :
    interaction identityRewards (constStrategy x₀) 1
        {h | Fin.init h ∈ Set.univ ∧ (h (Fin.last 0)).1 ∈ B ∧ (h (Fin.last 0)).2 ∈ E} = 1 := by
  rw [interaction_succ_apply _ _ 0 MeasurableSet.univ hB hE]
  simp [constStrategy, identityRewards, Kernel.deterministic_apply, hB, hE, hx₀B, hx₀E,
    Measure.restrict_apply]

/-- The first evaluated point has the law of the first kernel at the empty history. -/
example {X : Type*} [MeasurableSpace X] (ν : NoisyEvaluations X) (π : Strategy X) :
    (interaction ν π 1).map (fun h ↦ (Fin.take 0 (Nat.zero_le 1) h, (h 0).1)) =
      Measure.dirac default ⊗ₘ π.kernel 0 :=
  map_take_point_interaction ν π 0

/-- Restricting the interaction over three evaluations to the first two. -/
example {X : Type*} [MeasurableSpace X] (ν : NoisyEvaluations X) (π : Strategy X) :
    (interaction ν π 3).map (Fin.take 2 (by norm_num)) = interaction ν π 2 :=
  map_take_interaction ν π _

/-- Two strategies that agree on their first two kernels have the same interaction over two
evaluations. -/
example {X : Type*} [MeasurableSpace X] (ν : NoisyEvaluations X) (π π' : Strategy X)
    (h0 : π.kernel 0 = π'.kernel 0) (h1 : π.kernel 1 = π'.kernel 1) :
    interaction ν π 2 = interaction ν π' 2 :=
  interaction_congr ν fun t ht ↦ by
    interval_cases t
    exacts [h0, h1]

/-! ## Conditional laws for a deterministic strategy on `[0, 1]` -/

/-- Evaluating always `x₀ = 1` with rewards `x ↦ x`: given the past, the point has the law
`δ_{x₀}`, the reward has the law `δ_x` at the evaluated point `x`, and its conditional
expectation is the mean payoff `x` at the evaluated point. -/
example (n : ℕ) (t : Fin n) :
    IsRegularConditionalDistribution ((constStrategy (1 : I)).kernel t)
      (fun h : History I n ↦ (h t).1) (fun h ↦ Fin.take t t.isLt.le h)
      (interaction identityRewards (constStrategy 1) n) ∧
    IsRegularConditionalDistribution (Kernel.prodMkLeft (History I t) identityRewards.kernel)
      (fun h : History I n ↦ (h t).2) (fun h ↦ (Fin.take t t.isLt.le h, (h t).1))
      (interaction identityRewards (constStrategy 1) n) ∧
    (interaction identityRewards (constStrategy 1) n)[fun h ↦ ((h t).2 : ℝ) |
        MeasurableSpace.comap (fun h : History I n ↦ (Fin.take t t.isLt.le h, (h t).1))
          inferInstance] =ᵐ[interaction identityRewards (constStrategy 1) n]
      fun h ↦ ((h t).1 : ℝ) := by
  refine ⟨isRegularConditionalDistribution_point t, isRegularConditionalDistribution_reward t,
    ?_⟩
  simpa [meanPayoff_identityRewards] using condExp_reward_ae_eq_meanPayoff
    (ν := identityRewards) (π := constStrategy 1) t

/-! ## A two-round fixture whose second point follows the first reward -/

/-- The measure `p • δ₁ + (1 - p) • δ₀` on `[0, 1]`, with the truncated subtraction of `ℝ≥0∞`.
For `p ≤ 1` it is the law of a reward that is `1` with probability `p` and `0` otherwise, a
probability measure (`isProbabilityMeasure_bernoulliReward`); for `p > 1` its total mass is `p`,
and it is no probability law. -/
noncomputable def bernoulliReward (p : ℝ≥0∞) : Measure I :=
  p • Measure.dirac 1 + (1 - p) • Measure.dirac 0

/-- For `p ≤ 1`, `bernoulliReward p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliReward {p : ℝ≥0∞} (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliReward p) :=
  ⟨by simp [bernoulliReward, add_tsub_cancel_of_le hp]⟩

theorem bernoulliReward_singleton_one (p : ℝ≥0∞) : bernoulliReward p {1} = p := by
  simp [bernoulliReward]

/-- Rewards on `Bool`: `1` with probability `1/4` at `false` and `3/4` at `true`, and `0`
otherwise. -/
noncomputable def boolRewards : NoisyEvaluations Bool where
  kernel := Kernel.ofFunOfCountable fun b ↦ bernoulliReward (if b then 3 / 4 else 1 / 4)
  isMarkovKernel_kernel := ⟨fun b ↦ by
    refine isProbabilityMeasure_bernoulliReward ?_
    cases b
    · exact ENNReal.div_le_of_le_mul (by norm_num)
    · exact ENNReal.div_le_of_le_mul (by norm_num)⟩

theorem boolRewards_kernel_apply (b : Bool) :
    boolRewards.kernel b = bernoulliReward (if b then 3 / 4 else 1 / 4) := rfl

/-- The fair law on `Bool`. -/
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

/-- The strategy whose first point is fair and whose second point is `true` exactly when the
first reward is `1` (the later points are `false`). -/
noncomputable def followStrategy : Strategy Bool where
  kernel
    | 0 => Kernel.const _ fairCoin
    | 1 => Kernel.deterministic (fun h ↦ if (h 0).2 = 1 then true else false)
        (Measurable.ite ((measurable_pi_apply 0).snd (measurableSet_singleton 1))
          measurable_const measurable_const)
    | _ + 2 => Kernel.const _ (Measure.dirac false)
  isMarkovKernel_kernel
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance

/-- A history of `t + 1` rounds is the only one with its first `t` rounds, its last point and its
last reward. -/
theorem singleton_eq_setOf {X : Type*} {t : ℕ} (h₀ : History X (t + 1)) :
    ({h₀} : Set (History X (t + 1))) =
      {h | (Fin.init h : History X t) ∈ ({(Fin.init h₀ : History X t)} : Set (History X t)) ∧
        (h (Fin.last t)).1 ∈ ({(h₀ (Fin.last t)).1} : Set X) ∧
        (h (Fin.last t)).2 ∈ ({(h₀ (Fin.last t)).2} : Set I)} := by
  ext h
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    rw [← Fin.snoc_init_self h, ← Fin.snoc_init_self h₀, h1, Prod.ext h2 h3]

/-- On a space with measurable singletons, the mass of a history of `t + 1` rounds is the mass of
its last reward under `ν` at its last point, times the mass of its last point under the strategy's
kernel at its first `t` rounds, times the mass of its first `t` rounds (`interaction_succ_apply`
on singletons). -/
theorem interaction_succ_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : NoisyEvaluations X) (π : Strategy X) (t : ℕ) (h₀ : History X (t + 1)) :
    interaction ν π (t + 1) {h₀} =
      ν.kernel (h₀ (Fin.last t)).1 {(h₀ (Fin.last t)).2} *
        π.kernel t (Fin.init h₀) {(h₀ (Fin.last t)).1} *
          interaction ν π t {(Fin.init h₀ : History X t)} := by
  rw [singleton_eq_setOf, interaction_succ_apply _ _ t (measurableSet_singleton _)
    (measurableSet_singleton _) (measurableSet_singleton _), lintegral_singleton,
    lintegral_singleton, mul_comm (ν.kernel _ _)]

/-- The history `(false, 1, true, 1)` has mass `3/32`: the first point `false` has probability
`1/2`, its reward `1` probability `1/4`, the second point is then `true`, and its reward `1` has
probability `3/4`. The mass is that of the singleton set of the history. -/
theorem interaction_followStrategy_false_one_true_one :
    interaction boolRewards followStrategy 2 {![(false, 1), (true, 1)]} = 3 / 32 := by
  rw [interaction_succ_singleton, interaction_succ_singleton]
  have hinit : (Fin.init (Fin.init ![((false, 1) : Bool × I), (true, 1)]) : History Bool 0) =
      default := Subsingleton.elim _ _
  have h1 : (![((false, 1) : Bool × I), (true, 1)] (Fin.last 1)) = (true, 1) := rfl
  have h0 : (![((false, 1) : Bool × I), (true, 1)] (Fin.castSucc 0)) = (false, 1) := rfl
  have h0' : (![((false, 1) : Bool × I), (true, 1)] (Fin.last 0).castSucc) = (false, 1) := rfl
  simp only [boolRewards_kernel_apply, followStrategy, Fin.init, Kernel.deterministic_apply,
    Kernel.const_apply, fairCoin, interaction_zero, hinit, h1, h0, h0']
  simp [bernoulliReward_singleton_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  norm_num

/-- The history `(false, 1, false, 1)` has mass `0`: after the first reward `1`, the second point
is `true`, never `false`. The mass is that of the singleton set of the history. -/
theorem interaction_followStrategy_false_one_false_one :
    interaction boolRewards followStrategy 2 {![(false, 1), (false, 1)]} = 0 := by
  rw [interaction_succ_singleton]
  have h1 : (![((false, 1) : Bool × I), (false, 1)] (Fin.last 1)) = (false, 1) := rfl
  have h0 : (![((false, 1) : Bool × I), (false, 1)] (Fin.castSucc 0)) = (false, 1) := rfl
  simp only [followStrategy, Fin.init, Kernel.deterministic_apply, h1, h0]
  simp

end CSLibExtTest.MachineLearning.OptimisticOptimization
