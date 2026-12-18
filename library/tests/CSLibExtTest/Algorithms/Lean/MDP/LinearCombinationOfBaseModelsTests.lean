/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearCombinationOfBaseModels
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Probability.Kernel.Basic
import Mathlib.Tactic.FinCases
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Tests for linear combinations of base models

* `combinationParams`: the matrix `W₂` with columns `(1/2, 1/2)` and `(1, 0)` lies in `𝒲₀`, while
  `(2, -1)ᵀ` (an entry outside `[0, 1]`) and `(1/2, 1/4)ᵀ` (a column summing to `3/4`) do not.
* `combinedLaw`: the parameter `(1, 0)ᵀ` with `d = 1` and `φ ≡ 1` picks the first base measure,
  and `(-1, 2)ᵀ` gives `2 •` the second, as a negative weight counts as `0`. With the constant
  feature `(1/2, 1/2)`, `W₂` gives the weights `W₂ *ᵥ (1/2, 1/2) = (3/4, 1/4)`, a point of the
  simplex (`exists_weights_eq_mulVec`), and the combination `3/4 • ν 0 + 1/4 • ν 1`. With the
  feature that is the first vertex at `(true, ())` and the second at `(false, ())`, `W₂` gives
  `1/2 • ν 0 + 1/2 • ν 1` at `(true, ())` and `ν 0` at `(false, ())`.
* `IsNormalizedEpisodicMDP`: on one state with two actions, rewarded `1` and `0`, the bound holds
  for horizon `1` and fails for horizon `2`, although the policy that always takes the action
  rewarded `0` keeps the total reward in `[0, 1]`: the bound is asked of every policy. On one state
  and one action with reward `1/2`, it holds for horizon `2` and fails for horizon `3`.
* `combinationError`: a true model equal to a base model has approximation error `0`
  (`combinationError_eq_zero_iff`). With one base model, going to `false` with reward `0`, and a
  true model that stays in its state with reward `1`, the error is `4`: at `(true, ())` both total
  variation norms are `2` (`exists_isMinOn_combinationObjective`).
* Constant Markov kernels with a constant feature combine, for `W ∈ combinationParams 2 1`, into
  a Markov kernel (`exists_isMarkovKernel_combinedLaw`).
* For the partition of `Bool × Unit` by the state, the weights on the cell of `true` are the first
  column of `W` and those on the cell of `false` the second (`partition_feature`), and the
  equal-weight global combination of two base models is a model `M(W)`
  (`image_combinedLaw_single`).
-/
@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearCombinationOfBaseModelsTest

open Cslib.Algorithms.Lean.MarkovDecision MeasureTheory ProbabilityTheory Convexity Matrix
open scoped ENNReal

/-! ### Parameters and weights -/

/-- The constant feature map `φ ≡ 1` of `d = 1`. -/
noncomputable def one : Bool × Unit → StdSimplex ℝ (Fin 1) := fun _ => StdSimplex.single 0

/-- The columns `(1/2, 1/2)` and `(1, 0)`. -/
noncomputable def W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; 1 / 2, 0]

theorem W₂_mem : W₂ ∈ combinationParams 2 2 := by
  refine mem_combinationParams_iff.mpr ⟨fun i j => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [W₂]
  · fin_cases j <;> norm_num [W₂, Fin.sum_univ_two]

/-- An entry outside `[0, 1]`: `(2, -1)ᵀ` is not in `𝒲₀`, although its column sums to `1`. -/
example : !![(2 : ℝ); -1] ∉ combinationParams 2 1 := by
  intro h
  have := (mem_combinationParams_iff.mp h).1 0 0
  norm_num at this

/-- A column that does not sum to `1`: `(1/2, 1/4)ᵀ` is not in `𝒲₀`. -/
example : !![(1 / 2 : ℝ); 1 / 4] ∉ combinationParams 2 1 := by
  intro h
  have := (mem_combinationParams_iff.mp h).2 0
  norm_num [Fin.sum_univ_two] at this

/-- The feature `(1/2, 1/2)`. -/
noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])

/-- `W₂ *ᵥ (1/2, 1/2) = (3/4, 1/4)`. -/
theorem W₂_mulVec_half : W₂ *ᵥ ⇑half.weights = ![3 / 4, 1 / 4] := by
  funext k
  fin_cases k <;> norm_num [W₂, half, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The point of the simplex that `exists_weights_eq_mulVec` gives for `W₂` and `(1/2, 1/2)` is
`(3/4, 1/4)`. -/
example : ∃ w : StdSimplex ℝ (Fin 2), ⇑w.weights = W₂ *ᵥ ⇑half.weights ∧
    w.weights 0 = 3 / 4 ∧ w.weights 1 = 1 / 4 := by
  obtain ⟨w, hw⟩ := exists_weights_eq_mulVec W₂_mem half
  refine ⟨w, hw, ?_, ?_⟩ <;> simp [hw, W₂_mulVec_half]

/-! ### Combined measures -/

section CombinedMeasures

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Fin 2 → Bool × Unit → Measure Ω) (x : Bool × Unit)

/-- The parameter `(1, 0)ᵀ` picks the first base measure. -/
example : combinedLaw ν one (Matrix.of fun i _ => if i = 0 then 1 else 0) x = ν 0 x := by
  simp [combinedLaw, one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A negative weight counts as `0`: the parameter `(-1, 2)ᵀ` gives `2 • ν 1`. -/
example : combinedLaw ν one !![-1; 2] x = (2 : ℝ≥0∞) • ν 1 x := by
  simp [combinedLaw, one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    ENNReal.ofReal_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]

/-- With the constant feature `(1/2, 1/2)`, `W₂` gives `3/4 • ν 0 + 1/4 • ν 1`. -/
example : combinedLaw ν (fun _ => half) W₂ x =
    ENNReal.ofReal (3 / 4) • ν 0 x + ENNReal.ofReal (1 / 4) • ν 1 x := by
  simp [combinedLaw, W₂_mulVec_half, Fin.sum_univ_two]

/-- The feature that is the first vertex at `(true, ())` and the second at `(false, ())`. -/
noncomputable def vertexFeature : Bool × Unit → StdSimplex ℝ (Fin 2) :=
  fun x => if x.1 then StdSimplex.single 0 else StdSimplex.single 1

/-- At `(true, ())` the weights are the first column `(1/2, 1/2)` of `W₂`. -/
example : combinedLaw ν vertexFeature W₂ (true, ()) =
    ENNReal.ofReal (1 / 2) • ν 0 (true, ()) + ENNReal.ofReal (1 / 2) • ν 1 (true, ()) := by
  simp [combinedLaw, vertexFeature, W₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- At `(false, ())` the weights are the second column `(1, 0)` of `W₂`. -/
example : combinedLaw ν vertexFeature W₂ (false, ()) = ν 0 (false, ()) := by
  simp [combinedLaw, vertexFeature, W₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end CombinedMeasures

/-! ### Episodic MDPs with total reward in the unit interval -/

/-- Reward `1` for the action `true` and `0` for the action `false`, on one state. -/
noncomputable def actionReward : Unit × Bool → Measure unitInterval :=
  fun x => Measure.dirac (if x.2 then 1 else 0)

/-- The bound holds for horizon `1`. -/
example : IsNormalizedEpisodicMDP 1 (Measure.dirac ()) (fun _ => Measure.dirac ()) actionReward :=
  ⟨inferInstance, fun _ => inferInstance, fun x => by unfold actionReward; infer_instance,
    fun π => by simp [totalRewardMemIcc, actionReward, ae_dirac_eq]⟩

/-- For horizon `2` the policy that always takes the action `false` keeps the total reward in
`[0, 1]`, but the bound fails, as the policy that always takes the action `true` collects `2`. -/
example : (∀ᵐ s ∂Measure.dirac (), totalRewardMemIcc (fun _ => Measure.dirac ()) actionReward
      (fun _ _ => false) 2 1 s 0) ∧
    ¬ IsNormalizedEpisodicMDP 2 (Measure.dirac ()) (fun _ => Measure.dirac ()) actionReward := by
  refine ⟨by simp [totalRewardMemIcc, actionReward, ae_dirac_eq], fun h => ?_⟩
  have := h.totalReward_mem_Icc fun _ _ => true
  simp [totalRewardMemIcc, actionReward, ae_dirac_eq] at this
  norm_num at this

/-- The reward `1/2`. -/
noncomputable def halfReward : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- On one state and one action with reward `1/2`, the bound holds for horizon `2`. -/
example : IsNormalizedEpisodicMDP 2 (Measure.dirac ()) (fun _ : Unit × Unit => Measure.dirac ())
    (fun _ => Measure.dirac halfReward) :=
  ⟨inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun π => by simp [totalRewardMemIcc, halfReward, ae_dirac_eq]; norm_num⟩

/-- On one state and one action with reward `1/2`, the bound fails for horizon `3`. -/
example : ¬ IsNormalizedEpisodicMDP 3 (Measure.dirac ())
    (fun _ : Unit × Unit => Measure.dirac ()) (fun _ => Measure.dirac halfReward) := by
  intro h
  have := h.totalReward_mem_Icc fun _ _ => ()
  simp [totalRewardMemIcc, halfReward, ae_dirac_eq] at this
  norm_num at this

/-! ### Approximation error -/

/-- Base transitions: the first model goes to `false`, the second to `true`. -/
noncomputable def baseTrans : Fin 2 → Bool × Unit → Measure Bool :=
  fun k _ => Measure.dirac (decide (k = 1))

/-- Base rewards: a Dirac mass at `0` for both models. -/
noncomputable def baseReward : Fin 2 → Bool × Unit → Measure unitInterval :=
  fun _ _ => Measure.dirac 0

instance (k : Fin 2) (x : Bool × Unit) : IsProbabilityMeasure (baseTrans k x) := by
  unfold baseTrans; infer_instance

instance (k : Fin 2) (x : Bool × Unit) : IsProbabilityMeasure (baseReward k x) := by
  unfold baseReward; infer_instance

/-- A true model equal to the first base model is realizable: its approximation error is `0`. -/
example : combinationError (baseTrans 0) (baseReward 0) baseTrans baseReward one = 0 := by
  refine (combinationError_eq_zero_iff (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ _ => inferInstance)).1.2
    ⟨Matrix.of fun i _ => if i = 0 then 1 else 0,
      mem_combinationParams_iff.mpr ⟨fun i j => ?_, fun j => ?_⟩, fun x => ?_⟩
  · fin_cases i <;> simp
  · simp
  · constructor <;>
      simp [combinedLaw, one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Two distinct point masses are at total variation norm `2`. -/
theorem tvDist_dirac_of_ne {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {a b : Ω}
    (h : a ≠ b) : tvDist (Measure.dirac a) (Measure.dirac b) = 2 := by
  classical
  rw [MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist,
    MathlibExt.Probability.TotalVariationDistance.totalVariationDist_dirac, ite_eq_right h, mul_one]

/-- With one base model, going to `false` with reward `0`, and a true model that stays in its state
with reward `1`, the approximation error is `4`: at `(true, ())` both total variation norms are `2`,
and at `(false, ())` only the reward norm is. -/
example : combinationError (fun x : Bool × Unit => Measure.dirac x.1) (fun _ => Measure.dirac 1)
    (fun _ : Fin 1 => fun _ => Measure.dirac false) (fun _ : Fin 1 => fun _ => Measure.dirac 0)
    one = 4 := by
  obtain ⟨W, hW, -, hval⟩ := exists_isMinOn_combinationObjective (K := 1)
    (Pstar := fun x : Bool × Unit => Measure.dirac x.1) (Rstar := fun _ => Measure.dirac 1)
    (P := fun _ _ => Measure.dirac false) (R := fun _ _ => Measure.dirac 0) (φ := one)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance)
  rw [← hval]
  have hW1 : W 0 0 = 1 := by simpa using (mem_combinationParams_iff.mp hW).2 0
  have hlaw : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (x : Bool × Unit),
      combinedLaw (fun _ _ => μ) one W x = μ := by
    intro Ω _ μ x
    simp [combinedLaw, one, Matrix.mulVec, dotProduct, hW1]
  have hR : tvDist (Measure.dirac (1 : unitInterval)) (Measure.dirac 0) = 2 :=
    tvDist_dirac_of_ne one_ne_zero
  have hterm : ∀ x : Bool × Unit,
      tvDist (Measure.dirac x.1) (Measure.dirac false) +
        tvDist (Measure.dirac (1 : unitInterval)) (Measure.dirac 0) =
      if x.1 then 4 else 2 := by
    rintro ⟨b, u⟩
    cases b
    · simp [tvDist_self, hR]
    · rw [tvDist_dirac_of_ne (show true ≠ false by decide), hR]
      norm_num
  simp only [combinationObjective, hlaw, hterm]
  have hle : ∀ x : Bool × Unit, (if x.1 then (4 : ℝ) else 2) ≤ 4 := fun x => by
    split_ifs <;> norm_num
  refine le_antisymm (ciSup_le hle) ?_
  refine le_ciSup_of_le ⟨4, ?_⟩ (true, ()) (by simp)
  rintro _ ⟨x, rfl⟩
  exact hle x

/-! ### Kernels -/

/-- For `W ∈ combinationParams 2 1`, constant Markov kernels with the constant feature `φ ≡ 1`
combine into a Markov kernel. -/
example (W : Matrix (Fin 2) (Fin 1) ℝ) (hW : W ∈ combinationParams 2 1) :
    ∃ κ : Kernel (Bool × Unit) Bool, IsMarkovKernel κ ∧
      ∀ x, κ x = combinedLaw
        (fun k => ⇑(Kernel.const (Bool × Unit) (Measure.dirac (decide (k = 1))))) one W x :=
  exists_isMarkovKernel_combinedLaw (fun _ => measurable_const) hW

/-! ### Special cases -/

/-- The partition of `Bool × Unit` by the state. -/
def cell : Fin 2 → Set (Bool × Unit) := ![{x | x.1 = true}, {x | x.1 = false}]

theorem cell_disjoint : Pairwise (Function.onFun Disjoint cell) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [cell, Function.onFun, Set.disjoint_left]

theorem cell_cover : ⋃ i, cell i = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  cases h : x.1
  · exact ⟨1, by simp [cell, h]⟩
  · exact ⟨0, by simp [cell, h]⟩

/-- On the cell of `true` the weights are the first column of `W`, and on the cell of `false` the
second. -/
example (φ : Bool × Unit → StdSimplex ℝ (Fin 2))
    (hφ : ∀ x i, (φ x).weights i = (cell i).indicator 1 x) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    W *ᵥ ⇑(φ (true, ())).weights = (fun k => W k 0) ∧
      W *ᵥ ⇑(φ (false, ())).weights = fun k => W k 1 :=
  ⟨((partition_feature (K := 2) cell cell_disjoint cell_cover).2 φ hφ).1 W 0 (true, ())
      (by simp [cell]),
    ((partition_feature (K := 2) cell cell_disjoint cell_cover).2 φ hφ).1 W 1 (false, ())
      (by simp [cell])⟩

/-- The equal-weight global combination of the two base models is a model `M(W)`. -/
example : ((fun x => ∑ k, ENNReal.ofReal (half.weights k) • baseTrans k x),
      fun x => ∑ k, ENNReal.ofReal (half.weights k) • baseReward k x) ∈
    (fun W => (combinedLaw baseTrans one W, combinedLaw baseReward one W)) ''
      combinationParams 2 1 := by
  rw [show one = fun _ => StdSimplex.single 0 from rfl, image_combinedLaw_single]
  exact ⟨half, rfl⟩

end Cslib.Algorithms.Lean.MarkovDecision.LinearCombinationOfBaseModelsTest
