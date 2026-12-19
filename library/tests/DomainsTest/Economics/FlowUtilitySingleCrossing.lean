/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FlowUtilitySingleCrossing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for optimal flow utility

Apply
[`Domains.Economics.FlowUtilitySingleCrossing.flowUtility_optimalAction_increasing_singleCrossing`](https://github.com/facebookresearch/atlas-lean/blob/main/library/Domains/Economics/FlowUtilitySingleCrossing.lean)
to quadratic utilities on nonempty bounded open intervals. Identify the optimizing action and value
and test positive mixed partials, vanishing type mixed partials, and a vanishing action-decision
mixed partial.

Source: P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem",
_Theoretical Economics_ 12(1) (2017), 109–139, https://doi.org/10.3982/te2127,
Section 4.1, Assumption 3, Lemma 1 (p. 123) with proof in Appendix A.
-/

@[expose] public section

open scoped Set Topology
open Filter

namespace DomainsTest.Economics.FlowUtilitySingleCrossing

open Domains.Economics.FlowUtilitySingleCrossing

private noncomputable def utility (k l : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  10 * p.1 - p.2.1 ^ 2 + (k * p.1 + l * p.2.2) * p.2.1 + k * p.1 * p.2.2

private lemma utility_type_deriv (k l θ a x : ℝ) :
    deriv (fun t => utility k l (t, a, x)) θ = 10 + k * a + k * x := by
  dsimp only [utility]
  convert (((((hasDerivAt_id θ).const_mul 10).sub (hasDerivAt_const θ (a ^ 2))).add
    ((((hasDerivAt_id θ).const_mul k).add_const (l * x)).mul_const a)).add
    (((hasDerivAt_id θ).const_mul k).mul_const x)).deriv using 2
    <;> (try funext t) <;> (try dsimp) <;> ring

private lemma utility_action_deriv (k l θ a x : ℝ) :
    deriv (fun b => utility k l (θ, b, x)) a = -2 * a + (k * θ + l * x) := by
  dsimp only [utility]
  convert ((((hasDerivAt_const a (10 * θ)).sub ((hasDerivAt_id a).pow 2)).add
    ((hasDerivAt_id a).const_mul (k * θ + l * x))).add_const (k * θ * x)).deriv
    using 2 <;> (try funext t) <;> (try dsimp) <;> ring

private lemma utility_second_partials (k l θ a x : ℝ) :
    deriv (fun b => deriv (fun c => utility k l (θ, c, x)) b) a = -2 ∧
    deriv (fun b => deriv (fun t => utility k l (t, b, x)) θ) a = k ∧
    deriv (fun t => deriv (fun b => utility k l (θ, b, t)) a) x = l ∧
    deriv (fun t => deriv (fun s => utility k l (s, a, t)) θ) x = k := by
  simp [utility_type_deriv, utility_action_deriv]

private lemma candidate_maximizes (k l : ℝ) (hk : 0 ≤ k ∧ k ≤ 1) (hl : 0 ≤ l ∧ l ≤ 1)
    (θ x : ℝ) (hθ : θ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) :
    (k * θ + l * x) / 2 ∈ Set.Ioo (-1) 3 ∧
    ∀ a ∈ Set.Ioo (-1) 3,
      utility k l (θ, a, x) ≤ utility k l (θ, (k * θ + l * x) / 2, x) := by
  have ht := mul_le_mul_of_nonneg_left hθ.2.le hk.1
  have hxt := mul_le_mul_of_nonneg_left hx.2.le hl.1
  simp only [mul_one] at ht hxt
  constructor
  · constructor <;> nlinarith [mul_nonneg hk.1 hθ.1.le, mul_nonneg hl.1 hx.1.le]
  · intro a _
    dsimp only [utility]
    nlinarith [sq_nonneg (a - (k * θ + l * x) / 2)]

private lemma optimized_type_deriv (k l θ x : ℝ) :
    deriv (fun t => 10 * t + (k * t + l * x) ^ 2 / 4 + k * t * x) θ =
      10 + k * (k * θ + l * x) / 2 + k * x := by
  convert ((((hasDerivAt_id θ).const_mul 10).add
    (((((hasDerivAt_id θ).const_mul k).add_const (l * x)).pow 2).div_const 4)).add
    (((hasDerivAt_id θ).const_mul k).mul_const x)).deriv using 2
    <;> (try funext t) <;> (try dsimp) <;> ring

private lemma optimized_cross_deriv (k l θ x : ℝ) :
    deriv (fun t => deriv (fun s => 10 * s + (k * s + l * t) ^ 2 / 4 + k * s * t) θ) x =
      k + k * l / 2 := by
  simp only [optimized_type_deriv]
  convert (((hasDerivAt_id x).const_mul k).add
    ((hasDerivAt_const x 10).add
      ((((hasDerivAt_const x (k * θ)).add
        ((hasDerivAt_id x).const_mul l)).const_mul k).div_const 2))).deriv
    using 2
    <;> (try funext t) <;> (try dsimp) <;> ring

private lemma value_cross_of_formula (k l : ℝ) (v : ℝ × ℝ → ℝ)
    (hvalue : ∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
      v (θ, x) = 10 * θ + (k * θ + l * x) ^ 2 / 4 + k * θ * x)
    (θ x : ℝ) (hθ : θ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) :
    deriv (fun t => deriv (fun s => v (s, t)) θ) x = k + k * l / 2 := by
  have heq : (fun t => deriv (fun s => v (s, t)) θ) =ᶠ[𝓝 x]
      (fun t => deriv (fun s => 10 * s + (k * s + l * t) ^ 2 / 4 + k * s * t) θ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have hs : (fun s => v (s, t)) =ᶠ[𝓝 θ]
        (fun s => 10 * s + (k * s + l * t) ^ 2 / 4 + k * s * t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
      exact hvalue s hs t ht
    exact hs.deriv_eq
  rw [heq.deriv_eq, optimized_cross_deriv]

private lemma polynomial_instance (k l : ℝ) (hk : 0 ≤ k ∧ k ≤ 1) (hl : 0 ≤ l ∧ l ≤ 1) :
    ∃ (astar v : ℝ × ℝ → ℝ),
      (∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
        astar (θ, x) = (k * θ + l * x) / 2 ∧
        v (θ, x) = 10 * θ + (k * θ + l * x) ^ 2 / 4 + k * θ * x) ∧
      ContDiffOn ℝ 1 astar (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) ∧
      ContDiffOn ℝ 2 v (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) ∧
      (∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
        0 < deriv (fun t => v (t, x)) θ) ∧
      (∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
        0 ≤ deriv (fun t => deriv (fun s => v (s, t)) θ) x ∧
        deriv (fun t => deriv (fun s => v (s, t)) θ) x = k + k * l / 2) := by
  have hreg : ContDiffOn ℝ 2 (utility k l)
      (Set.Ioo 0 1 ×ˢ (Set.Ioo (-1) 3 ×ˢ Set.Ioo 0 1)) := by
    unfold utility
    fun_prop
  have hpos : ∀ θ ∈ Set.Ioo 0 1, ∀ a ∈ Set.Ioo (-1) 3, ∀ x ∈ Set.Ioo 0 1,
      0 < deriv (fun t => utility k l (t, a, x)) θ := by
    intro θ _ a ha x hx
    rw [utility_type_deriv]
    nlinarith [mul_nonneg hk.1 (by linarith [ha.1] : 0 ≤ a + 1), mul_nonneg hk.1 hx.1.le]
  have hconc : ∀ θ ∈ Set.Ioo 0 1, ∀ a ∈ Set.Ioo (-1) 3, ∀ x ∈ Set.Ioo 0 1,
      deriv (fun b => deriv (fun c => utility k l (θ, c, x)) b) a < 0 := by
    intro θ _ a _ x _
    rw [(utility_second_partials k l θ a x).1]
    norm_num
  have hta : ∀ θ ∈ Set.Ioo 0 1, ∀ a ∈ Set.Ioo (-1) 3, ∀ x ∈ Set.Ioo 0 1,
      0 ≤ deriv (fun b => deriv (fun t => utility k l (t, b, x)) θ) a := by
    intro θ _ a _ x _
    rw [(utility_second_partials k l θ a x).2.1]
    exact hk.1
  have hax : ∀ θ ∈ Set.Ioo 0 1, ∀ a ∈ Set.Ioo (-1) 3, ∀ x ∈ Set.Ioo 0 1,
      0 ≤ deriv (fun t => deriv (fun b => utility k l (θ, b, t)) a) x := by
    intro θ _ a _ x _
    rw [(utility_second_partials k l θ a x).2.2.1]
    exact hl.1
  have htx : ∀ θ ∈ Set.Ioo 0 1, ∀ a ∈ Set.Ioo (-1) 3, ∀ x ∈ Set.Ioo 0 1,
      0 ≤ deriv (fun t => deriv (fun s => utility k l (s, a, t)) θ) x := by
    intro θ _ a _ x _
    rw [(utility_second_partials k l θ a x).2.2.2]
    exact hk.1
  have hattain : ∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1, ∃ a ∈ Set.Ioo (-1) 3,
      ∀ b ∈ Set.Ioo (-1) 3, utility k l (θ, b, x) ≤ utility k l (θ, a, x) := by
    intro θ hθ x hx
    exact ⟨_, candidate_maximizes k l hk hl θ x hθ hx⟩
  obtain ⟨astar, v, hopt, huniq, hC, hv, hinc, hsc⟩ :=
    flowUtility_optimalAction_increasing_singleCrossing
      (Set.Ioo 0 1) (Set.Ioo (-1) 3) (Set.Ioo 0 1)
      ⟨isOpen_Ioo, Set.ordConnected_Ioo⟩ ⟨isOpen_Ioo, Set.ordConnected_Ioo⟩
      ⟨isOpen_Ioo, Set.ordConnected_Ioo⟩ (utility k l) hreg hpos hconc hta hax htx hattain
  have hformula : ∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
      astar (θ, x) = (k * θ + l * x) / 2 ∧
      v (θ, x) = 10 * θ + (k * θ + l * x) ^ 2 / 4 + k * θ * x := by
    intro θ hθ x hx
    have hc := candidate_maximizes k l hk hl θ x hθ hx
    have heq := huniq θ hθ x hx _ hc.1 hc.2
    refine ⟨heq.symm, ?_⟩
    rw [(hopt θ hθ x hx).2.2, ← heq]
    dsimp only [utility]
    ring
  refine ⟨astar, v, hformula, hC, hv, hinc, ?_⟩
  intro θ hθ x hx
  exact ⟨hsc θ hθ x hx, value_cross_of_formula k l v
    (fun s hs t ht => (hformula s hs t ht).2) θ x hθ hx⟩

example : ∃ (astar v : ℝ × ℝ → ℝ),
    (∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
      astar (θ, x) = (θ + x) / 2 ∧ v (θ, x) = 10 * θ + (θ + x) ^ 2 / 4 + θ * x) ∧
    (∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
      deriv (fun t => deriv (fun s => v (s, t)) θ) x = 3 / 2) := by
  obtain ⟨astar, v, hformula, _, _, _, hsc⟩ :=
    polynomial_instance 1 1 (by norm_num) (by norm_num)
  refine ⟨astar, v, ?_, ?_⟩
  · simpa only [one_mul] using hformula
  · intro θ hθ x hx
    have heq := (hsc θ hθ x hx).2
    norm_num at heq
    exact heq

example : ∃ (astar v : ℝ × ℝ → ℝ),
    (∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
      astar (θ, x) = x / 2 ∧ v (θ, x) = 10 * θ + x ^ 2 / 4) ∧
    (∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
      deriv (fun t => deriv (fun s => v (s, t)) θ) x = 0) := by
  obtain ⟨astar, v, hformula, _, _, _, hsc⟩ :=
    polynomial_instance 0 1 (by norm_num) (by norm_num)
  refine ⟨astar, v, ?_, ?_⟩
  · simpa only [zero_mul, one_mul, zero_add, add_zero] using hformula
  · intro θ hθ x hx
    simpa only [zero_mul, zero_div, add_zero] using (hsc θ hθ x hx).2

example : ∃ (astar v : ℝ × ℝ → ℝ),
    (∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
      astar (θ, x) = θ / 2 ∧ v (θ, x) = 10 * θ + θ ^ 2 / 4 + θ * x) ∧
    (∀ θ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
      deriv (fun t => deriv (fun s => v (s, t)) θ) x = 1) := by
  obtain ⟨astar, v, hformula, _, _, _, hsc⟩ :=
    polynomial_instance 1 0 (by norm_num) (by norm_num)
  refine ⟨astar, v, ?_, ?_⟩
  · simpa only [zero_mul, one_mul, add_zero] using hformula
  · intro θ hθ x hx
    simpa only [mul_zero, zero_div, add_zero] using (hsc θ hθ x hx).2

end DomainsTest.Economics.FlowUtilitySingleCrossing
