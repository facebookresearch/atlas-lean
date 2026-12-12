/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Biology.BackdoorAdjustment
import CSLibExtTest.MachineLearning.GraphicalModels.CausalAdjustmentTests

/-! # Tests for joint back-door adjustment

The network `U → X`, `U → W`, `X → Y`, `W → Y` (nodes `0, 1, 2, 3`) of the back-door tests, with
treatment set `{X}`, outcome set `{Y}` and adjustment set `{W}`:

* the back-door formula in one stratum, `BayesNet.backdoor_adjustment_finset`, applies with its
  hypotheses discharged;
* the joint back-door formula `joint_backdoor_adjustment` applies to the tagged network with the
  same graph, every node `Bool`-valued with fair tables, with its back-door and positivity
  hypotheses discharged.

Source: J. Pearl, "Causal diagrams for empirical research", Biometrika 82(4) (1995), 669–688,
§3.1, Definition 3 and Theorem 1.
-/

namespace CSLibExtTest.Biology.BackdoorAdjustment

open Cslib.MachineLearning GraphicalModels Convexity Finset MetaMathlibExt.FiniteWeight
open Cslib.MachineLearning.CausalAdjustmentTests
open WantedExt.Biology.BackdoorAdjustmentWanted

set_option autoImplicit false

/-- `{W}` satisfies the back-door criterion for `(X, Y)` in the test network. -/
theorem bd_criterion : bdNet.BackdoorCriterion 1 3 {2} := by
  refine ⟨fun z hz h => ?_, bd_block⟩
  rw [mem_singleton] at hz
  subst hz
  have := bd_desc h
  simp at this

/-- **Non-vacuity of the stratum formula**: for the test network and every assignment `x`,
`P(Y, W | do(X)) = P(W) P(X, Y, W) / P(X, W)` at the values of `x`. -/
example (x : Fin 4 → Bool) :
    marginal (bdNet.mutilateSet {1} x).joint ↑(({3} : Finset (Fin 4)) ∪ {2}) x =
      marginal bdNet.joint ↑({2} : Finset (Fin 4)) x *
        (marginal bdNet.joint ↑(({3} : Finset (Fin 4)) ∪ {1} ∪ {2}) x /
          marginal bdNet.joint ↑(({1} : Finset (Fin 4)) ∪ {2}) x) := by
  classical
  refine bdNet.backdoor_adjustment_finset (by decide) (by decide) (by decide) ⟨3, by simp⟩
    (fun i hi j hj => ?_) x fun _ => ?_
  · rw [mem_singleton] at hi hj
    subst hi hj
    exact bd_criterion
  · rw [marginal_coe]
    exact ne_of_gt (sum_pos (fun y _ => bd_joint_pos y) ⟨x, by simp⟩)

/-- The fair coin on `Bool`. -/
noncomputable def fair : StdSimplex ℝ Bool := coin (1 / 2) (by norm_num) (by norm_num)

/-- The tagged network with the graph of the test network, every node `Bool`-valued, and every
table the fair coin. -/
noncomputable def tagNet : BayesNet (Σ _ : Fin 4, Bool) 4 :=
  taggedBayesNet (fun _ : Fin 4 => Bool) bdPa fun _ _ => fair

/-- Every correctly tagged configuration of the tagged network has positive probability. -/
theorem tagNet_joint_pos (x : Fin 4 → Bool) :
    0 < tagNet.joint (fun k => ⟨k, x k⟩) := by
  classical
  rw [BayesNet.joint_eq_prod]
  refine prod_pos fun k _ => ?_
  simp only [tagNet, taggedBayesNet, implies_true, dite_true]
  rw [StdSimplex.weights_map]
  rw [Finsupp.mapDomain_apply_of_injective (f := Sigma.mk k) fun a b h => by simpa using h]
  cases x k <;> norm_num [fair, coin_true, coin_false]

/-- **Non-vacuity of the joint formula**: its back-door and positivity hypotheses hold for the
tagged test network, with treatment `X = true`, outcome `Y = true` and adjustment set `{W}`. -/
example : True := by
  classical
  have := joint_backdoor_adjustment (fun _ : Fin 4 => Bool) bdPa (fun _ _ => fair)
    {1} {3} {2} (by decide) (by decide) (by decide) ⟨1, by simp⟩ ⟨3, by simp⟩ (fun _ => true)
    (fun i hi j hj => by
      rw [mem_singleton] at hi hj
      subst hi hj
      exact bd_criterion)
    (fun z _ => sum_pos (fun y _ => tagNet_joint_pos y)
      ⟨fun k => if h : k ∈ ({2} : Finset (Fin 4)) then z ⟨k, h⟩ else true, by
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨funext fun k => ?_, funext fun k => ?_⟩
        · obtain ⟨k, hk⟩ := k
          rw [mem_singleton] at hk
          subst hk
          simp
        · simp [k.2]⟩)
    (fun _ => true)
  trivial

end CSLibExtTest.Biology.BackdoorAdjustment
