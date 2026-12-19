/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.FollowThePerturbedLeader
import CSLibExt.MachineLearning.FollowTheLeader
public import Mathlib.Tactic.NormNum

/-!
# Follow the perturbed leader tests

Checks with two experts, represented by the basis vectors $e_0, e_1$ of $\mathbb{R}^2$.

* When both experts have the same cumulative loss, the leader is the first expert; otherwise it
  is the expert with the smaller loss.
* After the loss vector $(1/2, 0)$, follow the perturbed leader with $\varepsilon = 1$ plays the
  second expert at the perturbation $u = 0$ and the first at $u = (0, 1)$.
* The hypotheses of the bounds hold with $D = R = 1$ and $A = 2$, and $D = 1$ is attained:
  $\langle e_0 - e_1, (1, 0) \rangle = 1$.
* On the losses $(1/2, 0), (0, 1), (1, 0), (0, 1), \ldots$, on which every follow-the-leader
  player has regret at least $T/2 - 1$ against the second expert, follow the perturbed leader
  has expected regret at most $1/\varepsilon + 2 \varepsilon T$ for every $\varepsilon > 0$, and
  at most $2\sqrt{2T}$ at $\varepsilon = \sqrt{1/(2T)}$, through both the tuned bound and the
  experts bound.
-/

namespace Cslib.MachineLearning.FollowThePerturbedLeader

open Finset MeasureTheory
open Cslib.MachineLearning.FollowTheLeader

/-- Test decisions: two experts, as the basis vectors of $\mathbb{R}^2$. -/
private noncomputable def e2 : Fin 2 → Fin 2 → ℝ := fun b => Pi.single b 1

private theorem e2_dotProduct (b : Fin 2) (x : Fin 2 → ℝ) : e2 b ⬝ᵥ x = x b := by
  simp [e2, single_dotProduct]

/-- Ties go to the first expert. -/
example : leader e2 0 = 0 := by
  rw [leader_eq_iff]
  simp

/-- Otherwise the leader is the expert with the smaller cumulative loss. -/
example : leader e2 ![1, 0] = 1 := by
  rw [leader_eq_iff]
  simp only [e2_dotProduct, Fin.forall_fin_two]
  norm_num

/-- After the loss vector $(1/2, 0)$, the unperturbed leader is the second expert. -/
example : fpl e2 adversarialLoss 1 0 1 = 1 := by
  rw [fpl, leader_eq_iff]
  simp only [range_one, sum_singleton, adversarialLoss_zero, smul_zero, add_zero, e2_dotProduct,
    Fin.forall_fin_two]
  norm_num

/-- The perturbation $(0, 1)$ turns the leader to the first expert. -/
example : fpl e2 adversarialLoss 1 ![0, 1] 1 = 0 := by
  rw [fpl, leader_eq_iff]
  simp only [range_one, sum_singleton, adversarialLoss_zero, inv_one, one_smul, e2_dotProduct,
    Fin.forall_fin_two, Pi.add_apply]
  norm_num

/-- $D = 1$ bounds $\langle e_a - e_b, u \rangle$ on the cube. -/
private theorem e2_hD : ∀ a b, ∀ u ∈ Set.Icc (0 : Fin 2 → ℝ) 1, (e2 a - e2 b) ⬝ᵥ u ≤ 1 := by
  intro a b u hu
  rw [sub_dotProduct, e2_dotProduct, e2_dotProduct]
  have h1 : 0 ≤ u b := hu.1 b
  have h2 : u a ≤ 1 := hu.2 a
  linarith

/-- $D = 1$ is attained on the cube. -/
example : (e2 0 - e2 1) ⬝ᵥ ![1, 0] = 1 := by
  rw [sub_dotProduct, e2_dotProduct, e2_dotProduct]
  simp

/-- $R = 1$ bounds the cost differences of the test losses. -/
private theorem e2_hR (T : ℕ) : ∀ a b, ∀ t < T, (e2 a - e2 b) ⬝ᵥ adversarialLoss t ≤ 1 := by
  intro a b t _
  rw [sub_dotProduct, e2_dotProduct, e2_dotProduct]
  linarith [(adversarialLoss_mem_Icc t a).2, (adversarialLoss_mem_Icc t b).1]

/-- $A = 2$ bounds the $\ell^1$ norms of the test losses. -/
private theorem e2_hA (T : ℕ) : ∀ t < T, ∑ i, |adversarialLoss t i| ≤ 2 := by
  intro t _
  rw [Fin.sum_univ_two, abs_of_nonneg (adversarialLoss_mem_Icc t 0).1,
    abs_of_nonneg (adversarialLoss_mem_Icc t 1).1]
  linarith [(adversarialLoss_mem_Icc t 0).2, (adversarialLoss_mem_Icc t 1).2]

/-- The bound for every positive parameter on the test losses: regret at most
$1/\varepsilon + 2\varepsilon T$ against the second expert. -/
example (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∫ u in Set.Icc (0 : Fin 2 → ℝ) 1,
        ∑ t ∈ range T, adversarialLoss t (fpl e2 adversarialLoss ε u t) ≤
      ∑ t ∈ range T, adversarialLoss t 1 + 1 / ε + 2 * ε * T := by
  have h := (setIntegral_cost_fpl_le e2 adversarialLoss e2_hD (e2_hR T) (e2_hA T) 1).1 ε hε
  simp only [e2_dotProduct] at h
  linarith

/-- The tuned bound on the test losses: regret at most $2\sqrt{2T}$ against the second expert. -/
example (T : ℕ) :
    ∫ u in Set.Icc (0 : Fin 2 → ℝ) 1,
        ∑ t ∈ range T, adversarialLoss t (fpl e2 adversarialLoss (√(1 / (2 * T))) u t) ≤
      ∑ t ∈ range T, adversarialLoss t 1 + 2 * √(2 * T) := by
  have h := (setIntegral_cost_fpl_le e2 adversarialLoss e2_hD (e2_hR T) (e2_hA T) 1).2.1
  simp only [e2_dotProduct, one_mul] at h
  exact h

/-- The experts bound on the test losses gives the same $2\sqrt{2T}$. -/
example (T : ℕ) :
    ∫ u in Set.Icc (0 : Fin 2 → ℝ) 1, ∑ t ∈ range T,
        adversarialLoss t (fpl (fun b => Pi.single b 1) adversarialLoss (√(1 / (2 * T))) u t) ≤
      ∑ t ∈ range T, adversarialLoss t 1 + 2 * √(2 * T) := by
  have h := (setIntegral_cost_fpl_le e2 adversarialLoss e2_hD (e2_hR T) (e2_hA T) 1).2.2
    adversarialLoss fun t _ i => adversarialLoss_mem_Icc t i
  simpa using h

end Cslib.MachineLearning.FollowThePerturbedLeader
