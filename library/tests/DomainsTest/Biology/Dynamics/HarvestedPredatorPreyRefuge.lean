/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.HarvestedPredatorPreyRefuge
import Mathlib.Tactic.NormNum

/-!
# Tests for the harvested predator–prey system with refuge

A numeric instance with $r = k = p = e = q_1 = q_2 = 1$, $m = 1/2$, $a = 0$ and $d = 1/4$.

* At $(x, y) = (1/2, 1/4)$ with efforts $E_1 = 9/32$ and $E_2 = 3/16$, both growth rates vanish.
  With prices $p_1 = 2$, $p_2 = 4$ and costs $c_1 = c_2 = 1$, the point is a bionomic equilibrium
  at which neither fishery makes a loss, with $x = c_1/(p_1q_1)$ and $y = c_2/(p_2q_2)$.
* With prices $p_1 = 2$, $p_2 = 10$ and costs $c_1 = 2$, $c_2 = 1$, the same point is a bionomic
  equilibrium at which the net revenue of the prey fishery is not zero.
* With prices $p_1 = 2$, $p_2 = 4$ and costs $c_1 = 2$, $c_2 = 1$, the point
  $(x, y, E_1, E_2) = (25/32, 1/4, 0, 111/256)$ is a bionomic equilibrium at which neither fishery
  makes a loss and the prey cost per unit effort exceeds the prey revenue per unit effort; the prey
  fishery is closed and $y = c_2/(p_2q_2)$.
* The constant solution at $(1/2, 1/4)$ keeps $my < 1$ and satisfies the boundedness estimates.
* With prices $p_1 = 3$, $p_2 = 5$, costs $c_1 = c_2 = 1$ and effort bounds $1$, the constant
  solution at $(1/2, 1/4)$ with efforts $9/32$, $3/16$ and adjoint variables
  $\lambda_1(t) = \lambda_2(t) = e^{-\delta t}$ satisfies the interior maximum condition, and its
  shadow prices are $p_1 - c_1/(q_1x) = 1$ and $p_2 - c_2/(q_2y) = 1$ at every time $t \ge 0$.
-/

open Real Domains.Biology.Dynamics.HarvestedPredatorPreyRefuge

namespace DomainsTest.Biology.Dynamics.HarvestedPredatorPreyRefuge

/-- The numeric instance: $r = k = p = e = q_1 = q_2 = 1$, $m = 1/2$, $a = 0$, $d = 1/4$. -/
private noncomputable def P : Params where
  r := 1
  k := 1
  p := 1
  m := 1 / 2
  a := 0
  e := 1
  d := 1 / 4
  q₁ := 1
  q₂ := 1
  r_pos := one_pos
  k_pos := one_pos
  a_nonneg := le_rfl
  e_pos := one_pos
  d_pos := by norm_num
  q₂_nonneg := zero_le_one

private theorem preyRate_eq : P.preyRate (9 / 32) (1 / 2) (1 / 4) = 0 := by
  rw [Params.preyRate_def]
  norm_num [P]

private theorem predatorRate_eq : P.predatorRate (3 / 16) (1 / 2) (1 / 4) = 0 := by
  rw [Params.predatorRate_def]
  norm_num [P]

/-- The point is a bionomic equilibrium for prices $2, 4$ and costs $1, 1$. -/
private theorem bionomic : P.IsBionomicEquilibrium 2 4 1 1 (1 / 2) (1 / 4) (9 / 32) (3 / 16) :=
  P.isBionomicEquilibrium_iff.mpr ⟨preyRate_eq, predatorRate_eq, by norm_num [P]⟩

/-- There neither fishery makes a loss, and $x = c_1/(p_1q_1)$ and $y = c_2/(p_2q_2)$. -/
example : (1 / 2 : ℝ) = 1 / (2 * P.q₁) ∧ (1 / 4 : ℝ) = 1 / (4 * P.q₂) :=
  ⟨bionomic.prey_eq P (by norm_num [P]) (by norm_num [P]) (by norm_num) (by norm_num [P]),
    bionomic.predator_eq P (by norm_num [P]) (by norm_num [P]) (by norm_num) (by norm_num [P])⟩

/-- For prices $2, 10$ and costs $2, 1$ the point is a bionomic equilibrium at which the net revenue
of the prey fishery is not zero. -/
example : P.IsBionomicEquilibrium 2 10 2 1 (1 / 2) (1 / 4) (9 / 32) (3 / 16) ∧
    (2 * P.q₁ * (1 / 2) - 2) * (9 / 32 : ℝ) ≠ 0 :=
  ⟨P.isBionomicEquilibrium_iff.mpr ⟨preyRate_eq, predatorRate_eq, by norm_num [P]⟩,
    by norm_num [P]⟩

/-- For prices $2, 4$ and costs $2, 1$, the point $(25/32, 1/4, 0, 111/256)$ is a bionomic
equilibrium. -/
private theorem bionomicClosed :
    P.IsBionomicEquilibrium 2 4 2 1 (25 / 32) (1 / 4) 0 (111 / 256) :=
  P.isBionomicEquilibrium_iff.mpr
    ⟨by rw [Params.preyRate_def]; norm_num [P], by rw [Params.predatorRate_def]; norm_num [P],
      by norm_num [P]⟩

/-- There neither fishery makes a loss and the prey cost $2$ per unit effort exceeds the prey
revenue $25/16$ per unit effort; the prey effort is $0$ and $y = c_2/(p_2q_2)$. -/
example : (0 : ℝ) = 0 ∧ (1 / 4 : ℝ) = 1 / (4 * P.q₂) :=
  ⟨bionomicClosed.prey_effort_eq_zero P (by norm_num [P]) (by norm_num [P]) (by norm_num [P]),
    bionomicClosed.predator_eq P (by norm_num [P]) (by norm_num [P]) (by norm_num)
      (by norm_num [P])⟩

/-- The constant solution at the biological equilibrium. -/
private theorem isSolution_const :
    P.IsSolution (9 / 32) (3 / 16) (fun _ => 1 / 2) (fun _ => 1 / 4) :=
  P.isSolution_iff.mpr fun t _ =>
    ⟨by simpa only [preyRate_eq] using hasDerivAt_const t (1 / 2 : ℝ),
      by simpa only [predatorRate_eq] using hasDerivAt_const t (1 / 4 : ℝ)⟩

example (t : ℝ) (ht : 0 ≤ t) : P.m * (1 / 4) < 1 :=
  Params.IsSolution.mul_lt_one P (by norm_num) isSolution_const (by norm_num [P]) t ht

example : 0 < P.zeta (3 / 16) := P.zeta_pos (by norm_num)

/-- The constants of the boundedness estimate at efforts $9/32$ and $3/16$: $\zeta = 7/16$ and
$\kappa = (1 + 7/16 - 9/32)^2/4 = 1369/4096$. -/
example : P.zeta (3 / 16) = 7 / 16 ∧ P.kappa (9 / 32) (3 / 16) = 1369 / 4096 := by
  rw [Params.kappa_def, Params.zeta_def]
  norm_num [P]

/-- The net revenue at the test point for prices $2, 4$ and costs $1, 1$, and the Hamiltonian
there at time $0$ with adjoint variables $1, 1$: both are $0$. -/
example : P.netRevenue 2 4 1 1 (9 / 32) (3 / 16) (1 / 2) (1 / 4) = 0 ∧
    P.hamiltonian 2 4 1 1 0 0 (1 / 2) (1 / 4) (9 / 32) (3 / 16) 1 1 = 0 := by
  refine ⟨by rw [Params.netRevenue_def]; norm_num [P], ?_⟩
  rw [Params.hamiltonian_def, preyRate_eq, predatorRate_eq, Params.netRevenue_def]
  norm_num [P]

example (t : ℝ) (ht : 0 ≤ t) :
    (1 / 2 : ℝ) + 1 / 4 / P.e ≤
      max (P.kappa (9 / 32) (3 / 16) / P.zeta (3 / 16)) (1 / 2 + 1 / 4 / P.e) :=
  (Params.IsSolution.bounded P (by norm_num) isSolution_const (by norm_num) (by norm_num) ht).2.2

example : ∀ᶠ _t : ℝ in Filter.atTop, 0 < (1 / 2 : ℝ) ∧ 0 < (1 / 4 : ℝ) ∧
    (1 / 2 : ℝ) + 1 / 4 / P.e ≤ P.kappa (9 / 32) (3 / 16) / P.zeta (3 / 16) + 1 :=
  Params.IsSolution.eventually_le P (by norm_num) isSolution_const (by norm_num) (by norm_num)
    one_pos

/-- For prices $3, 5$, costs $1, 1$ and effort bounds $1$, the constant solution with efforts
$9/32$, $3/16$ and adjoint variables $e^{-\delta t}$ satisfies the interior maximum condition. -/
private theorem interiorMax (δ : ℝ) :
    P.IsInteriorHamiltonianMax 3 5 1 1 δ 1 1 (fun _ => 1 / 2) (fun _ => 1 / 4)
      (fun _ => 9 / 32) (fun _ => 3 / 16) (fun t => exp (-δ * t)) (fun t => exp (-δ * t)) := by
  refine P.isInteriorHamiltonianMax_iff.mpr fun t _ =>
    ⟨by norm_num, by norm_num, fun F₁ _ F₂ _ => ?_⟩
  have h := P.hamiltonian_sub_hamiltonian 3 5 1 1 δ t (1 / 2) (1 / 4) (9 / 32) (3 / 16) F₁ F₂
    (exp (-δ * t)) (exp (-δ * t))
  -- Both switching functions vanish.
  have h0 : (exp (-δ * t) * (3 * P.q₁ * (1 / 2) - 1) - exp (-δ * t) * (P.q₁ * (1 / 2))) *
      (F₁ - 9 / 32) + (exp (-δ * t) * (5 * P.q₂ * (1 / 4) - 1) - exp (-δ * t) * (P.q₂ * (1 / 4))) *
      (F₂ - 3 / 16) = 0 := by
    norm_num [P]
  linarith

/-- Its shadow prices are $1$ at every time $t \ge 0$. -/
example (δ t : ℝ) (ht : 0 ≤ t) :
    exp (δ * t) * exp (-δ * t) = 3 - 1 / (P.q₁ * (1 / 2)) ∧
      exp (δ * t) * exp (-δ * t) = 5 - 1 / (P.q₂ * (1 / 4)) :=
  (interiorMax δ).shadowPrice_eq_of_steady P (fun _ _ => rfl) (fun _ _ => rfl) (by norm_num [P])
    (by norm_num [P]) ht

/-- At $x = 1$ with $p_1 = 2$, $c_1 = q_1 = 1$, the singular-arc shadow price is
$p_1 - c_1/(q_1x) = 1$: at $t = 0$ the switching function vanishes for $\lambda_1 = 1$. -/
example (δ : ℝ) : exp (-δ * 0) * (2 * P.q₁ * 1 - 1) - 1 * (P.q₁ * 1) = 0 :=
  (P.singular_prey_iff (by norm_num [P])).mpr (by norm_num [P])

example (δ : ℝ) : 1 * P.q₂ * 1 * exp (δ * 0) = 2 * P.q₂ * 1 - 1 :=
  (P.singular_predator_iff_userCost).mp (by norm_num [P])

end DomainsTest.Biology.Dynamics.HarvestedPredatorPreyRefuge
