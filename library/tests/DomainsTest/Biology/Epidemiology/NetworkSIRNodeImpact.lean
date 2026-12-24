/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.NetworkSIRNodeImpact
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for linear positive-system bounds on network SIR cost

* On a network with spreading rates $\beta_{ij} \ge 0$ and recovery rates $\delta_i \ge 0$, the
  disease-free mean-field state lies below the linearization, so the linearized flow $e^{tA}$,
  with $A = \beta - \operatorname{diag}(\delta)$, keeps nonnegative states nonnegative for
  $t \ge 0$.
* On the two-node network in which node $0$ is infected by node $1$ at rate $1$, with recovery
  rates $1$ and $2$, the node impact program with cost vector $(1, 1)$ and discount rate $0$ is
  feasible at $q = (1, 1)$, so $A$ is Hurwitz with no eigenvalue computation, and the undiscounted
  linear cost of a nonnegative initial state $x_0$ is at most $x_{0,0} + x_{0,1}$.
-/

namespace DomainsTest.Biology.NetworkSIRNodeImpact

open Matrix MeasureTheory Set Domains.Biology.Epidemiology.NetworkSIRNodeImpact

/-- The linearized flow of a network keeps nonnegative states nonnegative: the disease-free
mean-field state $\chi = z = 0$ lies below it. -/
theorem flow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Matrix ι ι ℝ)
    (hβ : ∀ i j, 0 ≤ β i j) (δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i) (x₀ : ι → ℝ) (hx₀ : 0 ≤ x₀)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ NormedSpace.exp (t • (β - diagonal δ)) *ᵥ x₀ :=
  (meanField_le_linearization β hβ δ hδ (fun _ => 0) (fun _ => 0)
    (fun s _ => (hasDerivAt_const s (0 : ι → ℝ)).congr_deriv (by funext i; simp))
    (fun s _ => (hasDerivAt_const s (0 : ι → ℝ)).congr_deriv (by funext i; simp))
    le_rfl le_rfl (fun i => by simp) x₀ hx₀ 0 le_rfl 0).2.1 t ht

/-- The spreading rates of the two-node network: node $0$ is infected by node $1$ at rate $1$. -/
abbrev βEx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The recovery rates $1$ and $2$ of the two-node network. -/
abbrev δEx : Fin 2 → ℝ := ![1, 2]

theorem βEx_nonneg : ∀ i j, 0 ≤ βEx i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [βEx]

/-- The point $q = (1, 1)$ satisfies the constraints of the node impact program with cost vector
$(1, 1)$ and discount rate $0$. -/
theorem feasible_ones :
    (![1, 1] : Fin 2 → ℝ) ᵥ* (βEx - diagonal δEx) - (0 : ℝ) • ![1, 1] ≤ -![1, 1] := by
  intro i
  fin_cases i <;>
    simp [vecMul, dotProduct, Fin.sum_univ_two, βEx, δEx, diagonal_apply, one_add_one_eq_two]

/-- Feasibility of the node impact program shows that $A = \beta - \operatorname{diag}(\delta)$ of
the two-node network is Hurwitz. -/
theorem ex_hurwitz :
    (βEx - diagonal δEx - (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitz :=
  (nodeImpact_feasible_iff βEx βEx_nonneg δEx 0 ![1, 1] (fun i => by fin_cases i <;> simp)).1
    ⟨![1, 1], fun i => by fin_cases i <;> simp, feasible_ones⟩

/-- The undiscounted linear cost of a nonnegative initial state of the two-node network with cost
vector $(1, 1)$ is at most $x_{0,0} + x_{0,1}$. -/
theorem ex_cost_le (x₀ : Fin 2 → ℝ) (hx₀ : 0 ≤ x₀) :
    ∫ t in Ioi 0, Real.exp (-(0 * t)) *
        ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ (NormedSpace.exp (t • (βEx - diagonal δEx)) *ᵥ x₀)) ≤
      x₀ 0 + x₀ 1 := by
  have h := nodeImpact βEx βEx_nonneg δEx 0 ![1, 1] (fun i => by fin_cases i <;> simp) ex_hurwitz
  dsimp only at h
  obtain ⟨hJ, -, -, hopt⟩ := h
  rw [hJ x₀]
  calc _ ≤ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x₀ :=
        dotProduct_le_dotProduct_of_nonneg_right
          (hopt ![1, 1] (fun i => by fin_cases i <;> simp) feasible_ones).1 hx₀
    _ = x₀ 0 + x₀ 1 := by simp [dotProduct, Fin.sum_univ_two]

end DomainsTest.Biology.NetworkSIRNodeImpact
