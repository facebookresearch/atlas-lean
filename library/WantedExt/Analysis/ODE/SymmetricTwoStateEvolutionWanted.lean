/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact evolution of the system x' = x + 2y, y' = 2x + y

`exact_evolution_of_symmetric_two_state_system` states the exponential of `t` times the
coefficient matrix of this planar linear system in closed form, that it carries the initial
values of every solution to its values at time `t`, and the solution with `x(0) = 4` and
`y(0) = 2`. The examples below check the closed form at `t = 0` and that the stated particular
solution has those initial values and solves the system.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*][lebl2026diffyqs]
-/

@[expose] public section

namespace WantedExt.Analysis.ODE.SymmetricTwoStateEvolutionWanted

open MathlibExt.Analysis.ODE.Caratheodory ProbabilityTheory

/-- **Exact evolution matrix for the system $x' = x + 2y$, $y' = 2x + y$.**
Let $A = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$, and for $t \in \mathbb{R}$ let
$E(t) = e^{tA} = \sum_{k \ge 0} (tA)^k / k!$. Call a pair of functions
$x, y : \mathbb{R} \to \mathbb{R}$ a solution when both are differentiable at every
$t \in \mathbb{R}$ with $x'(t) = x(t) + 2 y(t)$ and $y'(t) = 2 x(t) + y(t)$. Then:

1. for every $t \in \mathbb{R}$, $E(t) = \frac12 \begin{pmatrix} e^{3t} + e^{-t} & e^{3t} - e^{-t}
   \\ e^{3t} - e^{-t} & e^{3t} + e^{-t} \end{pmatrix}$;
2. a pair $(x, y)$ is a solution exactly when the column $(x(t), y(t))^{\mathsf T}$ equals
   $E(t)$ applied to the column $(x(0), y(0))^{\mathsf T}$ for every $t \in \mathbb{R}$;
3. a pair $(x, y)$ is a solution with $x(0) = 4$ and $y(0) = 2$ exactly when
   $x(t) = 3 e^{3t} + e^{-t}$ and $y(t) = 3 e^{3t} - e^{-t}$ for every $t \in \mathbb{R}$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§3.8.3,
Example 3.8.1, pp. 172–173, and §3.8.1, Theorem 3.8.1, p. 169)][lebl2026diffyqs], where
Theorem 3.8.1 is stated for any square coefficient matrix. -/
theorem_wanted exact_evolution_of_symmetric_two_state_system :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
    let IsSolution : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun x y =>
      ∀ t, HasFDerivAt x (ContinuousLinearMap.toSpanSingleton ℝ (x t + 2 * y t)) t ∧
        HasFDerivAt y (ContinuousLinearMap.toSpanSingleton ℝ (2 * x t + y t)) t
    (∀ t : ℝ, ctmcTransition A t =
      (1 / 2 : ℝ) • !![Real.exp (3 * t) + Real.exp (-t), Real.exp (3 * t) - Real.exp (-t);
        Real.exp (3 * t) - Real.exp (-t), Real.exp (3 * t) + Real.exp (-t)]) ∧
    (∀ x y : ℝ → ℝ, IsSolution x y ↔
      ∀ t, ![x t, y t] = matrixOperator (ctmcTransition A t) ![x 0, y 0]) ∧
    ∀ x y : ℝ → ℝ, IsSolution x y ∧ x 0 = 4 ∧ y 0 = 2 ↔
      ∀ t, x t = 3 * Real.exp (3 * t) + Real.exp (-t) ∧
        y t = 3 * Real.exp (3 * t) - Real.exp (-t)

/-- At `t = 0` the closed form of item 1 is the identity matrix. -/
example : (1 / 2 : ℝ) • !![Real.exp (3 * 0) + Real.exp (-0), Real.exp (3 * 0) - Real.exp (-0);
    Real.exp (3 * 0) - Real.exp (-0), Real.exp (3 * 0) + Real.exp (-0)] =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The particular solution of item 3 has the initial values `x(0) = 4` and `y(0) = 2`. -/
example : 3 * Real.exp (3 * 0) + Real.exp (-0) = 4 ∧ 3 * Real.exp (3 * 0) - Real.exp (-0) = 2 := by
  norm_num

/-- The particular solution of item 3 solves the system at every time. -/
example (t : ℝ) :
    HasFDerivAt (fun s => 3 * Real.exp (3 * s) + Real.exp (-s))
      (ContinuousLinearMap.toSpanSingleton ℝ ((3 * Real.exp (3 * t) + Real.exp (-t)) +
        2 * (3 * Real.exp (3 * t) - Real.exp (-t)))) t ∧
    HasFDerivAt (fun s => 3 * Real.exp (3 * s) - Real.exp (-s))
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * (3 * Real.exp (3 * t) + Real.exp (-t)) +
        (3 * Real.exp (3 * t) - Real.exp (-t)))) t := by
  have h3 : HasDerivAt (fun s => Real.exp (3 * s)) (Real.exp (3 * t) * 3) t := by
    simpa using ((hasDerivAt_id t).const_mul 3).exp
  have hm : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * -1) t := by
    simpa using (hasDerivAt_neg t).exp
  constructor
  · refine HasDerivAt.hasFDerivAt ?_
    convert (h3.const_mul 3).add hm using 1
    ring
  · refine HasDerivAt.hasFDerivAt ?_
    convert (h3.const_mul 3).sub hm using 1
    ring

end WantedExt.Analysis.ODE.SymmetricTwoStateEvolutionWanted
