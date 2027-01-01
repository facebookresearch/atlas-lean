/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.CoordinateDescent
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for coordinate descent under a Polyak–Łojasiewicz bound

* For $f(x) = (x_0^2 + 4 x_1^2)/2$ with the constants $L = (1, 4)$, $\mu = 1$ and $f^* = 0$, from
  $x = (1, 1)$, where $f(x) = 5/2$: a uniformly drawn coordinate gives the mean value $5/4$, below
  the bound $(7/8)(5/2)$, and a coordinate drawn with the probabilities $(1/5, 4/5)$ gives $4/5$,
  below the bound $(4/5)(5/2)$.
* For $f(x) = (x_0^2 + x_1^2)/2$ with $L = 1$, the bound with the largest square holds with
  $\mu_1 = 1/2$, obtained from the Polyak–Łojasiewicz bound with $\mu = 1$; from $x = (1, 2)$ the
  greedy rule steps on the coordinate $1$ and reaches $(1, 0)$, with the value $1/2$ below the bound
  $(1/2)(5/2)$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace MathlibExtTest.Analysis.Convex.CoordinateDescent

open Finset MathlibExt.Analysis.Convex.CoordinateDescent

section Anisotropic

-- The function, its partial derivatives and its coordinate constants.
private noncomputable def f : (Fin 2 → ℝ) → ℝ := fun x => (x 0 ^ 2 + 4 * x 1 ^ 2) / 2

-- The coordinate constants.
private noncomputable def L : Fin 2 → ℝ := ![1, 4]

-- The partial derivatives.
private noncomputable def g : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j x => L j * x j

-- The coordinate constants are positive.
private lemma L_pos (j : Fin 2) : 0 < L j := by
  fin_cases j <;> simp [L]

-- The function is exactly quadratic along each coordinate.
private lemma smooth (x : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    f (Function.update x j (x j + t)) ≤ f x + t * g j x + L j / 2 * t ^ 2 := by
  fin_cases j <;> simp [f, g, L] <;> nlinarith [sq_nonneg t]

-- The Polyak–Łojasiewicz bound with `μ = 1`.
private lemma pl (x : Fin 2 → ℝ) : 2 * 1 * (f x - 0) ≤ ∑ j, g j x ^ 2 := by
  simp only [Fin.sum_univ_two, f, g, L]
  norm_num
  nlinarith [sq_nonneg (x 1)]

-- The function is nonnegative.
private lemma nonneg (x : Fin 2 → ℝ) : 0 ≤ f x := by
  simp only [f]
  positivity

/-- From $(1, 1)$, a uniformly drawn coordinate gives the mean value $5/4$, below the bound
$(7/8)(5/2)$. -/
example : (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j, (f (coordStep g L ![1, 1] j) - 0) = 5 / 4 ∧
    (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j, (f (coordStep g L ![1, 1] j) - 0) ≤
      (1 - 1 / (Fintype.card (Fin 2) * 4)) * (f ![1, 1] - 0) := by
  refine ⟨?_, (uniform_rate (Λ := 4) L_pos (fun j => by fin_cases j <;> simp [L])
    smooth nonneg pl).1 _⟩
  simp [Fin.sum_univ_two, coordStep, f, g, L, Function.update_apply]
  norm_num

/-- From $(1, 1)$, a coordinate drawn with the probabilities $(1/5, 4/5)$ gives the mean value
$4/5$, below the bound $(4/5)(5/2)$. -/
example : ∑ j, L j / (∑ k, L k) * (f (coordStep g L ![1, 1] j) - 0) = 4 / 5 ∧
    ∑ j, L j / (∑ k, L k) * (f (coordStep g L ![1, 1] j) - 0) ≤
      (1 - 1 / ∑ k, L k) * (f ![1, 1] - 0) := by
  refine ⟨?_, (weighted_rate L_pos smooth nonneg pl).1 _⟩
  simp [Fin.sum_univ_two, coordStep, f, g, L, Function.update_apply]
  norm_num

end Anisotropic

section Greedy

-- The isotropic function.
private noncomputable def f₂ : (Fin 2 → ℝ) → ℝ := fun x => (x 0 ^ 2 + x 1 ^ 2) / 2

-- Its partial derivatives.
private def g₂ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j x => x j

-- A coordinate of largest absolute partial derivative.
private noncomputable def σ : (Fin 2 → ℝ) → Fin 2 := fun x => if |x 1| ≤ |x 0| then 0 else 1

-- The selected coordinate has the largest absolute partial derivative.
private lemma σ_max (x : Fin 2 → ℝ) (j : Fin 2) : |g₂ j x| ≤ |g₂ (σ x) x| := by
  simp only [g₂, σ]
  split_ifs with h <;> fin_cases j <;> simp <;> linarith

-- The isotropic function is exactly quadratic along each coordinate, with `L = 1`.
private lemma smooth₂ (x : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    f₂ (Function.update x j (x j + t)) ≤ f₂ x + t * g₂ j x + 1 / 2 * t ^ 2 := by
  fin_cases j <;> simp [f₂, g₂] <;> nlinarith [sq_nonneg t]

-- The bound with the largest square and `μ₁ = 1 / 2`, from the Polyak–Łojasiewicz bound.
private lemma max₂ (x : Fin 2 → ℝ) : ∃ j, 2 * (1 / 2) * (f₂ x - 0) ≤ g₂ j x ^ 2 := by
  have h := (greedy_constants (f := f₂) (g := g₂) (fstar := 0) (μ := 1) (μ₁ := 0)).1
    (fun x => by simp only [Fin.sum_univ_two, f₂, g₂]; nlinarith) x
  simpa using h

/-- From $(1, 2)$ the greedy rule steps on the coordinate $1$ and reaches $(1, 0)$, with the value
$1/2$, below the bound $(1/2)(5/2)$; after $T$ steps the bound is $(1/2)^T (5/2)$. -/
example : σ ![1, 2] = 1 ∧ coordStep g₂ (fun _ => 1) ![1, 2] (σ ![1, 2]) = ![1, 0] ∧
    f₂ (coordStep g₂ (fun _ => 1) ![1, 2] (σ ![1, 2])) - 0 ≤ (1 - 1 / 2 / 1) * (f₂ ![1, 2] - 0) ∧
    ∀ T, f₂ ((fun x => coordStep g₂ (fun _ => 1) x (σ x))^[T] ![1, 2]) - 0 ≤
      (1 - 1 / 2 / 1) ^ T * (f₂ ![1, 2] - 0) := by
  have hr := greedy_rate (f := f₂) (g := g₂) (fstar := 0) one_pos σ σ_max smooth₂
    (fun x => by simp only [f₂]; positivity) max₂
  have hσ : σ ![1, 2] = 1 := by simp [σ]
  refine ⟨hσ, ?_, hr.1 _, fun T => hr.2 T _⟩
  rw [hσ]
  ext j
  fin_cases j <;> simp [coordStep, g₂]

end Greedy

end MathlibExtTest.Analysis.Convex.CoordinateDescent
