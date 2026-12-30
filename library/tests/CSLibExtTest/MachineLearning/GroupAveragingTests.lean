/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GroupAveraging
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for averaging a predictor over a group

For an input uniform on $\{-1, 1\}$ (the units of $\mathbb Z$), one label of value $0$, the group
$\{\pm 1\}$ acting by multiplication and the predictor $f(x) = x$:

* the average of $f$ over the group is $0$ at both inputs;
* the squared risk of $f$ is $1$, that of its average is $0$, and the mean variance of $f$ on the
  orbits is $1$, as the exact gap says;
* for the loss $e^u$, convex in the prediction $u$, the risk of the average is at most that of
  $f$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace CSLibExtTest.MachineLearning.GroupAveraging

open Finset Cslib.MachineLearning.GroupAveraging
open scoped BigOperators

-- the predictor `f(x) = x` on the units of `ℤ`
private noncomputable def f : ℤˣ → ℝ := fun x => ((x : ℤ) : ℝ)

-- the uniform law on the two inputs, with one label
private noncomputable def P : ℤˣ → Unit → ℝ := fun _ _ => 1 / 2

-- the sums over the units of `ℤ`
private lemma sum_units (F : ℤˣ → ℝ) : ∑ x, F x = F 1 + F (-1) :=
  Fintype.sum_eq_add 1 (-1) (by decide) fun x hx =>
    ((Int.units_eq_one_or x).elim (fun h => absurd h hx.1) fun h => absurd h hx.2)

-- the average of `f` over the group vanishes
private lemma average_eq_zero (x : ℤˣ) : 𝔼 g : ℤˣ, f (g • x) = 0 := by
  rw [Finset.expect_eq_sum_div_card, sum_units, card_univ, Fintype.card_units_int]
  simp [f]

/-- The average of $f(x) = x$ over the group $\{\pm 1\}$ is $0$, the squared risk of $f$ is $1$,
that of its average is $0$, and the mean variance of $f$ on the orbits is $1$. -/
example :
    (∀ x : ℤˣ, 𝔼 g : ℤˣ, f (g • x) = 0) ∧
      ∑ x, ∑ y, P x y * (f x - 0) ^ 2 = 1 ∧
      ∑ x, ∑ y, P x y * (𝔼 g : ℤˣ, f (g • x) - 0) ^ 2 = 0 ∧
      ∑ x, ∑ y, P x y * 𝔼 g : ℤˣ, (f (g • x) - 𝔼 g' : ℤˣ, f (g' • x)) ^ 2 = 1 := by
  have hP : ∀ (g : ℤˣ) x y, P (g • x) y = P x y := fun _ _ _ => rfl
  have hR : ∑ x, ∑ y, P x y * (f x - 0) ^ 2 = 1 := by
    rw [sum_units]
    simp [P, f]
    norm_num
  have hbar : ∑ x, ∑ y, P x y * (𝔼 g : ℤˣ, f (g • x) - 0) ^ 2 = 0 := by
    simp only [average_eq_zero]
    simp
  refine ⟨average_eq_zero, hR, hbar, ?_⟩
  have h := sq_risk_eq_add hP (fun _ => (0 : ℝ)) f
  rw [hR, hbar, zero_add] at h
  exact h.symm

/-- For the loss $e^u$, convex in the prediction $u$, the risk of the average of $f(x) = x$ over the
group is at most that of $f$. -/
example :
    ∑ x, ∑ y, P x y * Real.exp (𝔼 g : ℤˣ, f (g • x)) ≤ ∑ x, ∑ y, P x y * Real.exp (f x) :=
  risk_expect_le (ℓ := fun u (_ : Unit) => Real.exp u) (fun _ _ => by norm_num [P])
    (fun _ _ _ => rfl) (fun _ => convexOn_exp) f

end CSLibExtTest.MachineLearning.GroupAveraging
