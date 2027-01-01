/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.MultiplicativeRateEquation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the rate equation of multiplicatively interacting point processes

One recurrent unit driven by one Poisson input with coupling $1$. The tests check:

* with self-coupling $\ell = -1$ and input rate $i = 1$, that $y(t) = 1/(1 + e^{-t})$ solves the
  rate equation, which is then the logistic equation $\dot y = y (1 - y)$; that the matrix
  $\mathcal L_R = (-1)$ is negative definite; that the theorem gives $y(t) > 0$ and a bound on
  $y$ for $t \ge 0$; and that this example meets the source's assumptions and the theorem
  stated under them gives $y(t) > 0$ too;
* with self-coupling $\ell = 1$ and input rate $i = 1$, that the equilibrium
  $-\mathcal L_R^{-1} \mathcal L_P i$ is $-1$, which is not positive.
-/

namespace DomainsTest.Biology.Neuroscience.MultiplicativeRateEquation

open Set Matrix MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra
open Domains.Biology.Neuroscience.MultiplicativeRateEquation

-- The logistic solution `y(t) = 1 / (1 + e^{-t})`.
private noncomputable def logistic (t : ℝ) : Unit → ℝ := fun _ => 1 / (1 + Real.exp (-t))

private theorem hasDerivAt_logistic (t : ℝ) :
    HasDerivAt logistic
      (lvField ((1 : Matrix Unit Unit ℝ) *ᵥ fun _ => 1) (-1) (logistic t)) t := by
  rw [hasDerivAt_pi]
  intro u
  have h1 : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_add 1
  have hpos : 1 + Real.exp (-t) ≠ 0 := by positivity
  have h2 : HasDerivAt (fun t => 1 / (1 + Real.exp (-t)))
      ((0 * (1 + Real.exp (-t)) - 1 * -Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).div h1 hpos
  have hval : lvField ((1 : Matrix Unit Unit ℝ) *ᵥ fun _ => 1) (-1) (logistic t) u =
      (0 * (1 + Real.exp (-t)) - 1 * -Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2 := by
    simp [lvField, logistic]
    field_simp
    ring
  rw [hval]
  exact h2

private theorem negDef : ∀ x : Unit → ℝ, x ≠ 0 → x ⬝ᵥ ((-1 : Matrix Unit Unit ℝ) *ᵥ x) < 0 := by
  intro x hx
  have hx0 : x () ≠ 0 := fun h => hx (funext fun u => by cases u; exact h)
  simp only [dotProduct, Matrix.mulVec, Fintype.univ_unit, Finset.sum_singleton,
    Matrix.neg_apply, Matrix.one_apply_eq]
  nlinarith [sq_pos_of_ne_zero hx0]

private theorem logistic_zero_pos (u : Unit) : 0 < logistic 0 u := by
  simp only [logistic]
  positivity

-- The logistic solution stays positive.
example (t : ℝ) (ht : 0 ≤ t) (u : Unit) : 0 < logistic t u :=
  ((lvField_cone_equilibria_bounded (-1 : Matrix Unit Unit ℝ) (1 : Matrix Unit Unit ℝ)
    fun _ => 1).1 univ logistic convex_univ (mem_univ 0) (fun t _ => hasDerivAt_logistic t)).2
    logistic_zero_pos t (mem_univ t) ht u

-- The logistic example meets the source's assumptions kept by
-- `rateEquation_cone_equilibria_bounded`: the unit is coupled to the Poisson input, so it is not a
-- transient input, and it inhibits itself.
example (t : ℝ) (ht : 0 ≤ t) (u : Unit) : 0 < logistic t u :=
  ((rateEquation_cone_equilibria_bounded (-1 : Matrix Unit Unit ℝ) (1 : Matrix Unit Unit ℝ)
    (fun _ => 1) (fun ⟨r, _, hP, _⟩ => by have h := hP (); cases r; simp at h)
    (fun r => by cases r; simp)).1 univ logistic convex_univ (mem_univ 0)
    (fun t _ => hasDerivAt_logistic t)).2 logistic_zero_pos t (mem_univ t) ht u

-- The logistic solution is bounded on `[0, ∞)`.
example : ∃ C, ∀ t, 0 ≤ t → ‖logistic t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (lvField_cone_equilibria_bounded (-1 : Matrix Unit Unit ℝ)
    (1 : Matrix Unit Unit ℝ) fun _ => 1).2.2.2 negDef (logistic 0)
    fun u => (logistic_zero_pos u).le
  exact ⟨C, fun t ht => hC univ logistic convex_univ (mem_univ 0)
    (fun t _ => hasDerivAt_logistic t) rfl t (mem_univ t) ht⟩

-- With self-coupling `1` and input rate `1`, the equilibrium `-L_R⁻¹ L_P i` is `-1`.
example :
    -((1 : Matrix Unit Unit ℝ)⁻¹ *ᵥ ((1 : Matrix Unit Unit ℝ) *ᵥ fun _ => 1)) = (fun _ => -1) ∧
      lvField ((1 : Matrix Unit Unit ℝ) *ᵥ fun _ => 1) 1 (fun _ => -1) = 0 := by
  have hdet : IsUnit (1 : Matrix Unit Unit ℝ).det := by simp
  have h := ((lvField_cone_equilibria_bounded (1 : Matrix Unit Unit ℝ)
    (1 : Matrix Unit Unit ℝ) fun _ => 1).2.2.1 hdet).1
  have hstar : -((1 : Matrix Unit Unit ℝ)⁻¹ *ᵥ ((1 : Matrix Unit Unit ℝ) *ᵥ fun _ => 1)) =
      fun _ => -1 := by
    rw [inv_one]
    funext u
    simp
  rw [hstar] at h
  exact ⟨hstar, h⟩

end DomainsTest.Biology.Neuroscience.MultiplicativeRateEquation
