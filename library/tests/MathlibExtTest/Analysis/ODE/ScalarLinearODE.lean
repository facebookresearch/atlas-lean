/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import MathlibExt.Analysis.ODE.ScalarLinearODE

/-!
# Tests for scalar linear ordinary differential equations

* The derivatives used by a solution are genuine: on `I`, `iteratedDeriv (m + 1) y` is the
  derivative of `iteratedDeriv m y` for every `m < n`.
* `sin` solves `y'' + y = 0`, `exp` solves `y' - y = 0` and `t ↦ t` solves `y' = 1` on `ℝ`.
* All-zero coefficients give no linear equation: an open interval and an order `n ≥ 1` are not
  enough when the leading coefficient vanishes identically.
* A solution on `I` is a solution on every open interval `J ⊆ I` on which the leading coefficient
  does not vanish identically.
* The difference of two solutions of one equation solves the associated homogeneous equation.
-/

namespace MathlibExtTest.Analysis.ODE.ScalarLinearODE

open Set MathlibExt.Analysis.ODE

/-- For a solution, the derivatives used are genuine: on $I$, the $(m+1)$-st derivative is the
derivative of the $m$-th one for every $m < n$; with $m = n - 1$ this is the $n$-th derivative. -/
example {I : Set ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {g y : ℝ → ℝ}
    (h : IsScalarLinearODESolution I n a g y) {m : ℕ} (hm : m < n) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (iteratedDeriv m y) (iteratedDeriv (m + 1) y t) t := by
  rw [iteratedDeriv_succ]
  exact ((h.2.1 m hm).differentiableAt (h.1.1.mem_nhds ht)).hasDerivAt

/-- The sine function solves $y'' + y = 0$ on $\mathbb{R}$. -/
example : IsHomogeneousScalarLinearODESolution univ 2 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1]
    Real.sin := by
  have h1 : iteratedDeriv 1 Real.sin = Real.cos := by rw [iteratedDeriv_one, Real.deriv_sin]
  have h2 : iteratedDeriv 2 Real.sin = fun x ↦ -Real.sin x := by
    rw [iteratedDeriv_succ, h1, Real.deriv_cos']
  refine ⟨⟨isOpen_univ, ordConnected_univ, by norm_num, 0, mem_univ _, ?_⟩, fun m hm ↦ ?_,
    fun t _ ↦ ?_⟩
  · simp
  · exact ((Real.contDiff_sin (n := 2)).differentiable_iteratedDeriv m
      (by exact_mod_cast hm)).differentiableOn
  · simp [Fin.sum_univ_three, h1, h2]

/-- The exponential function solves $y' - y = 0$ on $\mathbb{R}$. -/
example : IsHomogeneousScalarLinearODESolution univ 1 ![fun _ ↦ -1, fun _ ↦ 1] Real.exp := by
  have h1 : iteratedDeriv 1 Real.exp = Real.exp := by rw [iteratedDeriv_one, Real.deriv_exp]
  refine ⟨⟨isOpen_univ, ordConnected_univ, le_rfl, 0, mem_univ _, ?_⟩, fun m hm ↦ ?_,
    fun t _ ↦ ?_⟩
  · simp
  · exact ((Real.contDiff_exp (n := 1)).differentiable_iteratedDeriv m
      (by exact_mod_cast hm)).differentiableOn
  · simp [Fin.sum_univ_two, h1]

/-- The map $t \mapsto t$ solves $y' = 1$ on $\mathbb{R}$. -/
example : IsScalarLinearODESolution univ 1 ![fun _ ↦ 0, fun _ ↦ 1] (fun _ ↦ 1) fun t ↦ t := by
  refine ⟨⟨isOpen_univ, ordConnected_univ, le_rfl, 0, mem_univ _, ?_⟩, fun m hm ↦ ?_,
    fun t _ ↦ ?_⟩
  · simp
  · obtain rfl : m = 0 := by omega
    rw [iteratedDeriv_zero]
    exact differentiable_id.differentiableOn
  · simp [Fin.sum_univ_two, iteratedDeriv_one, deriv_id'']

/-- All-zero coefficients give no linear equation, although $\mathbb{R}$ is an open interval and
the order $1$ is at least $1$: the leading coefficient vanishes identically. -/
example : IsOpen (univ : Set ℝ) ∧ (univ : Set ℝ).OrdConnected ∧ 1 ≤ 1 ∧
    ¬ IsScalarLinearODE univ 1 fun _ _ ↦ 0 :=
  ⟨isOpen_univ, ordConnected_univ, le_rfl, fun ⟨_, _, _, _, _, ht⟩ ↦ ht rfl⟩

/-- A solution on $I$ is a solution on every open interval $J \subseteq I$ on which the leading
coefficient does not vanish identically. -/
example {I J : Set ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {g y : ℝ → ℝ}
    (h : IsScalarLinearODESolution I n a g y) (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJI : J ⊆ I) (hne : ∃ t ∈ J, a (Fin.last n) t ≠ 0) :
    IsScalarLinearODESolution J n a g y :=
  ⟨⟨hJ, hJc, h.1.2.2.1, hne⟩, fun m hm ↦ (h.2.1 m hm).mono hJI, fun t ht ↦ h.2.2 t (hJI ht)⟩

/-- The difference of two solutions of one linear equation solves the associated homogeneous
equation. -/
example {I : Set ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {g y z : ℝ → ℝ}
    (hy : IsScalarLinearODESolution I n a g y) (hz : IsScalarLinearODESolution I n a g z) :
    IsHomogeneousScalarLinearODESolution I n a fun t ↦ y t - z t := by
  obtain ⟨hL, hyd, hyE⟩ := hy
  obtain ⟨-, hzd, hzE⟩ := hz
  have hI : IsOpen I := hL.1
  -- On `I`, every derivative of order at most `n` of the difference is the difference.
  have key : ∀ m ≤ n, ∀ t ∈ I,
      iteratedDeriv m (fun t ↦ y t - z t) t = iteratedDeriv m y t - iteratedDeriv m z t := by
    intro m
    induction m with
    | zero => intro _ t _; simp
    | succ m ih =>
      intro hm t ht
      have hev : iteratedDeriv m (fun t ↦ y t - z t) =ᶠ[nhds t]
          fun s ↦ iteratedDeriv m y s - iteratedDeriv m z s := by
        filter_upwards [hI.mem_nhds ht] with s hs
        exact ih (by omega) s hs
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq,
        deriv_fun_sub ((hyd m (by omega)).differentiableAt (hI.mem_nhds ht))
          ((hzd m (by omega)).differentiableAt (hI.mem_nhds ht))]
  refine ⟨hL, fun m hm ↦ ((hyd m hm).sub (hzd m hm)).congr fun t ht ↦ key m hm.le t ht,
    fun t ht ↦ ?_⟩
  have hsum : ∑ j : Fin (n + 1), a j t * iteratedDeriv j (fun t ↦ y t - z t) t =
      ∑ j : Fin (n + 1), (a j t * iteratedDeriv j y t - a j t * iteratedDeriv j z t) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [key j (by omega) t ht, mul_sub]
  rw [hsum, Finset.sum_sub_distrib, hyE t ht, hzE t ht, sub_self, Pi.zero_apply]

end MathlibExtTest.Analysis.ODE.ScalarLinearODE
