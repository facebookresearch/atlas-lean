/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.ClassicalSolution

/-!
# Tests for classical solutions of a first-order initial value problem

* For `x' = 0` on `ℝ × ℝⁿ`, the constant map is a solution on every open interval containing the
  initial time.
* For `x' = x` with `x(0) = x₀`, the map `t ↦ eᵗ • x₀` is a solution on all of `ℝ`.
* A solution on `I` is a solution on every open interval `J ⊆ I` containing the initial time.
* On an open interval, the derivative clause says exactly that `u` is an integral curve of `f`
  on `I` in Mathlib's sense.
* The graph must stay in `U`: with `U = {(t, x) | t < 1}`, no map is a solution on all of `ℝ`.
-/

namespace MathlibExtTest.Analysis.ODE.ClassicalSolution

open Set MathlibExt.Analysis.ODE

/-- For $x' = 0$ on $\mathbb{R} \times \mathbb{R}^n$, the constant map $x_0$ is a solution on
every open interval containing $t_0$. -/
example {n : ℕ} (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (ht₀ : t₀ ∈ I) :
    IsClassicalIVPSolution univ (fun _ _ ↦ 0) t₀ x₀ I (fun _ ↦ x₀) :=
  ⟨⟨isOpen_univ, continuousOn_const, mem_univ _⟩, ⟨hI, hIc, ht₀⟩, contDiffOn_const, rfl,
    fun t _ ↦ ⟨mem_univ _, hasDerivAt_const t x₀⟩⟩

/-- For $x' = x$ with $x(0) = x_0$, the map $t \mapsto e^t x_0$ is a solution on all of
$\mathbb{R}$. -/
example {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsClassicalIVPSolution univ (fun _ x ↦ x) 0 x₀ univ (fun t ↦ Real.exp t • x₀) :=
  ⟨⟨isOpen_univ, continuous_snd.continuousOn, mem_univ _⟩, ⟨isOpen_univ, ordConnected_univ,
    mem_univ _⟩, (Real.contDiff_exp.smul contDiff_const).contDiffOn,
    by simp only [Real.exp_zero, one_smul],
    fun t _ ↦ ⟨mem_univ _, (Real.hasDerivAt_exp t).smul_const x₀⟩⟩

/-- A solution on $I$ is a solution on every open interval $J \subseteq I$ containing $t_0$. -/
example {n : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {I J : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsClassicalIVPSolution U f t₀ x₀ I u) (hJ : IsOpen J) (hJc : J.OrdConnected)
    (ht₀ : t₀ ∈ J) (hJI : J ⊆ I) : IsClassicalIVPSolution U f t₀ x₀ J u := by
  obtain ⟨hdata, -, hC, h0, hode⟩ := h
  exact ⟨hdata, ⟨hJ, hJc, ht₀⟩, hC.mono hJI, h0, fun t ht ↦ hode t (hJI ht)⟩

/-- On an open interval $I$, the derivative clause says exactly that $u$ is an integral curve of
$f$ on $I$ in Mathlib's sense, where the derivative is taken within $I$. -/
example {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hI : IsOpen I) :
    (∀ t ∈ I, HasDerivAt u (f t (u t)) t) ↔ IsIntegralCurveOn u f I :=
  ⟨fun h t ht ↦ (h t ht).hasDerivWithinAt,
    fun h t ht ↦ (h t ht).hasDerivAt (hI.mem_nhds ht)⟩

/-- The graph must stay in $U$: for the open set $U = \{(t, x) : t < 1\}$, no map is a solution
on all of $\mathbb{R}$, whatever the field and the initial value. -/
example {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    ¬ IsClassicalIVPSolution {p : ℝ × EuclideanSpace ℝ (Fin n) | p.1 < 1} f 0 x₀ univ u := by
  rintro ⟨-, -, -, -, hode⟩
  have h1 : (1 : ℝ) < 1 := (hode 1 (mem_univ _)).1
  exact lt_irrefl _ h1

end MathlibExtTest.Analysis.ODE.ClassicalSolution
