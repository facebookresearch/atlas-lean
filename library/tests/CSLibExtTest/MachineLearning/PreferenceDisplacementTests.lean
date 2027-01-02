/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceDisplacement
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import Mathlib.Tactic

/-!
# Tests for the displacement of probability by one preference pair

* At the reference parameter the loss is $\log 2$ and the gradient is
  $-(\beta/2)(\phi(w) - \phi(l))$.
* Equal features of the two compared answers: gradient descent does not move.
* Two answers with different features: the preferred answer tends to $1$.
* Three answers with the orthonormal features of $\mathbb{R}^3$: the preferred answer tends to $1$.
* The example, with $\eta = 1/2$, $\beta = 1$ and reference parameter $0$: start law
  $(2/7, 4/7, 1/7)$, probability $1/3$ of the preferred answer at the point
  $\theta_0 + (\log 2)(\phi(0) - \phi(1))$, and limits $0$, $0$ and $1$.
* With start parameter $0$ the limit along a ray is uniform on the maximizers, and the
  low-temperature limit of the softmax follows.

The examples for general step sizes assume $\eta > 0$ and $\beta > 0$, and two of them assume
equal or different features of the compared answers; every other hypothesis is proved.
-/

open Finset Filter Topology
open scoped InnerProductSpace
open Cslib.MachineLearning.PreferenceDisplacement

namespace CSLibExtTest.MachineLearning.PreferenceDisplacement

variable {Y E : Type*} [Fintype Y] [Nonempty Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

-- At the reference parameter the loss is `log 2`.
example (β : ℝ) (φ : Y → E) (θref : E) (w l : Y) : dpoLoss β φ θref w l θref = Real.log 2 := by
  rw [(hasGradientAt_dpoLoss β φ θref w l θref).1]
  simp [Real.softplus, one_add_one_eq_two]

-- At the reference parameter the gradient is `-(β / 2) (φ w - φ l)`.
example (β : ℝ) (φ : Y → E) (θref : E) (w l : Y) :
    gradient (dpoLoss β φ θref w l) θref = (-(β / 2)) • (φ w - φ l) := by
  rw [(hasGradientAt_dpoLoss β φ θref w l θref).2.gradient]
  simp [Real.sigmoid_zero]
  ring_nf

-- Equal features of the compared answers: gradient descent does not move.
example {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (φ : Y → E) (θref θ₀ : E) (w l : Y)
    (h : φ w = φ l) (k : ℕ) : descent η β φ θref w l θ₀ k = θ₀ := by
  obtain ⟨c, -, -, hc, -⟩ := descent_eq_ray hη hβ φ θref w l θ₀
  rw [hc, h, sub_self, smul_zero, add_zero]

-- Two answers with different features: the preferred answer tends to `1`.
example {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (φ : Fin 2 → E) (θref θ₀ : E)
    (h : φ 0 ≠ φ 1) :
    Tendsto (fun k ↦ logLinear φ (descent η β φ θref 0 1 θ₀ k) 0) atTop (𝓝 1) := by
  have hpos : 0 < ⟪φ 0 - φ 1, φ 0⟫_ℝ - ⟪φ 0 - φ 1, φ 1⟫_ℝ := by
    rw [← inner_sub_right]
    exact real_inner_self_pos.2 (sub_ne_zero.2 h)
  have hy : ∀ z, ⟪φ 0 - φ 1, φ z⟫_ℝ ≤ ⟪φ 0 - φ 1, φ 0⟫_ℝ := fun z ↦ by
    fin_cases z
    · exact le_rfl
    · simp only [Fin.mk_one]
      linarith
  have h1 := (tendsto_logLinear_descent hη hβ φ θref 0 1 θ₀ 0).1
  rw [ite_eq_left hy] at h1
  convert h1 using 2
  rw [Finset.sum_eq_single_of_mem 0 (by simpa using hy) (fun b hb hb0 ↦ ?_),
    div_self (show (0 : ℝ) < logLinear φ θ₀ 0 from Real.softmax_pos _ _).ne']
  exfalso
  simp only [mem_filter, mem_univ, true_and] at hb
  have := hb 0
  fin_cases b
  · exact hb0 rfl
  · simp only [Fin.mk_one] at this
    linarith

-- Three answers with orthonormal features: the preferred answer tends to `1`.
example {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (θref θ₀ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun k ↦ logLinear (EuclideanSpace.basisFun (Fin 3) ℝ)
      (descent η β (EuclideanSpace.basisFun (Fin 3) ℝ) θref 0 1 θ₀ k) 0) atTop (𝓝 1) :=
  tendsto_logLinear_descent_tabular hη hβ _ θref (by decide) θ₀
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal

-- The example with exact numbers, for `η = 1/2`, `β = 1` and reference parameter `0`.
example :
    logLinear exampleFeatures exampleStart 0 = 2 / 7 ∧
    logLinear exampleFeatures exampleStart 1 = 4 / 7 ∧
    logLinear exampleFeatures exampleStart 2 = 1 / 7 ∧
    logLinear exampleFeatures
      (exampleStart + Real.log 2 • (exampleFeatures 0 - exampleFeatures 1)) 0 = 1 / 3 ∧
    Tendsto (fun k ↦ logLinear exampleFeatures
      (descent (1 / 2) 1 exampleFeatures 0 0 1 exampleStart k) 0) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ logLinear exampleFeatures
      (descent (1 / 2) 1 exampleFeatures 0 0 1 exampleStart k) 1) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ logLinear exampleFeatures
      (descent (1 / 2) 1 exampleFeatures 0 0 1 exampleStart k) 2) atTop (𝓝 1) :=
  displacement_example (η := 1 / 2) (β := 1) (by norm_num) one_pos 0

-- With start parameter `0` the limit along a ray is uniform on the maximizers, which gives the
-- low-temperature limit of the softmax.
example {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ) (i : ι) :
    Tendsto (fun σ ↦ Real.softmax (fun j ↦ -c j / σ) i) (𝓝[>] (0 : ℝ))
      (𝓝 (if ∀ j, c i ≤ c j then
        ((univ.filter (fun j ↦ ∀ l, c j ≤ c l)).card : ℝ)⁻¹ else 0)) := by
  classical
  set φ : ι → EuclideanSpace ℝ ι := fun j ↦ EuclideanSpace.single j 1
  set u : EuclideanSpace ℝ ι := (WithLp.equiv 2 (ι → ℝ)).symm fun j ↦ -c j
  have hu : ∀ j, ⟪u, φ j⟫_ℝ = -c j := fun j ↦ by
    simp [φ, u, EuclideanSpace.inner_single_right]
  have hray := tendsto_logLinear_ray φ 0 u i
  have hσ : Tendsto (fun σ : ℝ ↦ σ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h := hray.comp hσ
  have hcongr : ∀ σ : ℝ, (fun c' : ℝ ↦ logLinear φ (0 + c' • u) i) (σ⁻¹) =
      Real.softmax (fun j ↦ -c j / σ) i := fun σ ↦ by
    simp only [zero_add, logLinear, real_inner_smul_left, hu]
    congr 1
    funext j
    ring
  refine (h.congr fun σ ↦ hcongr σ).trans_eq ?_
  have hiff : ∀ z, (∀ x, ⟪u, φ x⟫_ℝ ≤ ⟪u, φ z⟫_ℝ) ↔ ∀ l, c z ≤ c l := fun z ↦ by
    simp only [hu, neg_le_neg_iff]
  have hzero : ∀ z, logLinear φ 0 z = (Fintype.card ι : ℝ)⁻¹ := fun z ↦ by
    simp [logLinear, Real.softmax]
  by_cases hi : ∀ j, c i ≤ c j
  · rw [ite_eq_left ((hiff i).2 hi), ite_eq_left hi]
    simp only [hzero, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.filter_congr fun z _ ↦ hiff z]
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
  · rw [ite_eq_right (fun h ↦ hi ((hiff i).1 h)), ite_eq_right hi]

end CSLibExtTest.MachineLearning.PreferenceDisplacement
