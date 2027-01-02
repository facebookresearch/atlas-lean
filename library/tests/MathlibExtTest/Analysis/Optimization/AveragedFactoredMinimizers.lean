/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Optimization.AveragedFactoredMinimizers
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.NormNum

/-!
# Tests for averaged minimizers of a loss of a product

The first example assumes that $\ell$ has the derivative $\ell'(u)$ at every $u$; every other
hypothesis of the theorems is proved in the examples.

* For a differentiable $\ell$ and $c = \ell'(\langle a, b \rangle)$, the derivative of
  $(a, b) \mapsto \ell(\langle a, b \rangle)$ at $(a, b)$ sends $(x, y)$ to
  $\langle c b, x \rangle + \langle c a, y \rangle$, so the update with $g = \ell'$ is a step of
  gradient descent.
* On the real line, the minimizers $(2, 1/2)$ and $(1/2, 2)$ of $(u - 1)^2$ average with $t = 1/2$
  to the output $25/16$, whose loss is not the minimal one.
* In the plane, the minimizers $(e_1, e_1)$ and $(e_2, e_2)$ of $(u - 1)^2$ average with $t = 1/2$
  to the output $1/2$.
* With $\eta = 1/2$ and $g(u) = u - 2$, one step from $(1, 0)$ on the real line removes the
  imbalance: the factor $1 - \eta^2 g(0)^2$ is $0$.
* With $\eta = 1/4$ and $g(u) = u - 2$, the derivative of $\frac12 (u - 2)^2$, the balanced runs
  from $1$ and $-1$ converge to $\sqrt 2$ and $-\sqrt 2$; the average of the limits has the output
  $0$ and the loss $\frac12 (0 - 2)^2 = 2$.
-/

namespace MathlibExt.Analysis.Optimization.AveragedFactoredMinimizers

open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The run of the update from `(a₀, b₀)`.
private noncomputable def pairRun (η : ℝ) (g : ℝ → ℝ) (a₀ b₀ : E) : ℕ → E × E
  | 0 => (a₀, b₀)
  | t + 1 => ((pairRun η g a₀ b₀ t).1 -
      (η * g ⟪(pairRun η g a₀ b₀ t).1, (pairRun η g a₀ b₀ t).2⟫) • (pairRun η g a₀ b₀ t).2,
      (pairRun η g a₀ b₀ t).2 -
      (η * g ⟪(pairRun η g a₀ b₀ t).1, (pairRun η g a₀ b₀ t).2⟫) • (pairRun η g a₀ b₀ t).1)

private lemma pairRun_step (η : ℝ) (g : ℝ → ℝ) (a₀ b₀ : E) (t : ℕ) :
    (pairRun η g a₀ b₀ (t + 1)).1 = (pairRun η g a₀ b₀ t).1 -
        (η * g ⟪(pairRun η g a₀ b₀ t).1, (pairRun η g a₀ b₀ t).2⟫) • (pairRun η g a₀ b₀ t).2 ∧
      (pairRun η g a₀ b₀ (t + 1)).2 = (pairRun η g a₀ b₀ t).2 -
        (η * g ⟪(pairRun η g a₀ b₀ t).1, (pairRun η g a₀ b₀ t).2⟫) • (pairRun η g a₀ b₀ t).1 :=
  ⟨rfl, rfl⟩

private lemma inner_real (x y : ℝ) : ⟪x, y⟫ = x * y := by
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma sq_strict_min (c v : ℝ) (hv : v ≠ c) : (c - c) ^ 2 < (v - c) ^ 2 := by
  have : v - c ≠ 0 := sub_ne_zero.2 hv
  rw [sub_self, zero_pow two_ne_zero]
  positivity

-- The update is a gradient step: the derivative of `(a, b) ↦ ℓ(⟨a, b⟩)`.
example (ℓ ℓ' : ℝ → ℝ) (hℓ : ∀ u, HasDerivAt ℓ (ℓ' u) u) (a b x y : E) :
    ∃ L : E × E →L[ℝ] ℝ, HasFDerivAt (fun p : E × E => ℓ ⟪p.1, p.2⟫) L (a, b) ∧
      L (x, y) = ⟪ℓ' ⟪a, b⟫ • b, x⟫ + ⟪ℓ' ⟪a, b⟫ • a, y⟫ := by
  have h := (hℓ ⟪a, b⟫).comp_hasFDerivAt (a, b)
    (HasFDerivAt.inner ℝ hasFDerivAt_fst hasFDerivAt_snd)
  refine ⟨_, h, ?_⟩
  simp [fderivInnerCLM_apply, real_inner_smul_left, real_inner_comm b x]
  ring

-- Two minimizers of `(u - 1)²` related by rescaling, and their average.
example : ⟪(1 - 1 / 2 : ℝ) • (2 : ℝ) + (1 / 2 : ℝ) • (1 / 2 : ℝ),
      (1 - 1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ)⟫ = 25 / 16 ∧
    (⟪(1 - 1 / 2 : ℝ) • (2 : ℝ) + (1 / 2 : ℝ) • (1 / 2 : ℝ),
      (1 - 1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ)⟫ - 1) ^ 2 ≠ (1 - 1) ^ 2 := by
  obtain ⟨h1, -, h3⟩ := averaged_minimizers (ℓ := fun v => (v - 1) ^ 2) (sq_strict_min 1)
    (a₁ := (2 : ℝ)) (b₁ := 1 / 2) (a₂ := 1 / 2) (b₂ := 2) (by rw [inner_real]; norm_num)
    (by rw [inner_real]; norm_num) (t := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨by rw [h1, inner_real]; norm_num, fun h => ?_⟩
  have := h3.1 h
  rw [inner_real] at this
  norm_num at this

-- Two balanced minimizers of `(u - 1)²` along orthogonal unit vectors of the plane.
example : ⟪(1 - 1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (1 / 2 : ℝ) • EuclideanSpace.single 1 1,
      (1 - 1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (1 / 2 : ℝ) • EuclideanSpace.single 1 1⟫ = 1 / 2 := by
  have h := (averaged_minimizers (ℓ := fun v => (v - 1) ^ 2) (u := 1) (sq_strict_min 1)
    (a₁ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (b₁ := EuclideanSpace.single 0 1)
    (a₂ := EuclideanSpace.single 1 1) (b₂ := EuclideanSpace.single 1 1)
    (by simp) (by simp) (t := 1 / 2) (by norm_num) (by norm_num)).1
  rw [h]
  simp only [inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left,
    PiLp.single_apply]
  norm_num

-- With `η ℓ'(0) = -1`, one step from `(1, 0)` removes the imbalance.
example (x : ℝ) :
    ⟪(pairRun (1 / 2) (fun u => u - 2) (1 : ℝ) 0 1).1, x⟫ •
        (pairRun (1 / 2) (fun u => u - 2) (1 : ℝ) 0 1).1 -
      ⟪(pairRun (1 / 2) (fun u => u - 2) (1 : ℝ) 0 1).2, x⟫ •
        (pairRun (1 / 2) (fun u => u - 2) (1 : ℝ) 0 1).2 = 0 := by
  rw [run_imbalance (g := fun u => u - 2) (η := 1 / 2)
    (a := fun t => (pairRun (1 / 2) (fun u => u - 2) (1 : ℝ) 0 t).1)
    (b := fun t => (pairRun (1 / 2) (fun u => u - 2) (1 : ℝ) 0 t).2)
    (pairRun_step (1 / 2) (fun u => u - 2) (1 : ℝ) 0) 1 x]
  simp [pairRun]

-- The scalar run `r_{t+1} = r_t + r_t (2 - r_t²)/4` from `1`.
private noncomputable def r : ℕ → ℝ
  | 0 => 1
  | t + 1 => r t + r t * (2 - r t ^ 2) / 4

private lemma r_bounds (t : ℕ) : 1 ≤ r t ∧ r t ≤ √2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  induction t with
  | zero => exact ⟨le_rfl, hs1⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have hsq : r t ^ 2 ≤ 2 := by nlinarith
    have hx : 0 ≤ (√2 - r t) * (4 - r t * (√2 + r t)) := by
      apply mul_nonneg (by linarith)
      nlinarith
    constructor
    · show 1 ≤ r t + r t * (2 - r t ^ 2) / 4
      nlinarith
    · show r t + r t * (2 - r t ^ 2) / 4 ≤ √2
      nlinarith

private lemma tendsto_r : Tendsto r atTop (𝓝 (√2)) := by
  have hmono : Monotone r := monotone_nat_of_le_succ fun t => by
    obtain ⟨h1, h2⟩ := r_bounds t
    have hsq : r t ^ 2 ≤ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith
    show r t ≤ r t + r t * (2 - r t ^ 2) / 4
    nlinarith
  have hbdd : BddAbove (Set.range r) := ⟨√2, by rintro _ ⟨t, rfl⟩; exact (r_bounds t).2⟩
  have hL := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ t, r t
  have hL1 : 1 ≤ L := le_ciSup_of_le hbdd 0 (r_bounds 0).1
  have hf : Tendsto (fun t => r (t + 1)) atTop (𝓝 (L + L * (2 - L ^ 2) / 4)) := by
    have hc : Continuous fun x : ℝ => x + x * (2 - x ^ 2) / 4 := by fun_prop
    exact (hc.tendsto L).comp hL
  have hL' : Tendsto (fun t => r (t + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have heq := tendsto_nhds_unique hL' hf
  have hL2 : L ^ 2 = 2 := by nlinarith
  have : L = √2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ L), hL2]
  rwa [← this]

private lemma pairRun_r (t : ℕ) :
    pairRun (1 / 4) (fun u => u - 2) (1 : ℝ) 1 t = (r t, r t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pairRun, ih, inner_real, smul_eq_mul, r]
    ext <;> ring

private lemma pairRun_neg_r (t : ℕ) :
    pairRun (1 / 4) (fun u => u - 2) (-1 : ℝ) (-1) t = (-r t, -r t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pairRun, ih, inner_real, smul_eq_mul, r]
    ext <;> ring

-- Balanced runs of `(1/2)(u - 2)²` with `η = 1/4` from `1` and `-1`.
example : Tendsto (fun t => (pairRun (1 / 4) (fun u => u - 2) (1 : ℝ) 1 t).1) atTop (𝓝 (√2)) ∧
    Tendsto (fun t => (pairRun (1 / 4) (fun u => u - 2) (-1 : ℝ) (-1) t).1) atTop (𝓝 (-√2)) ∧
    ⟪(1 / 2 : ℝ) • √2 + (1 / 2 : ℝ) • (-√2), (1 / 2 : ℝ) • √2 + (1 / 2 : ℝ) • (-√2)⟫ = 0 ∧
    (1 / 2 : ℝ) * (⟪(1 / 2 : ℝ) • √2 + (1 / 2 : ℝ) • (-√2),
      (1 / 2 : ℝ) • √2 + (1 / 2 : ℝ) • (-√2)⟫ - 2) ^ 2 = 2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hl₁ : Tendsto (fun t => (pairRun (1 / 4) (fun u => u - 2) (1 : ℝ) 1 t).1) atTop
      (𝓝 (√2)) := by
    simpa only [pairRun_r] using tendsto_r
  have hl₂ : Tendsto (fun t => (pairRun (1 / 4) (fun u => u - 2) (-1 : ℝ) (-1) t).1) atTop
      (𝓝 (-√2)) := by
    simpa only [pairRun_neg_r] using tendsto_r.neg
  have hpos : ∀ t, 1 / 4 * (r t * r t - 2) < 1 := fun t => by
    obtain ⟨h1, h2⟩ := r_bounds t
    nlinarith
  obtain ⟨-, -, -, -, hmid, -⟩ := averaged_balanced_limits (g := fun u => u - 2) (η := 1 / 4)
    (u := 2) (v₁ := (1 : ℝ)) (v₂ := -1) (w₁ := √2) (w₂ := -√2) one_ne_zero (by norm_num)
    rfl rfl rfl rfl (pairRun_step _ _ _ _) (pairRun_step _ _ _ _)
    (fun t => by simp only [pairRun_r, inner_real]; exact hpos t)
    (fun t => by simp only [pairRun_neg_r, inner_real]; linarith [hpos t])
    hl₁ hl₂ (by rw [inner_real]; nlinarith) (by rw [inner_real]; nlinarith)
  rw [hmid]
  refine ⟨hl₁, hl₂, ?_, ?_⟩ <;> norm_num [inner_real]

end MathlibExt.Analysis.Optimization.AveragedFactoredMinimizers
