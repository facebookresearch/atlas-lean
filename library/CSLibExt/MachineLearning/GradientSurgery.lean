/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gradient surgery for two tasks: the direction conflicts with neither gradient

Two tasks give gradients $g_1$ and $g_2$ of their objectives in a real inner product space. Here the
objectives are to be increased and a step goes along $+d$; the cited work writes gradients of losses
and steps along $-d$, which is the same rule. A step in a direction $d$ changes the objective of
task $i$ to first order by a positive multiple of $\langle d, g_i \rangle$; a direction never moves
against a task to first order when it has a nonnegative inner product with each of the two
gradients. Two gradients conflict when their inner product is negative, which makes both nonzero.
The plain sum $d = g_1 + g_2$ moves against task $1$, $\langle g_1 + g_2, g_1 \rangle < 0$, if and
only if $\langle g_1, g_2 \rangle < -\|g_1\|^2$. For conflicting gradients, PCGrad projects each
gradient on the orthogonal complement of the other and adds the two projections. For conflicting
gradients, its direction $d$ has
$\langle d, g_1 \rangle = \|g_1\|^2 - \langle g_1, g_2 \rangle^2/\|g_2\|^2$ and the same for task
$2$, so that it has a nonnegative inner product with each of the two gradients; it vanishes if and
only if the gradients point in opposite directions.

* `pcgrad`: the PCGrad direction of two gradients.
* `inner_pcgrad_of_neg`: for conflicting gradients, the PCGrad direction $d$ has
  $\langle d, g_1 \rangle = \|g_1\|^2 - \langle g_1, g_2 \rangle^2/\|g_2\|^2$ and
  $\langle d, g_2 \rangle = \|g_2\|^2 - \langle g_1, g_2 \rangle^2/\|g_1\|^2$.
* `inner_pcgrad_nonneg`: for any two gradients, the PCGrad direction never moves against a task to
  first order: it has a nonnegative inner product with each of them.
* `inner_add_left_neg_iff`: the plain sum has $\langle g_1 + g_2, g_1 \rangle < 0$ if and only if
  $\langle g_1, g_2 \rangle < -\|g_1\|^2$.
* `pcgrad_eq_zero_iff`: for conflicting gradients, the PCGrad direction is $0$ if and only if
  $g_2 = c g_1$ for some $c < 0$.

**Reading.** For $g_1 = (1, 0)$ and $g_2 = (-2, 1)$ in the plane, the plain sum has
$\langle g_1 + g_2, g_1 \rangle = -1$ and moves against task $1$, while PCGrad has
$\langle d, g_1 \rangle = 1/5$ (tests).

## References

* T. Yu et al., *Gradient Surgery for Multi-Task Learning*, NeurIPS, 2020.
-/

@[expose] public section

namespace Cslib.MachineLearning.GradientSurgery

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The PCGrad direction of two gradients in a real inner product space.** For vectors $g_1$ and
$g_2$ of a real inner product space, if $\langle g_1, g_2 \rangle < 0$ the direction is
$g_1 - (\langle g_1, g_2 \rangle/\|g_2\|^2) g_2 + g_2 - (\langle g_1, g_2 \rangle/\|g_1\|^2) g_1$,
the sum of the projections of each gradient on the orthogonal complement of the other; otherwise it
is $g_1 + g_2$.

Source: introduced here, as notation, for the projection rule of T. Yu et al., *Gradient Surgery for
Multi-Task Learning*, NeurIPS, 2020, in substance, for two tasks. -/
noncomputable def pcgrad (g₁ g₂ : E) : E :=
  if ⟪g₁, g₂⟫ < 0 then
    (g₁ - (⟪g₁, g₂⟫ / ‖g₂‖ ^ 2) • g₂) + (g₂ - (⟪g₁, g₂⟫ / ‖g₁‖ ^ 2) • g₁)
  else g₁ + g₂

-- conflicting gradients are nonzero
private theorem ne_zero_of_inner_neg {g₁ g₂ : E} (h : ⟪g₁, g₂⟫ < 0) : g₁ ≠ 0 ∧ g₂ ≠ 0 :=
  ⟨fun h1 => by simp [h1] at h, fun h2 => by simp [h2] at h⟩

/-- **For two conflicting gradients in a real inner product space, the PCGrad direction $d$ has
$\langle d, g_1 \rangle = \|g_1\|^2 - \langle g_1, g_2 \rangle^2/\|g_2\|^2$ and
$\langle d, g_2 \rangle = \|g_2\|^2 - \langle g_1, g_2 \rangle^2/\|g_1\|^2$.** For vectors $g_1$ and
$g_2$ of a real inner product space that conflict, $\langle g_1, g_2 \rangle < 0$, which makes both
nonzero, the PCGrad direction $d$ satisfies these two identities.

Source: derived here. -/
theorem inner_pcgrad_of_neg {g₁ g₂ : E} (h : ⟪g₁, g₂⟫ < 0) :
    ⟪pcgrad g₁ g₂, g₁⟫ = ‖g₁‖ ^ 2 - ⟪g₁, g₂⟫ ^ 2 / ‖g₂‖ ^ 2 ∧
      ⟪pcgrad g₁ g₂, g₂⟫ = ‖g₂‖ ^ 2 - ⟪g₁, g₂⟫ ^ 2 / ‖g₁‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := ne_zero_of_inner_neg h
  have n1 : ‖g₁‖ ^ 2 ≠ 0 := by positivity
  have n2 : ‖g₂‖ ^ 2 ≠ 0 := by positivity
  simp only [pcgrad, h, ↓reduceIte]
  simp only [inner_add_left, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real, real_inner_comm g₂ g₁]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **For any two gradients in a real inner product space, the PCGrad direction never moves against
a task to first order: it has a nonnegative inner product with each of the two gradients.** For all
vectors $g_1$ and $g_2$ of a real inner product space, the PCGrad direction $d$ has a nonnegative
inner product with $g_1$ and with $g_2$.

Source: T. Yu et al., *Gradient Surgery for Multi-Task Learning*, NeurIPS, 2020, in substance. -/
theorem inner_pcgrad_nonneg (g₁ g₂ : E) : 0 ≤ ⟪pcgrad g₁ g₂, g₁⟫ ∧ 0 ≤ ⟪pcgrad g₁ g₂, g₂⟫ := by
  by_cases h : ⟪g₁, g₂⟫ < 0
  · obtain ⟨h1, h2⟩ := ne_zero_of_inner_neg h
    obtain ⟨e1, e2⟩ := inner_pcgrad_of_neg h
    have cs : ⟪g₁, g₂⟫ ^ 2 ≤ ‖g₁‖ ^ 2 * ‖g₂‖ ^ 2 := by
      have := abs_real_inner_le_norm g₁ g₂
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have p1 : 0 < ‖g₁‖ ^ 2 := by positivity
    have p2 : 0 < ‖g₂‖ ^ 2 := by positivity
    rw [e1, e2]
    constructor
    · rw [sub_nonneg, div_le_iff₀ p2]; linarith
    · rw [sub_nonneg, div_le_iff₀ p1]; linarith
  · have h' : 0 ≤ ⟪g₁, g₂⟫ := not_lt.1 h
    simp only [pcgrad, h, ↓reduceIte]
    simp only [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm g₁ g₂]
    constructor <;> nlinarith [sq_nonneg ‖g₁‖, sq_nonneg ‖g₂‖]

/-- **In a real inner product space, the plain sum of two gradients has
$\langle g_1 + g_2, g_1 \rangle < 0$ if and only if $\langle g_1, g_2 \rangle < -\|g_1\|^2$.** For
all vectors $g_1$ and $g_2$ of a real inner product space, $\langle g_1 + g_2, g_1 \rangle < 0$ if
and only if $\langle g_1, g_2 \rangle < -\|g_1\|^2$.

Source: derived here. -/
theorem inner_add_left_neg_iff (g₁ g₂ : E) : ⟪g₁ + g₂, g₁⟫ < 0 ↔ ⟪g₁, g₂⟫ < -‖g₁‖ ^ 2 := by
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm g₂ g₁]
  constructor <;> intro h <;> linarith

/-- **For two conflicting gradients in a real inner product space, the PCGrad direction $d$ is $0$
if and only if $g_2 = c g_1$ for some $c < 0$.** For vectors $g_1$ and $g_2$ of a real inner product
space that conflict, $\langle g_1, g_2 \rangle < 0$, the PCGrad direction is $0$ if and only if
$g_2 = c g_1$ for some real $c < 0$.

Source: T. Yu et al., *Gradient Surgery for Multi-Task Learning*, NeurIPS, 2020, in substance. -/
theorem pcgrad_eq_zero_iff {g₁ g₂ : E} (h : ⟪g₁, g₂⟫ < 0) :
    pcgrad g₁ g₂ = 0 ↔ ∃ c : ℝ, c < 0 ∧ g₂ = c • g₁ := by
  obtain ⟨h1, h2⟩ := ne_zero_of_inner_neg h
  have p1 : 0 < ‖g₁‖ := norm_pos_iff.2 h1
  have p2 : 0 < ‖g₂‖ := norm_pos_iff.2 h2
  constructor
  · intro h0
    have e := (inner_pcgrad_of_neg h).1
    rw [h0, inner_zero_left] at e
    -- equality in the Cauchy–Schwarz inequality
    have hsq : ⟪g₁, g₂⟫ ^ 2 = (‖g₁‖ * ‖g₂‖) ^ 2 := by
      field_simp at e
      nlinarith
    have heq : ⟪g₁, g₂⟫ = -(‖g₁‖ * ‖g₂‖) := by
      have := abs_real_inner_le_norm g₁ g₂
      nlinarith [sq_nonneg (⟪g₁, g₂⟫ + ‖g₁‖ * ‖g₂‖), mul_pos p1 p2]
    have hneg : ⟪g₁, -g₂⟫ = ‖g₁‖ * ‖-g₂‖ := by rw [inner_neg_right, norm_neg, heq, neg_neg]
    have := (inner_eq_norm_mul_iff_real (x := g₁) (y := -g₂)).1 hneg
    rw [norm_neg] at this
    refine ⟨-‖g₂‖ / ‖g₁‖, div_neg_of_neg_of_pos (by linarith) p1, ?_⟩
    have e2 : ‖g₁‖ • g₂ = (-‖g₂‖) • g₁ := by rw [neg_smul, this, smul_neg, neg_neg]
    calc g₂ = ‖g₁‖⁻¹ • (‖g₁‖ • g₂) := by rw [smul_smul, inv_mul_cancel₀ p1.ne', one_smul]
      _ = (-‖g₂‖ / ‖g₁‖) • g₁ := by rw [e2, smul_smul]; congr 1; ring
  · rintro ⟨c, hc, rfl⟩
    simp only [pcgrad, h, ↓reduceIte]
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_of_neg hc]
    have n1 : ‖g₁‖ ^ 2 ≠ 0 := by positivity
    have hc0 : c ≠ 0 := hc.ne
    rw [show (c * ‖g₁‖ ^ 2) / (-c * ‖g₁‖) ^ 2 = c⁻¹ by field_simp,
      show c * ‖g₁‖ ^ 2 / ‖g₁‖ ^ 2 = c by field_simp, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    simp

end Cslib.MachineLearning.GradientSurgery
