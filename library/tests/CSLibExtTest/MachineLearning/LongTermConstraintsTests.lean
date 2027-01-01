/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LongTermConstraints
import MathlibExt.Analysis.InnerProductSpace.ConvexProjection

/-!
# Tests for online learning with a constraint that holds on average

* The nearest-point projection on a nonempty complete convex set takes values in the set and does
  not increase the distance to any point of the set.
* For $\delta = 4V^2$, $V \ge 0$, $\eta \ge 0$ and $4\eta V \le 1$, the condition
  $V^2 + \delta^2\eta^2 \le \delta/2$ holds.
* No round ($T = 0$): the bound of the first theorem reads $0 \le \|x_0 - x\|^2/(2\eta)$.
* No constraint ($g = 0$, $v = 0$, $V = 0$, $D = 0$, $\delta = 0$): the multipliers stay $0$, the
  points are those of projected online gradient descent, and the regret is at most
  $\|x_0 - x\|^2/(2\eta) + \eta TG^2$.
* The interval $[-1, 1]$ with $f_t(x) = -x$, $g(x) = x - 1/2$, $\eta = 1/4$, $\delta = 4$ and
  $x_0 = 1$: $x_1 = 1$, $\lambda_1 = 1/8$, $x_2 = 1$, $\lambda_2 = 7/32$; for $T = 2$ and the
  point $x = 1/2$, where $g(x) = 0$, the first theorem gives $-11/12 \le 17/8$.

In the general tests the set, the map, the losses, the constraint and their subgradients and
bounds are hypotheses; every other hypothesis of the theorems is proved.
-/

open Finset MathlibExt.Analysis.InnerProductSpace.ConvexProjection
  Cslib.MachineLearning.LongTermConstraints
open scoped InnerProductSpace

namespace CSLibExtTest.MachineLearning.LongTermConstraints

/-- **The nearest-point projection is a map of the theorems.** For a nonempty complete convex
subset $X$ of a real inner product space, the nearest-point projection $P_X$ takes values in $X$
and satisfies $\|P_X(y) - z\| \le \|y - z\|$ for every $y$ and every $z \in X$. -/
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set F}
    (hne : X.Nonempty) (hc : IsComplete X) (hv : Convex ℝ X) :
    (∀ y, convexProjection X y ∈ X) ∧ ∀ y, ∀ z ∈ X, ‖convexProjection X y - z‖ ≤ ‖y - z‖ := by
  refine ⟨convexProjection_mem hne hc hv, fun y z hz => ?_⟩
  have h := (lipschitzWith_convexProjection hne hc hv).dist_le_mul y z
  rw [convexProjection_eq_self_of_mem hne hc hv hz, NNReal.coe_one, one_mul, dist_eq_norm,
    dist_eq_norm] at h
  exact h

/-- **The condition for $\delta = 4V^2$.** For real numbers $V \ge 0$ and $\eta \ge 0$ with
$4\eta V \le 1$, $V^2 + (4V^2)^2\eta^2 \le 4V^2/2$. -/
example {V η : ℝ} (hV : 0 ≤ V) (hη : 0 ≤ η) (h : 4 * η * V ≤ 1) :
    V ^ 2 + (4 * V ^ 2) ^ 2 * η ^ 2 ≤ 4 * V ^ 2 / 2 := by
  have h0 : 0 ≤ 4 * η * V := by positivity
  have h1 : (4 * η * V) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg V]

/-- **No round.** Under the hypotheses of the first theorem with $T = 0$, the empty regret plus
the violation term is at most $\|x_0 - x\|^2/(2\eta)$. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E} {proj : E → E}
    (hprojX : ∀ y, proj y ∈ X) (hproj : ∀ y, ∀ z ∈ X, ‖proj y - z‖ ≤ ‖y - z‖)
    {f : ℕ → E → ℝ} {u : ℕ → E → E} {g : E → ℝ} {v : E → E}
    (hf : ∀ t, ∀ x ∈ X, ∀ y ∈ X, f t x + ⟪u t x, y - x⟫_ℝ ≤ f t y)
    (hg : ∀ x ∈ X, ∀ y ∈ X, g x + ⟪v x, y - x⟫_ℝ ≤ g y) {G V D η δ : ℝ}
    (hu : ∀ t, ∀ x ∈ X, ‖u t x‖ ≤ G) (hv : ∀ x ∈ X, ‖v x‖ ≤ V) (hD : ∀ x ∈ X, |g x| ≤ D)
    (hη : 0 < η) (hcond : V ^ 2 + δ ^ 2 * η ^ 2 ≤ δ / 2) {x0 : E} (hx0 : x0 ∈ X) {x : E}
    (hx : x ∈ X) (hgx : g x ≤ 0) :
    (∑ t ∈ range 0, (f t (primalDualIter proj u v g η δ x0 t).1 - f t x)) +
        (max 0 (∑ t ∈ range 0, g (primalDualIter proj u v g η δ x0 t).1)) ^ 2 /
          (2 * (δ * η * (0 : ℕ) + 1 / η)) ≤ ‖x0 - x‖ ^ 2 / (2 * η) := by
  have h := (regret_add_violation_le hprojX hproj hf hg hu hv hD hη hcond hx0 0 hx hgx).2
  simpa using h

/-- **Without a constraint the multipliers stay $0$.** For a real inner product space $E$, a map
$\Pi : E \to E$, vectors $u_t(y)$, a step $\eta$, a start $x_0$ and every round $t$, the points
and multipliers with $g = 0$, $v = 0$ and $\delta = 0$ are the points of projected online
gradient descent $x_{t+1} = \Pi(x_t - \eta u_t(x_t))$ from $x_0$, and the multiplier $0$. -/
theorem no_constraint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (proj : E → E) (u : ℕ → E → E) (η : ℝ) (x0 : E) (t : ℕ) :
    primalDualIter proj u (fun _ => 0) (fun _ => 0) η 0 x0 t = (ogdIter proj u η x0 t, 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (proj ((primalDualIter proj u (fun _ => 0) (fun _ => 0) η 0 x0 t).1 - η •
        (u t (primalDualIter proj u (fun _ => 0) (fun _ => 0) η 0 x0 t).1 +
          (primalDualIter proj u (fun _ => 0) (fun _ => 0) η 0 x0 t).2 • 0)),
      max 0 ((primalDualIter proj u (fun _ => 0) (fun _ => 0) η 0 x0 t).2 +
        η * (0 - 0 * η * (primalDualIter proj u (fun _ => 0) (fun _ => 0) η 0 x0 t).2))) = _
    rw [ih]
    simp [ogdIter]

/-- **Without a constraint, the bound of online gradient descent.** For a set $X$, a map into $X$
that does not increase the distance to any point of $X$, losses $f_t$ with subgradients $u_t$ on
$X$ of norm at most $G$, $\eta > 0$, $x_0 \in X$ and $x \in X$, the points of projected online
gradient descent have regret at most $\|x_0 - x\|^2/(2\eta) + \eta TG^2$. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E} {proj : E → E}
    (hprojX : ∀ y, proj y ∈ X) (hproj : ∀ y, ∀ z ∈ X, ‖proj y - z‖ ≤ ‖y - z‖)
    {f : ℕ → E → ℝ} {u : ℕ → E → E}
    (hf : ∀ t, ∀ x ∈ X, ∀ y ∈ X, f t x + ⟪u t x, y - x⟫_ℝ ≤ f t y) {G η : ℝ}
    (hu : ∀ t, ∀ x ∈ X, ‖u t x‖ ≤ G) (hη : 0 < η) {x0 : E} (hx0 : x0 ∈ X) (T : ℕ) {x : E}
    (hx : x ∈ X) :
    ∑ t ∈ range T, (f t (ogdIter proj u η x0 t) - f t x) ≤
      ‖x0 - x‖ ^ 2 / (2 * η) + η * T * G ^ 2 := by
  have h := (regret_add_violation_le (g := fun _ => 0) (v := fun _ => 0) (V := 0) (D := 0)
    (δ := 0) hprojX hproj hf (fun _ _ _ _ => by simp) hu (fun _ _ => by simp)
    (fun _ _ => by simp) hη (by norm_num) hx0 T hx le_rfl).2
  simp only [no_constraint, sum_const_zero, max_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero] at h
  simpa using h

-- The clamp to `[-1, 1]`.
private noncomputable def clamp (y : ℝ) : ℝ := max (-1) (min 1 y)

-- The clamp takes values in `[-1, 1]`.
private theorem clamp_mem (y : ℝ) : clamp y ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

-- The clamp does not increase the distance to a point of `[-1, 1]`.
private theorem clamp_le (y : ℝ) : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖clamp y - z‖ ≤ ‖y - z‖ := by
  intro z hz
  obtain ⟨hz1, hz2⟩ := hz
  simp only [Real.norm_eq_abs, clamp]
  have a := le_abs_self (y - z)
  have b := neg_abs_le (y - z)
  rcases le_total y 1 with h1 | h1 <;> rcases le_total (-1) y with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2]
  · rw [min_eq_right h1, max_eq_left h2, abs_le]
    constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by norm_num), abs_le]
    constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by norm_num), abs_le]
    constructor <;> linarith

/-- **The interval $[-1, 1]$, two rounds.** With the clamp to $[-1, 1]$, the losses
$f_t(x) = -x$ with subgradient $-1$, the constraint $g(x) = x - 1/2$ with subgradient $1$,
$\eta = 1/4$, $\delta = 4$ and $x_0 = 1$: $(x_1, \lambda_1) = (1, 1/8)$ and
$(x_2, \lambda_2) = (1, 7/32)$; for $T = 2$ and $x = 1/2$, with $G = 1$, $V = 1$ and $D = 3/2$,
the inequality of the first theorem holds, its left side is $-11/12$ and its right side is
$17/8$. -/
example :
    let p := primalDualIter clamp (fun _ _ => -1) (fun _ => 1) (fun x => x - 1 / 2) (1 / 4) 4 1
    p 1 = (1, 1 / 8) ∧ p 2 = (1, 7 / 32) ∧
      (∑ t ∈ range 2, (-(p t).1 - -(1 / 2))) +
          (max 0 (∑ t ∈ range 2, ((p t).1 - 1 / 2))) ^ 2 /
            (2 * (4 * (1 / 4) * (2 : ℕ) + 1 / (1 / 4))) ≤
        ‖(1 : ℝ) - 1 / 2‖ ^ 2 / (2 * (1 / 4)) + 1 / 4 * (2 : ℕ) * (1 ^ 2 + (3 / 2) ^ 2) ∧
      (∑ t ∈ range 2, (-(p t).1 - -(1 / 2))) +
          (max 0 (∑ t ∈ range 2, ((p t).1 - 1 / 2))) ^ 2 /
            (2 * (4 * (1 / 4) * (2 : ℕ) + 1 / (1 / 4))) = -11 / 12 ∧
      ‖(1 : ℝ) - 1 / 2‖ ^ 2 / (2 * (1 / 4)) + 1 / 4 * (2 : ℕ) * (1 ^ 2 + (3 / 2) ^ 2) =
        17 / 8 := by
  intro p
  have h1 : p 1 = (1, 1 / 8) := by
    simp only [p, primalDualIter, clamp]
    norm_num
  have h2 : p 2 = (1, 7 / 32) := by
    change (clamp ((p 1).1 - (1 / 4 : ℝ) • (-1 + (p 1).2 • (1 : ℝ))),
      max 0 ((p 1).2 + 1 / 4 * (((p 1).1 - 1 / 2) - 4 * (1 / 4) * (p 1).2))) = _
    rw [h1]
    simp only [clamp]
    norm_num
  have h0 : p 0 = (1, 0) := rfl
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · exact (regret_add_violation_le (X := Set.Icc (-1) 1) (G := 1) (V := 1) (D := 3 / 2)
      clamp_mem clamp_le (fun _ x _ y _ => by simp)
      (fun x _ y _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ => by simp) (fun x hx => by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by norm_num) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)).2
  · simp only [sum_range_succ, sum_range_zero, h0, h1]
    norm_num
  · norm_num

end CSLibExtTest.MachineLearning.LongTermConstraints
