/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineGradientDescentRegretBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Online learning with a constraint that holds on average

An online learner must also respect a constraint: a cost, a latency, a rate of refusals.
Projecting on the allowed set in every round may be too hard, and a violation in one round is not
a disaster. Can a learner that makes only simple steps have a small regret and a small total
violation?

In round $t$ the learner plays a point $x_t$ of a set $X$ in a real inner product space and pays
$f_t(x_t)$; the constraint is $g \le 0$, and the learner uses $g$ and its subgradient $v$ only at
the points $x_t$. It makes a gradient step in the point, for the loss plus $\lambda_t g$, mapped
back by a map $\Pi$ into $X$ that does not increase the distance to any point of $X$, and a
gradient step in the multiplier $\lambda_t \ge 0$, kept small by the term $-\delta\eta\lambda_t$.
The losses and the constraint enter through subgradients $u_t$ and $v$ on $X$, with
$\|u_t\| \le G$, $\|v\| \le V$ and $|g| \le D$ on $X$; the step is $\eta > 0$, and
$V^2 + \delta^2\eta^2 \le \delta/2$. The regret against $x$ is $\sum_{t<T}(f_t(x_t) - f_t(x))$
and the total violation is $[S]_+ = \max(0, S)$ with $S = \sum_{t<T} g(x_t)$.

* `primalDualIter`: the points $x_t$ and the multipliers $\lambda_t$.
* `regret_add_violation_le`: under these hypotheses, $x_t \in X$, $\lambda_t \ge 0$, and for every
  $x \in X$ with $g(x) \le 0$ the regret plus $[S]_+^2/(2(\delta\eta T + 1/\eta))$ is at most
  $\|x_0 - x\|^2/(2\eta) + \eta T(G^2 + D^2)$.
* `regret_le`: if moreover $X$ has diameter at most $R$, the regret against every $x \in X$ with
  $g(x) \le 0$ is at most $R^2/(2\eta) + \eta T(G^2 + D^2)$, and at most
  $R\sqrt{2T(G^2 + D^2)}$ for $\eta = R/\sqrt{2T(G^2 + D^2)}$ when $R > 0$ and
  $T(G^2 + D^2) > 0$.
* `violation_le`: if moreover $X$ has diameter at most $R$ and $f_t(x) - f_t(x_t) \le F$ for
  $t < T$, then $[S]_+ \le \sqrt{2(\delta\eta T + 1/\eta)(FT + R^2/(2\eta) + \eta T(G^2 + D^2))}$;
  for $\delta = 4V^2$, $T \ge 1$, $R > 0$, $G^2 + D^2 > 0$ and $\eta = R/\sqrt{2T(G^2 + D^2)}$,
  $[S]_+ \le \sqrt{2ab}\,T^{3/4}$ and $[S]_+/T \le \sqrt{2ab}\,T^{-1/4}$, where
  $a = 4V^2R/\sqrt{2(G^2 + D^2)} + \sqrt{2(G^2 + D^2)}/R$ and $b = F + R\sqrt{2(G^2 + D^2)}$.

**Reading.** Let $X$ have diameter at most $R > 0$, let $G^2 + D^2 > 0$ and $T \ge 1$, and take
$\delta = 4V^2$ and $\eta = R/\sqrt{2T(G^2 + D^2)}$ with $V^2 + \delta^2\eta^2 \le \delta/2$, which
holds when $V \ge 0$ and $4\eta V \le 1$. Then the regret against every point $x \in X$ with
$g(x) \le 0$ is at most $R\sqrt{2T(G^2 + D^2)}$, of order $\sqrt T$. If moreover
$f_t(x) - f_t(x_t) \le F$ for $t < T$, the total violation is at most $\sqrt{2ab}\,T^{3/4}$, and
the violation per round $[S]_+/T$ is at most $\sqrt{2ab}\,T^{-1/4}$. The total violation is the
positive part of a sum: a round with $g(x_t) < 0$ makes up for a round with $g(x_t) > 0$. With
$g = 0$, $v = 0$, $V = 0$ and $\delta = 0$ the multipliers stay $0$ and the points are those of
projected online gradient descent (a test).

Not claimed: a bound on $\sum_{t<T}\max(0, g(x_t))$, in which no round makes up for another, or
on a constraint that changes from round to round.

## References

* M. Mahdavi, R. Jin and T. Yang, *Trading regret for efficiency: online convex optimization with
  long term constraints*, Journal of Machine Learning Research 13 (2012).
* M. Zinkevich, *Online Convex Programming and Generalized Infinitesimal Gradient Ascent*,
  Proceedings of the Twentieth International Conference on Machine Learning (ICML), 2003.
-/

@[expose] public section

namespace Cslib.MachineLearning.LongTermConstraints

open Finset
open scoped InnerProductSpace
open Cslib.MachineLearning.OnlineGradientDescentRegretBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The points and the multipliers of the primal-dual steps with a regularized multiplier.**
Let $E$ be a real inner product space, $\Pi : E \to E$ a map, for instance the nearest-point
projection on a nonempty complete convex subset of $E$, $u_t(y) \in E$ for rounds
$t = 0, 1, \dots$ and points $y$, $v : E \to E$, $g : E \to \mathbb{R}$, real numbers $\eta$ and
$\delta$, and $x_0 \in E$. The points $x_t$ and the multipliers $\lambda_t$ are $\lambda_0 = 0$ and
$$x_{t+1} = \Pi\bigl(x_t - \eta(u_t(x_t) + \lambda_t v(x_t))\bigr),\qquad
\lambda_{t+1} = \max\bigl(0, \lambda_t + \eta(g(x_t) - \delta\eta\lambda_t)\bigr).$$
They use $g$ and $v$ only at the points $x_t$.

Source: the gradient steps in the point and in the multiplier, with the term $-\delta\eta\lambda_t$,
are the algorithm of M. Mahdavi, R. Jin and T. Yang, *Trading regret for efficiency: online convex
optimization with long term constraints*, Journal of Machine Learning Research 13 (2012). The
projected gradient step in the point is that of M. Zinkevich, *Online Convex Programming and
Generalized Infinitesimal Gradient Ascent*, Proceedings of the Twentieth International Conference on
Machine Learning (ICML), 2003. -/
noncomputable def primalDualIter (proj : E → E) (u : ℕ → E → E) (v : E → E) (g : E → ℝ)
    (η δ : ℝ) (x0 : E) : ℕ → E × ℝ
  | 0 => (x0, 0)
  | t + 1 =>
    let p := primalDualIter proj u v g η δ x0 t
    (proj (p.1 - η • (u t p.1 + p.2 • v p.1)), max 0 (p.2 + η * (g p.1 - δ * η * p.2)))

-- The iterates stay in `X` and the multipliers are nonnegative.
private theorem iter_mem {X : Set E} {proj : E → E} (hprojX : ∀ y, proj y ∈ X) (u : ℕ → E → E)
    (v : E → E) (g : E → ℝ) (η δ : ℝ) {x0 : E} (hx0 : x0 ∈ X) (t : ℕ) :
    (primalDualIter proj u v g η δ x0 t).1 ∈ X ∧ 0 ≤ (primalDualIter proj u v g η δ x0 t).2 := by
  cases t with
  | zero => exact ⟨hx0, le_rfl⟩
  | succ t => exact ⟨hprojX _, le_max_left _ _⟩

-- One round: the regret, the multiplier `lam` times the constraint and the penalty are bounded by
-- the drop of `(‖x_t - x‖² + (λ_t - lam)²) / (2η)` plus `η (G² + D²)`.
private theorem round_le {X : Set E} {proj : E → E} (hprojX : ∀ y, proj y ∈ X)
    (hproj : ∀ y, ∀ z ∈ X, ‖proj y - z‖ ≤ ‖y - z‖) {f : ℕ → E → ℝ} {u : ℕ → E → E}
    {g : E → ℝ} {v : E → E} (hf : ∀ t, ∀ x ∈ X, ∀ y ∈ X, f t x + ⟪u t x, y - x⟫_ℝ ≤ f t y)
    (hg : ∀ x ∈ X, ∀ y ∈ X, g x + ⟪v x, y - x⟫_ℝ ≤ g y) {G V D η δ : ℝ}
    (hu : ∀ t, ∀ x ∈ X, ‖u t x‖ ≤ G) (hv : ∀ x ∈ X, ‖v x‖ ≤ V) (hD : ∀ x ∈ X, |g x| ≤ D)
    (hη : 0 < η) (hcond : V ^ 2 + δ ^ 2 * η ^ 2 ≤ δ / 2) {x0 : E} (hx0 : x0 ∈ X)
    {x : E} (hx : x ∈ X) (hgx : g x ≤ 0) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℕ) :
    f t (primalDualIter proj u v g η δ x0 t).1 - f t x +
        lam * g (primalDualIter proj u v g η δ x0 t).1 - δ * η * lam ^ 2 / 2 ≤
      (‖(primalDualIter proj u v g η δ x0 t).1 - x‖ ^ 2 +
          ((primalDualIter proj u v g η δ x0 t).2 - lam) ^ 2) / (2 * η) -
        (‖(primalDualIter proj u v g η δ x0 (t + 1)).1 - x‖ ^ 2 +
          ((primalDualIter proj u v g η δ x0 (t + 1)).2 - lam) ^ 2) / (2 * η) +
        η * (G ^ 2 + D ^ 2) := by
  obtain ⟨hxt, hlt⟩ := iter_mem hprojX u v g η δ hx0 t
  have hx1 : (primalDualIter proj u v g η δ x0 (t + 1)).1 =
      proj ((primalDualIter proj u v g η δ x0 t).1 - η •
        (u t (primalDualIter proj u v g η δ x0 t).1 +
          (primalDualIter proj u v g η δ x0 t).2 • v (primalDualIter proj u v g η δ x0 t).1)) :=
    rfl
  have hl1 : (primalDualIter proj u v g η δ x0 (t + 1)).2 =
      max 0 ((primalDualIter proj u v g η δ x0 t).2 + η * (g (primalDualIter proj u v g η δ x0 t).1
        - δ * η * (primalDualIter proj u v g η δ x0 t).2)) := rfl
  set xt := (primalDualIter proj u v g η δ x0 t).1
  set lt := (primalDualIter proj u v g η δ x0 t).2
  set x1 := (primalDualIter proj u v g η δ x0 (t + 1)).1
  set l1 := (primalDualIter proj u v g η δ x0 (t + 1)).2
  set w := u t xt + lt • v xt with hw
  set P := ⟪u t xt, xt - x⟫_ℝ
  set Q := ⟪v xt, xt - x⟫_ℝ
  have h2η : (0 : ℝ) < 2 * η := by linarith
  have hδ : 0 ≤ δ := by nlinarith [sq_nonneg V, sq_nonneg (δ * η)]
  -- the step in `x`
  have hdes := descent_step_of_nonexpansive hproj hx xt w hη
  rw [← hx1] at hdes
  have hdes2 : 2 * η * ⟪w, xt - x⟫_ℝ ≤ ‖xt - x‖ ^ 2 - ‖x1 - x‖ ^ 2 + η ^ 2 * ‖w‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hdes h2η.le
    have e : 2 * η * ((‖xt - x‖ ^ 2 - ‖x1 - x‖ ^ 2) / (2 * η) + η / 2 * ‖w‖ ^ 2) =
        ‖xt - x‖ ^ 2 - ‖x1 - x‖ ^ 2 + η ^ 2 * ‖w‖ ^ 2 := by
      field_simp
    linarith
  have hinner : ⟪w, xt - x⟫_ℝ = P + lt * Q := by
    rw [hw, inner_add_left, real_inner_smul_left]
  have hfP : f t xt - f t x ≤ P := by
    have h := hf t xt hxt x hx
    have e : ⟪u t xt, x - xt⟫_ℝ = -P := by rw [← inner_neg_right, neg_sub]
    linarith
  have hgQ : g xt - g x ≤ Q := by
    have h := hg xt hxt x hx
    have e : ⟪v xt, x - xt⟫_ℝ = -Q := by rw [← inner_neg_right, neg_sub]
    linarith
  have hnormw : ‖w‖ ≤ G + lt * V := by
    calc ‖w‖ ≤ ‖u t xt‖ + ‖lt • v xt‖ := norm_add_le _ _
      _ = ‖u t xt‖ + lt * ‖v xt‖ := by rw [norm_smul, Real.norm_of_nonneg hlt]
      _ ≤ G + lt * V := add_le_add (hu t xt hxt) (mul_le_mul_of_nonneg_left (hv xt hxt) hlt)
  have hw2 : ‖w‖ ^ 2 ≤ 2 * G ^ 2 + 2 * (lt ^ 2 * V ^ 2) := by
    have h0 := norm_nonneg w
    nlinarith [sq_nonneg (G - lt * V)]
  -- the step in the multiplier
  have hlam1 : (l1 - lam) ^ 2 ≤ (lt + η * (g xt - δ * η * lt) - lam) ^ 2 := by
    rw [hl1]
    rcases le_total 0 (lt + η * (g xt - δ * η * lt)) with hpos | hneg
    · rw [max_eq_right hpos]
    · rw [max_eq_left hneg]
      nlinarith
  have hh2 : (g xt - δ * η * lt) ^ 2 ≤ 2 * D ^ 2 + 2 * (δ ^ 2 * η ^ 2 * lt ^ 2) := by
    have hg2 : g xt ^ 2 ≤ D ^ 2 := by
      have := hD xt hxt
      nlinarith [abs_nonneg (g xt), sq_abs (g xt)]
    nlinarith [sq_nonneg (g xt + δ * η * lt)]
  have key : 2 * η * (f t xt - f t x + lam * g xt - δ * η * lam ^ 2 / 2) ≤
      (‖xt - x‖ ^ 2 + (lt - lam) ^ 2) - (‖x1 - x‖ ^ 2 + (l1 - lam) ^ 2) +
        2 * η ^ 2 * (G ^ 2 + D ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left hfP h2η.le
    have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgQ hlt) h2η.le
    have a3 := mul_le_mul_of_nonneg_left hw2 (sq_nonneg η)
    have a4 := mul_le_mul_of_nonneg_left hh2 (sq_nonneg η)
    have a5 := mul_le_mul_of_nonneg_left hcond (mul_nonneg (sq_nonneg η) (sq_nonneg lt))
    have a6 : 0 ≤ 2 * η * (lt * -g x) := mul_nonneg h2η.le (mul_nonneg hlt (by linarith))
    have a7 : 0 ≤ δ * η ^ 2 * (lam - lt) ^ 2 :=
      mul_nonneg (mul_nonneg hδ (sq_nonneg η)) (sq_nonneg _)
    rw [hinner] at hdes2
    linear_combination a1 + a2 + hdes2 + a3 + hlam1 + a4 + 2 * a5 + a6 + a7
  have e : (‖xt - x‖ ^ 2 + (lt - lam) ^ 2) / (2 * η) - (‖x1 - x‖ ^ 2 + (l1 - lam) ^ 2) / (2 * η) +
      η * (G ^ 2 + D ^ 2) = ((‖xt - x‖ ^ 2 + (lt - lam) ^ 2) - (‖x1 - x‖ ^ 2 + (l1 - lam) ^ 2) +
        2 * η ^ 2 * (G ^ 2 + D ^ 2)) / (2 * η) := by
    field_simp
  rw [e, le_div_iff₀ h2η]
  linarith

/-- **For losses and a constraint given through subgradients on $X$ bounded by $G$ and $V$, with
$|g| \le D$ on $X$, a map into $X$ that does not increase the distance to any point of $X$,
$\eta > 0$, $V^2 + \delta^2\eta^2 \le \delta/2$ and $x_0 \in X$, the points stay in $X$, the
multipliers are nonnegative, and for every $x \in X$ with $g(x) \le 0$ the regret plus
$[\sum_{t<T} g(x_t)]_+^2/(2(\delta\eta T + 1/\eta))$ is at most
$\|x_0 - x\|^2/(2\eta) + \eta T(G^2 + D^2)$.**
Let $E$ be a real inner product space and $X \subseteq E$. Let $\Pi : E \to E$ take values in
$X$ with $\|\Pi(y) - z\| \le \|y - z\|$ for every $y \in E$ and $z \in X$. For rounds
$t = 0, 1, \dots$ let $f_t : E \to \mathbb{R}$ be losses and $g : E \to \mathbb{R}$ a constraint
function, with vectors $u_t(y)$ and $v(y)$ such that $f_t(y) + \langle u_t(y), z - y\rangle \le
f_t(z)$ and $g(y) + \langle v(y), z - y\rangle \le g(z)$ for all $y, z \in X$, and with
$\|u_t(y)\| \le G$, $\|v(y)\| \le V$ and $|g(y)| \le D$ for $y \in X$. Let $\eta > 0$ and $\delta$
be real numbers with $V^2 + \delta^2\eta^2 \le \delta/2$, let $x_0 \in X$, and let $\lambda_0 = 0$,
$x_{t+1} = \Pi\bigl(x_t - \eta(u_t(x_t) + \lambda_t v(x_t))\bigr)$ and
$\lambda_{t+1} = \max\bigl(0, \lambda_t + \eta(g(x_t) - \delta\eta\lambda_t)\bigr)$. Let $T$ be a
natural number, $x \in X$ a point with $g(x) \le 0$, $S = \sum_{t<T} g(x_t)$ and
$[S]_+ = \max(0, S)$. Then:

1. $x_t \in X$ and $\lambda_t \ge 0$ for every $t$;
2. $\sum_{t<T}(f_t(x_t) - f_t(x)) + [S]_+^2/(2(\delta\eta T + 1/\eta)) \le
   \|x_0 - x\|^2/(2\eta) + \eta T(G^2 + D^2)$.

Source: the algorithm and, for it, a regret of order $\sqrt T$ and a total violation of order
$T^{3/4}$ are in M. Mahdavi, R. Jin and T. Yang, *Trading regret for efficiency: online convex
optimization with long term constraints*, Journal of Machine Learning Research 13 (2012); for a
projection on a ball and one constraint, item 2, with these constants and the radius of the ball in
place of $\|x_0 - x\|$, is in substance an inequality of their proof. Derived here: item 1, and item
2 for every map into $X$ that does not increase the distance to the points of $X$ and with $\|x_0 -
x\|$, with their proofs. -/
theorem regret_add_violation_le {X : Set E} {proj : E → E} (hprojX : ∀ y, proj y ∈ X)
    (hproj : ∀ y, ∀ z ∈ X, ‖proj y - z‖ ≤ ‖y - z‖) {f : ℕ → E → ℝ} {u : ℕ → E → E}
    {g : E → ℝ} {v : E → E} (hf : ∀ t, ∀ x ∈ X, ∀ y ∈ X, f t x + ⟪u t x, y - x⟫_ℝ ≤ f t y)
    (hg : ∀ x ∈ X, ∀ y ∈ X, g x + ⟪v x, y - x⟫_ℝ ≤ g y) {G V D η δ : ℝ}
    (hu : ∀ t, ∀ x ∈ X, ‖u t x‖ ≤ G) (hv : ∀ x ∈ X, ‖v x‖ ≤ V) (hD : ∀ x ∈ X, |g x| ≤ D)
    (hη : 0 < η) (hcond : V ^ 2 + δ ^ 2 * η ^ 2 ≤ δ / 2) {x0 : E} (hx0 : x0 ∈ X) (T : ℕ)
    {x : E} (hx : x ∈ X) (hgx : g x ≤ 0) :
    let p := primalDualIter proj u v g η δ x0
    (∀ t, (p t).1 ∈ X ∧ 0 ≤ (p t).2) ∧
      (∑ t ∈ range T, (f t (p t).1 - f t x)) +
          (max 0 (∑ t ∈ range T, g (p t).1)) ^ 2 / (2 * (δ * η * T + 1 / η)) ≤
        ‖x0 - x‖ ^ 2 / (2 * η) + η * T * (G ^ 2 + D ^ 2) := by
  intro p
  refine ⟨fun t => iter_mem hprojX u v g η δ hx0 t, ?_⟩
  have hδ : 0 ≤ δ := by nlinarith [sq_nonneg V, sq_nonneg (δ * η)]
  set S := ∑ t ∈ range T, g (p t).1
  set M := max 0 S with hMdef
  set c := δ * η * T + 1 / η with hcdef
  have hc : 0 < c := by positivity
  have hM : 0 ≤ M := le_max_left _ _
  have hMS : M * S = M ^ 2 := by
    rcases le_total 0 S with h | h
    · rw [hMdef, max_eq_right h]; ring
    · rw [hMdef, max_eq_left h]; ring
  set lam := M / c with hlamdef
  have hlam : 0 ≤ lam := div_nonneg hM hc.le
  set Φ : ℕ → ℝ := fun t => (‖(p t).1 - x‖ ^ 2 + ((p t).2 - lam) ^ 2) / (2 * η) with hΦ
  have hsum := sum_le_sum fun t (_ : t ∈ range T) =>
    round_le hprojX hproj hf hg hu hv hD hη hcond hx0 hx hgx hlam t
  have hR : ∑ t ∈ range T, (Φ t - Φ (t + 1) + η * (G ^ 2 + D ^ 2)) =
      Φ 0 - Φ T + T * (η * (G ^ 2 + D ^ 2)) := by
    rw [sum_add_distrib, sum_range_sub', sum_const, card_range, nsmul_eq_mul]
  have hL : ∑ t ∈ range T, (f t (p t).1 - f t x + lam * g (p t).1 - δ * η * lam ^ 2 / 2) =
      (∑ t ∈ range T, (f t (p t).1 - f t x)) + lam * S - T * (δ * η * lam ^ 2 / 2) := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  change ∑ t ∈ range T, (f t (p t).1 - f t x + lam * g (p t).1 - δ * η * lam ^ 2 / 2) ≤
    ∑ t ∈ range T, (Φ t - Φ (t + 1) + η * (G ^ 2 + D ^ 2)) at hsum
  rw [hR, hL] at hsum
  have hΦ0 : Φ 0 = (‖x0 - x‖ ^ 2 + lam ^ 2) / (2 * η) := by
    simp only [hΦ]
    congr 2
    change (0 - lam) ^ 2 = lam ^ 2
    ring
  have hΦT : 0 ≤ Φ T := by positivity
  have h1 : T * (δ * η * lam ^ 2 / 2) + lam ^ 2 / (2 * η) = lam ^ 2 * c / 2 := by
    rw [hcdef]
    field_simp
  have h2 : lam * S = M ^ 2 / c := by rw [hlamdef, div_mul_eq_mul_div, hMS]
  have h3 : lam ^ 2 * c / 2 = M ^ 2 / (2 * c) := by
    rw [hlamdef]
    field_simp
  have hkey : lam * S - T * (δ * η * lam ^ 2 / 2) - lam ^ 2 / (2 * η) = M ^ 2 / (2 * c) := by
    have h4 : M ^ 2 / c = 2 * (M ^ 2 / (2 * c)) := by field_simp
    linarith
  have hfin : ‖x0 - x‖ ^ 2 / (2 * η) + η * T * (G ^ 2 + D ^ 2) =
      (‖x0 - x‖ ^ 2 + lam ^ 2) / (2 * η) + T * (η * (G ^ 2 + D ^ 2)) - lam ^ 2 / (2 * η) := by
    ring
  rw [hfin]
  linarith

/-- **For losses and a constraint given through subgradients on $X$ bounded by $G$ and $V$, with
$|g| \le D$ on a set $X$ of diameter at most $R$, a map into $X$ that does not increase the
distance to any point of $X$, $\eta > 0$, $V^2 + \delta^2\eta^2 \le \delta/2$ and $x_0 \in X$, the
regret against every $x \in X$ with $g(x) \le 0$ is at most $R^2/(2\eta) + \eta T(G^2 + D^2)$, and
at most $R\sqrt{2T(G^2 + D^2)}$ for $\eta = R/\sqrt{2T(G^2 + D^2)}$ when $R > 0$ and
$T(G^2 + D^2) > 0$.**
Let $E$ be a real inner product space and $X \subseteq E$. Let $\Pi : E \to E$ take values in
$X$ with $\|\Pi(y) - z\| \le \|y - z\|$ for every $y \in E$ and $z \in X$. For rounds
$t = 0, 1, \dots$ let $f_t : E \to \mathbb{R}$ be losses and $g : E \to \mathbb{R}$ a constraint
function, with vectors $u_t(y)$ and $v(y)$ such that $f_t(y) + \langle u_t(y), z - y\rangle \le
f_t(z)$ and $g(y) + \langle v(y), z - y\rangle \le g(z)$ for all $y, z \in X$, and with
$\|u_t(y)\| \le G$, $\|v(y)\| \le V$ and $|g(y)| \le D$ for $y \in X$. Let $\eta > 0$ and $\delta$
be real numbers with $V^2 + \delta^2\eta^2 \le \delta/2$, let $x_0 \in X$, and let $\lambda_0 = 0$,
$x_{t+1} = \Pi\bigl(x_t - \eta(u_t(x_t) + \lambda_t v(x_t))\bigr)$ and
$\lambda_{t+1} = \max\bigl(0, \lambda_t + \eta(g(x_t) - \delta\eta\lambda_t)\bigr)$. Let $T$ be a
natural number, $x \in X$ a point with $g(x) \le 0$, $S = \sum_{t<T} g(x_t)$ and
$[S]_+ = \max(0, S)$. Suppose $\|y - z\| \le R$ for all $y, z \in X$. Then:

1. $\sum_{t<T}(f_t(x_t) - f_t(x)) \le R^2/(2\eta) + \eta T(G^2 + D^2)$;
2. if $R > 0$, $T(G^2 + D^2) > 0$ and $\eta = R/\sqrt{2T(G^2 + D^2)}$, then
   $\sum_{t<T}(f_t(x_t) - f_t(x)) \le R\sqrt{2T(G^2 + D^2)}$.

Source: for this algorithm with a projection on a ball, the regret bound $R\sqrt{2T(G^2 + D^2)}$ for
this step is, in substance, in M. Mahdavi, R. Jin and T. Yang, *Trading regret for efficiency:
online convex optimization with long term constraints*, Journal of Machine Learning Research 13
(2012). Derived here: item 1, and both items for every map into $X$ that does not increase the
distance to the points of $X$, with their proofs. -/
theorem regret_le {X : Set E} {proj : E → E} (hprojX : ∀ y, proj y ∈ X)
    (hproj : ∀ y, ∀ z ∈ X, ‖proj y - z‖ ≤ ‖y - z‖) {f : ℕ → E → ℝ} {u : ℕ → E → E}
    {g : E → ℝ} {v : E → E} (hf : ∀ t, ∀ x ∈ X, ∀ y ∈ X, f t x + ⟪u t x, y - x⟫_ℝ ≤ f t y)
    (hg : ∀ x ∈ X, ∀ y ∈ X, g x + ⟪v x, y - x⟫_ℝ ≤ g y) {G V D R η δ : ℝ}
    (hu : ∀ t, ∀ x ∈ X, ‖u t x‖ ≤ G) (hv : ∀ x ∈ X, ‖v x‖ ≤ V) (hD : ∀ x ∈ X, |g x| ≤ D)
    (hR : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ R) (hη : 0 < η)
    (hcond : V ^ 2 + δ ^ 2 * η ^ 2 ≤ δ / 2) {x0 : E} (hx0 : x0 ∈ X) (T : ℕ) {x : E}
    (hx : x ∈ X) (hgx : g x ≤ 0) :
    let p := primalDualIter proj u v g η δ x0
    (∑ t ∈ range T, (f t (p t).1 - f t x)) ≤ R ^ 2 / (2 * η) + η * T * (G ^ 2 + D ^ 2) ∧
      (0 < R → 0 < T * (G ^ 2 + D ^ 2) → η = R / √(2 * T * (G ^ 2 + D ^ 2)) →
        ∑ t ∈ range T, (f t (p t).1 - f t x) ≤ R * √(2 * T * (G ^ 2 + D ^ 2))) := by
  intro p
  obtain ⟨-, h1⟩ := regret_add_violation_le hprojX hproj hf hg hu hv hD hη hcond hx0 T hx hgx
  have hδ : 0 ≤ δ := by nlinarith [sq_nonneg V, sq_nonneg (δ * η)]
  have hnn : 0 ≤ (max 0 (∑ t ∈ range T, g (p t).1)) ^ 2 / (2 * (δ * η * T + 1 / η)) := by
    positivity
  have hx0R : ‖x0 - x‖ ^ 2 ≤ R ^ 2 := by
    have h := hR x0 hx0 x hx
    nlinarith [norm_nonneg (x0 - x)]
  have hdiv : ‖x0 - x‖ ^ 2 / (2 * η) ≤ R ^ 2 / (2 * η) :=
    div_le_div_of_nonneg_right hx0R (by positivity)
  have hreg : ∑ t ∈ range T, (f t (p t).1 - f t x) ≤ R ^ 2 / (2 * η) + η * T * (G ^ 2 + D ^ 2) := by
    linarith
  refine ⟨hreg, fun hR0 hTQ hηeq => hreg.trans_eq ?_⟩
  have hs : 0 < √(2 * T * (G ^ 2 + D ^ 2)) := Real.sqrt_pos.2 (by linarith)
  have hs2 : √(2 * T * (G ^ 2 + D ^ 2)) ^ 2 = 2 * T * (G ^ 2 + D ^ 2) :=
    Real.sq_sqrt (by linarith)
  rw [hηeq]
  field_simp
  nlinarith [hs2]

/-- **For losses and a constraint given through subgradients on $X$ bounded by $G$ and $V$, with
$|g| \le D$ on a set $X$ of diameter at most $R$, a map into $X$ that does not increase the
distance to any point of $X$, $\eta > 0$, $V^2 + \delta^2\eta^2 \le \delta/2$, $x_0 \in X$, a point
$x \in X$ with $g(x) \le 0$ and $f_t(x) - f_t(x_t) \le F$ for $t < T$, the total violation
$[\sum_{t<T} g(x_t)]_+$ is at most
$\sqrt{2(\delta\eta T + 1/\eta)(FT + R^2/(2\eta) + \eta T(G^2 + D^2))}$; for $\delta = 4V^2$,
$T \ge 1$, $R > 0$, $G^2 + D^2 > 0$ and $\eta = R/\sqrt{2T(G^2 + D^2)}$ it is at most
$\sqrt{2ab}\,T^{3/4}$, and the violation per round at most $\sqrt{2ab}\,T^{-1/4}$, for the
constants $a$ and $b$ below.**
Let $E$ be a real inner product space and $X \subseteq E$. Let $\Pi : E \to E$ take values in
$X$ with $\|\Pi(y) - z\| \le \|y - z\|$ for every $y \in E$ and $z \in X$. For rounds
$t = 0, 1, \dots$ let $f_t : E \to \mathbb{R}$ be losses and $g : E \to \mathbb{R}$ a constraint
function, with vectors $u_t(y)$ and $v(y)$ such that $f_t(y) + \langle u_t(y), z - y\rangle \le
f_t(z)$ and $g(y) + \langle v(y), z - y\rangle \le g(z)$ for all $y, z \in X$, and with
$\|u_t(y)\| \le G$, $\|v(y)\| \le V$ and $|g(y)| \le D$ for $y \in X$. Let $\eta > 0$ and $\delta$
be real numbers with $V^2 + \delta^2\eta^2 \le \delta/2$, let $x_0 \in X$, and let $\lambda_0 = 0$,
$x_{t+1} = \Pi\bigl(x_t - \eta(u_t(x_t) + \lambda_t v(x_t))\bigr)$ and
$\lambda_{t+1} = \max\bigl(0, \lambda_t + \eta(g(x_t) - \delta\eta\lambda_t)\bigr)$. Let $T$ be a
natural number, $x \in X$ a point with $g(x) \le 0$, $S = \sum_{t<T} g(x_t)$ and
$[S]_+ = \max(0, S)$.
Suppose $\|y - z\| \le R$ for all $y, z \in X$ and $f_t(x) - f_t(x_t) \le F$ for every $t < T$.
Let $a = 4V^2R/\sqrt{2(G^2 + D^2)} + \sqrt{2(G^2 + D^2)}/R$ and $b = F + R\sqrt{2(G^2 + D^2)}$.
Then:

1. $[S]_+ \le \sqrt{2(\delta\eta T + 1/\eta)(FT + R^2/(2\eta) + \eta T(G^2 + D^2))}$;
2. if $\delta = 4V^2$, $R > 0$, $G^2 + D^2 > 0$, $T \ge 1$ and $\eta = R/\sqrt{2T(G^2 + D^2)}$,
   then $[S]_+ \le \sqrt{2ab}\,T^{3/4}$ and $[S]_+/T \le \sqrt{2ab}\,T^{-1/4}$.

Source: for this algorithm with a projection on a ball, item 1 and a total violation of order
$T^{3/4}$ are, in substance, in M. Mahdavi, R. Jin and T. Yang, *Trading regret for efficiency:
online convex optimization with long term constraints*, Journal of Machine Learning Research 13
(2012). Derived here: the constants $a$ and $b$ of item 2, and both items for every map into $X$
that does not increase the distance to the points of $X$, with their proofs. -/
theorem violation_le {X : Set E} {proj : E → E} (hprojX : ∀ y, proj y ∈ X)
    (hproj : ∀ y, ∀ z ∈ X, ‖proj y - z‖ ≤ ‖y - z‖) {f : ℕ → E → ℝ} {u : ℕ → E → E}
    {g : E → ℝ} {v : E → E} (hf : ∀ t, ∀ x ∈ X, ∀ y ∈ X, f t x + ⟪u t x, y - x⟫_ℝ ≤ f t y)
    (hg : ∀ x ∈ X, ∀ y ∈ X, g x + ⟪v x, y - x⟫_ℝ ≤ g y) {G V D R F η δ : ℝ}
    (hu : ∀ t, ∀ x ∈ X, ‖u t x‖ ≤ G) (hv : ∀ x ∈ X, ‖v x‖ ≤ V) (hD : ∀ x ∈ X, |g x| ≤ D)
    (hR : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ R) (hη : 0 < η)
    (hcond : V ^ 2 + δ ^ 2 * η ^ 2 ≤ δ / 2) {x0 : E} (hx0 : x0 ∈ X) (T : ℕ) {x : E}
    (hx : x ∈ X) (hgx : g x ≤ 0) :
    let p := primalDualIter proj u v g η δ x0
    (∀ t < T, f t x - f t (p t).1 ≤ F) →
      max 0 (∑ t ∈ range T, g (p t).1) ≤
          √(2 * (δ * η * T + 1 / η) * (F * T + R ^ 2 / (2 * η) + η * T * (G ^ 2 + D ^ 2))) ∧
        (δ = 4 * V ^ 2 → 0 < R → 0 < G ^ 2 + D ^ 2 → 1 ≤ T →
          η = R / √(2 * T * (G ^ 2 + D ^ 2)) →
          max 0 (∑ t ∈ range T, g (p t).1) ≤
              √(2 * (4 * V ^ 2 * R / √(2 * (G ^ 2 + D ^ 2)) + √(2 * (G ^ 2 + D ^ 2)) / R) *
                (F + R * √(2 * (G ^ 2 + D ^ 2)))) * (T : ℝ) ^ ((3 : ℝ) / 4) ∧
            max 0 (∑ t ∈ range T, g (p t).1) / T ≤
              √(2 * (4 * V ^ 2 * R / √(2 * (G ^ 2 + D ^ 2)) + √(2 * (G ^ 2 + D ^ 2)) / R) *
                (F + R * √(2 * (G ^ 2 + D ^ 2)))) * (T : ℝ) ^ (-(1 : ℝ) / 4)) := by
  intro p hF
  obtain ⟨-, h1⟩ := regret_add_violation_le hprojX hproj hf hg hu hv hD hη hcond hx0 T hx hgx
  have hδ : 0 ≤ δ := by nlinarith [sq_nonneg V, sq_nonneg (δ * η)]
  set M := max 0 (∑ t ∈ range T, g (p t).1) with hMdef
  set c := δ * η * T + 1 / η with hcdef
  have hc : 0 < c := by positivity
  have hFsum : ∑ t ∈ range T, (f t x - f t (p t).1) ≤ F * T := by
    have h := sum_le_sum fun t ht => hF t (mem_range.1 ht)
    rw [sum_const, card_range, nsmul_eq_mul] at h
    linarith
  have hneg : ∑ t ∈ range T, (f t x - f t (p t).1) = -∑ t ∈ range T, (f t (p t).1 - f t x) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by ring
  have hx0R : ‖x0 - x‖ ^ 2 ≤ R ^ 2 := by
    have h := hR x0 hx0 x hx
    nlinarith [norm_nonneg (x0 - x)]
  have hdiv : ‖x0 - x‖ ^ 2 / (2 * η) ≤ R ^ 2 / (2 * η) :=
    div_le_div_of_nonneg_right hx0R (by positivity)
  have hM2 : M ^ 2 / (2 * c) ≤ F * T + R ^ 2 / (2 * η) + η * T * (G ^ 2 + D ^ 2) := by
    linarith
  have hM2' : M ^ 2 ≤ 2 * c * (F * T + R ^ 2 / (2 * η) + η * T * (G ^ 2 + D ^ 2)) := by
    rw [div_le_iff₀ (by positivity)] at hM2
    linarith
  have item1 : M ≤ √(2 * c * (F * T + R ^ 2 / (2 * η) + η * T * (G ^ 2 + D ^ 2))) :=
    (le_abs_self M).trans (Real.abs_le_sqrt hM2')
  refine ⟨item1, fun hδ4 hR0 hQ hT1 hηeq => ?_⟩
  set Q := G ^ 2 + D ^ 2 with hQdef
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hsT : 1 ≤ √(T : ℝ) := Real.one_le_sqrt.2 hT
  have hsT2 : √(T : ℝ) ^ 2 = T := Real.sq_sqrt (by linarith)
  have hs2 : 0 < √(2 * Q) := Real.sqrt_pos.2 (by linarith)
  have hs22 : √(2 * Q) ^ 2 = 2 * Q := Real.sq_sqrt (by linarith)
  have hsq : √(2 * T * Q) = √(T : ℝ) * √(2 * Q) := by
    rw [show (2 : ℝ) * T * Q = T * (2 * Q) by ring]
    exact Real.sqrt_mul (by linarith) _
  set a := 4 * V ^ 2 * R / √(2 * Q) + √(2 * Q) / R with hadef
  set b := F + R * √(2 * Q) with hbdef
  have ha : 0 ≤ a := by positivity
  have hc_eq : c = √(T : ℝ) * a := by
    rw [hcdef, hδ4, hηeq, hsq, hadef]
    field_simp
    linear_combination (-4 * V ^ 2 * R ^ 2) * hsT2
  have hK_eq : F * T + R ^ 2 / (2 * η) + η * T * Q = F * T + R * (√(T : ℝ) * √(2 * Q)) := by
    rw [hηeq, hsq]
    field_simp
    have e1 : √(T : ℝ) ^ 2 * √(2 * Q) ^ 2 = T * (2 * Q) := by rw [hsT2, hs22]
    linear_combination (-R) * e1
  have hsTle : √(T : ℝ) ≤ T := by
    have := mul_le_mul_of_nonneg_left hsT (Real.sqrt_nonneg (T : ℝ))
    linear_combination this + hsT2
  have hK_le : F * T + R ^ 2 / (2 * η) + η * T * Q ≤ T * b := by
    rw [hK_eq, hbdef]
    have := mul_le_mul_of_nonneg_left hsTle (mul_nonneg hR0.le hs2.le)
    linear_combination this
  have h2 : 2 * c * (F * T + R ^ 2 / (2 * η) + η * T * Q) ≤ 2 * a * b * (T * √(T : ℝ)) := by
    rw [hc_eq]
    have := mul_le_mul_of_nonneg_left hK_le
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (T : ℝ))) ha)
    linear_combination this
  have hpow : √((T : ℝ) * √(T : ℝ)) = (T : ℝ) ^ ((3 : ℝ) / 4) := by
    have hT0 : (0 : ℝ) < T := by linarith
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hT0.le (by norm_num),
      ← Real.rpow_mul hT0.le]
    norm_num
  have hmain : M ≤ √(2 * a * b) * (T : ℝ) ^ ((3 : ℝ) / 4) :=
    calc M ≤ √(2 * c * (F * T + R ^ 2 / (2 * η) + η * T * Q)) := item1
      _ ≤ √(2 * a * b * (T * √(T : ℝ))) := Real.sqrt_le_sqrt h2
      _ = √(2 * a * b) * √((T : ℝ) * √(T : ℝ)) := Real.sqrt_mul' _ (by positivity)
      _ = √(2 * a * b) * (T : ℝ) ^ ((3 : ℝ) / 4) := by rw [hpow]
  refine ⟨hmain, ?_⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hdiv := div_le_div_of_nonneg_right hmain hT0.le
  rw [mul_div_assoc, ← Real.rpow_sub_one hT0.ne'] at hdiv
  convert hdiv using 3
  norm_num

end Cslib.MachineLearning.LongTermConstraints
