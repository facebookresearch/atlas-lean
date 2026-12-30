/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Probability.KernelMeanEmbedding

/-!
# The exact price of linear losses on a ball

A learner picks a point of a ball, then the adversary reveals a linear loss. What does it cost not
to know the losses in advance, and does the dimension matter?

In each of the rounds $t = 0, \dots, T - 1$ the learner picks a point $x_t$ of a real inner product
space $E$ and then pays $\langle x_t, g_t \rangle$ for a loss $g_t \in E$ with $\|g_t\| \le G$. Its
regret is measured against the best fixed point of the closed ball of radius $D$ in hindsight:
$$\sum_{t < T} \langle x_t, g_t \rangle - \min_{\|u\| \le D} \sum_{t < T} \langle u, g_t \rangle.$$
A deterministic strategy chooses $x_t$ from $g_0, \dots, g_{t-1}$. In the lower bounds the losses
are chosen for the strategy, so that the adversary knows each point before it chooses the loss; for
a randomized learner the losses depend on its law only. Points outside the ball are allowed in the
lower bounds. Write $S_t = g_0 + \dots + g_{t-1}$.

* `Strategy`: a deterministic strategy.
* `play`: the point that a strategy plays in round $t$.
* `regret`: the regret against the best fixed point of the ball of radius $D$ in hindsight.
* `regret_eq`: for $D \ge 0$, the regret is $\sum_{t < T} \langle x_t, g_t \rangle + D \|S_T\|$.
* `potentialStrategy`: the strategy $x_t = -D S_t / \sqrt{\|S_t\|^2 + G^2 (T - t)}$.
* `regret_potentialStrategy_le`: for $D \ge 0$, every real $G$ and every $T \ge 0$, in every real
  inner product space, this strategy plays points of norm at most $D$ in the rounds $t < T$, and its
  regret is at most $D G \sqrt{T}$ against every sequence of $T$ losses of norm at most $G$.
* `exists_regret_ge`: for $D, G \ge 0$ and $T \ge 0$, in every real inner product space with two
  orthonormal vectors, every deterministic strategy has regret at least $D G \sqrt{T}$ against some
    sequence of $T$ losses of norm $G$; each of these losses has a nonnegative inner product with
  the point played, and $\|S_T\| = G \sqrt{T}$.
* `isLeast_guaranteedRegret`: for $D, G \ge 0$ and $T \ge 0$, the least regret that a deterministic
  strategy can guarantee against losses of norm at most $G$ is exactly $D G \sqrt{T}$, in every real
  inner product space with two orthonormal vectors; $T = 0$ gives $0$.
* `negSumStrategy`: on the line, the strategy $x_t = -S_t$; in two rounds it plays $x_0 = 0$ and
  $x_1 = -g_0$.
* `isLeast_guaranteedRegret_real_two`: on the line, with $D = 1$ and two losses in $[-1, 1]$, this
  strategy has regret at most $1$, and the least guaranteed regret is $1 < \sqrt{2}$.
* `exists_integral_regret_ge`: for $D, G \ge 0$ and $T \ge 0$, in every complete real inner product
  space with two orthonormal vectors, a randomized strategy, given by a deterministic strategy
  drawn from a probability measure, with points that are integrable in every round after every list
  of earlier losses, has mean regret at least $D G \sqrt{T}$ against some sequence of $T$ losses of
  norm $G$ that depends on its law only.

**Reading.** For $D, G \ge 0$ and against losses of norm at most $G$, a deterministic learner on the
ball of radius $D$ can guarantee the regret $D G \sqrt{T}$ and no smaller regret, in every real
inner product space with two orthonormal vectors, so that the value does not change with the
dimension from two on. A randomized learner with integrable points, in a complete space, does no
better on average. On the line the value is smaller: with $D = 1$ and losses in $[-1, 1]$ it is $1$
for two rounds, not $\sqrt{2}$.

## References

* J. Abernethy, P. L. Bartlett, A. Rakhlin and A. Tewari, *Optimal strategies and minimax lower
  bounds for online convex games*, Proceedings of the 21st Annual Conference on Learning Theory
  (COLT 2008), 2008.
* T. M. Cover, *Behavior of sequential predictors of binary sequences*, Transactions of the Fourth
  Prague Conference on Information Theory, Statistical Decision Functions, Random Processes (1965),
  published 1967.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace Cslib.MachineLearning.BallRegret

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Deterministic strategy of online linear optimization.** For a set $E$, a map that sends each
$t \ge 0$ and each list $g_0, \dots, g_{t-1}$ of elements of $E$, the losses seen before round $t$,
to the point of $E$ played in round $t$.

Source: in substance the player of J. Abernethy, P. L. Bartlett, A. Rakhlin and A. Tewari, *Optimal
strategies and minimax lower bounds for online convex games*, Proceedings of the 21st Annual
Conference on Learning Theory (COLT 2008), 2008; written here as a map from the earlier losses to a
point. -/
abbrev Strategy (E : Type*) := (t : ℕ) → (Fin t → E) → E

/-- **Point played in a round.** For a strategy $A$ on a set $E$, losses $g_0, \dots, g_{T-1}$ in
$E$ and a round $t < T$, the point $x_t = A(t, (g_0, \dots, g_{t-1}))$.

Source: in substance the online game of J. Abernethy, P. L. Bartlett, A. Rakhlin and A. Tewari,
*Optimal strategies and minimax lower bounds for online convex games*, Proceedings of the 21st
Annual Conference on Learning Theory (COLT 2008), 2008; written here for a strategy that is a
map. -/
def play {T : ℕ} (A : Strategy E) (g : Fin T → E) (t : Fin T) : E :=
  A t fun i : Fin t => g (Fin.castLE t.isLt.le i)

/-- **Regret against the best fixed point of a ball in hindsight.** For a real inner product space
$E$, a real radius $D$, a strategy and losses $g_0, \dots, g_{T-1} \in E$, with $x_t$ the point
played in round $t$, the number $\sum_{t < T} \langle x_t, g_t \rangle - m$, where $m$ is the
infimum of $\sum_{t < T} \langle u, g_t \rangle$ over the closed ball $\|u\| \le D$; for $D < 0$
the ball is empty and $m = 0$, the infimum of the empty set of reals by convention.

Source: in substance the regret of J. Abernethy, P. L. Bartlett, A. Rakhlin and A. Tewari, *Optimal
strategies and minimax lower bounds for online convex games*, Proceedings of the 21st Annual
Conference on Learning Theory (COLT 2008), 2008; written here with the comparator as an infimum over
the ball. -/
noncomputable def regret (D : ℝ) {T : ℕ} (A : Strategy E) (g : Fin T → E) : ℝ :=
  ∑ t, ⟪play A g t, g t⟫_ℝ - sInf ((fun u : E => ∑ t, ⟪u, g t⟫_ℝ) '' Metric.closedBall 0 D)

-- The comparator: the least value of `u ↦ ⟪u, v⟫` on the ball of radius `D ≥ 0`.
private theorem isLeast_inner_closedBall {D : ℝ} (hD : 0 ≤ D) (v : E) :
    IsLeast ((fun u : E => ⟪u, v⟫_ℝ) '' Metric.closedBall 0 D) (-(D * ‖v‖)) := by
  obtain ⟨⟨w, hw, hwv⟩, -⟩ :=
    MathlibExt.Probability.KernelMeanEmbedding.isGreatest_inner_closedBall (-v)
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  simp only [inner_neg_right, norm_neg] at hwv
  refine ⟨⟨D • w, ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hD]
    nlinarith [norm_nonneg w]
  · have hw' : ⟪w, v⟫_ℝ = -‖v‖ := by linarith
    simp only [real_inner_smul_left, hw']
    ring
  · rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have h1 : -(‖u‖ * ‖v‖) ≤ ⟪u, v⟫_ℝ := by
      have := abs_real_inner_le_norm u v
      linarith [neg_abs_le ⟪u, v⟫_ℝ]
    have h2 : ‖u‖ * ‖v‖ ≤ D * ‖v‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg v)
    simp only
    linarith

/-- **For a radius $D \ge 0$, the regret is the loss of the strategy plus $D$ times the norm of the
sum of the losses.** For a real inner product space $E$, a radius $D \ge 0$, a strategy and losses
$g_0, \dots, g_{T-1} \in E$, with $x_t$ the point played in round $t$, the regret against the best
fixed point of the closed ball of radius $D$ in hindsight is
$\sum_{t < T} \langle x_t, g_t \rangle + D \|g_0 + \dots + g_{T-1}\|$.

Source: in substance in J. Abernethy, P. L. Bartlett, A. Rakhlin and A. Tewari, *Optimal strategies
and minimax lower bounds for online convex games*, Proceedings of the 21st Annual Conference on
Learning Theory (COLT 2008), 2008, for the unit ball. -/
theorem regret_eq {D : ℝ} (hD : 0 ≤ D) {T : ℕ} (A : Strategy E) (g : Fin T → E) :
    regret D A g = ∑ t, ⟪play A g t, g t⟫_ℝ + D * ‖∑ t, g t‖ := by
  have himg : (fun u : E => ∑ t, ⟪u, g t⟫_ℝ) = fun u : E => ⟪u, ∑ t, g t⟫_ℝ := by
    funext u
    rw [inner_sum]
  rw [regret, himg, (isLeast_inner_closedBall hD _).csInf_eq]
  ring

/-- **Potential strategy on a ball.** For a real inner product space $E$, reals $D$ and $G$ and a
horizon $T \ge 0$, the strategy that plays in round $t$, after losses of sum $S_t$, the point
$x_t = -D S_t / \sqrt{\|S_t\|^2 + G^2 (T - t)}$; here $\sqrt{y} = 0$ for $y \le 0$ and a quotient by
$0$ is $0$.

Source: in substance the player of J. Abernethy, P. L. Bartlett, A. Rakhlin and A. Tewari, *Optimal
strategies and minimax lower bounds for online convex games*, Proceedings of the 21st Annual
Conference on Learning Theory (COLT 2008), 2008, for the unit ball; written here with the radius $D$
and the bound $G$. -/
noncomputable def potentialStrategy (D G : ℝ) (T : ℕ) : Strategy E := fun t h =>
  -(D / √(‖∑ i, h i‖ ^ 2 + G ^ 2 * ((T : ℝ) - t))) • ∑ i, h i

-- The points of the potential strategy lie in the ball of radius `D` in the rounds `t < T`.
private theorem norm_potentialStrategy_le {D : ℝ} (hD : 0 ≤ D) (G : ℝ) {T t : ℕ} (ht : t < T)
    (h : Fin t → E) : ‖(potentialStrategy D G T t h : E)‖ ≤ D := by
  set H := ∑ i, h i
  set c := ‖H‖ ^ 2 + G ^ 2 * ((T : ℝ) - t)
  have hTt : (0 : ℝ) ≤ (T : ℝ) - t := by
    have : (t : ℝ) < T := by exact_mod_cast ht
    linarith
  have hc : ‖H‖ ^ 2 ≤ c := by
    have : 0 ≤ G ^ 2 * ((T : ℝ) - t) := mul_nonneg (sq_nonneg G) hTt
    linarith
  have hH : ‖H‖ ≤ √c := Real.le_sqrt_of_sq_le hc
  change ‖-(D / √c) • H‖ ≤ D
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hD (Real.sqrt_nonneg c))]
  rcases (Real.sqrt_nonneg c).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, zero_mul]
    exact hD
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left hH hD

-- One round of the potential argument.
private theorem potential_step {D G c' : ℝ} (hD : 0 ≤ D) (hc' : 1 ≤ c')
    (H g : E) (hg : ‖g‖ ≤ G) :
    ⟪-(D / √(‖H‖ ^ 2 + G ^ 2 * c')) • H, g⟫_ℝ + D * √(‖H + g‖ ^ 2 + G ^ 2 * (c' - 1)) ≤
      D * √(‖H‖ ^ 2 + G ^ 2 * c') := by
  set c := ‖H‖ ^ 2 + G ^ 2 * c' with hc_def
  set u := ⟪H, g⟫_ℝ with hu
  have hgsq : ‖g‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hg 2
  have hexp : ‖H + g‖ ^ 2 = ‖H‖ ^ 2 + 2 * u + ‖g‖ ^ 2 := norm_add_sq_real H g
  have harg : ‖H + g‖ ^ 2 + G ^ 2 * (c' - 1) ≤ c + 2 * u := by
    rw [hexp]
    nlinarith
  have hinner : ⟪-(D / √c) • H, g⟫_ℝ = -(D / √c) * u := by
    rw [real_inner_smul_left]
  rw [hinner]
  rcases (Real.sqrt_nonneg c).eq_or_lt with h0 | hpos
  · -- `c = 0`: then `H = 0` and `G = 0`, so `g = 0`.
    have hc0 : c = 0 := by
      have := Real.sqrt_eq_zero'.1 h0.symm
      have hc0 : 0 ≤ c := by positivity
      linarith
    have hG0 : G ^ 2 * c' = 0 := by
      have h1 : 0 ≤ ‖H‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ G ^ 2 * c' := mul_nonneg (sq_nonneg G) (by linarith)
      linarith
    have hGsq : G ^ 2 = 0 := by
      rcases mul_eq_zero.1 hG0 with h | h
      · exact h
      · linarith
    have hH0 : ‖H‖ ^ 2 = 0 := by linarith
    have hargle : ‖H + g‖ ^ 2 + G ^ 2 * (c' - 1) ≤ 0 := by
      have : u = 0 := by
        have hH : H = 0 := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hH0
          exact norm_eq_zero.1 this
        rw [hu, hH, inner_zero_left]
      linarith
    have hsq0 : √(‖H + g‖ ^ 2 + G ^ 2 * (c' - 1)) = 0 := Real.sqrt_eq_zero'.2 hargle
    rw [hsq0, ← h0]
    simp
  · set s := √c with hs
    have hs2 : s ^ 2 = c := Real.sq_sqrt (by positivity)
    have hnonneg : 0 ≤ ‖H + g‖ ^ 2 + G ^ 2 * (c' - 1) := by
      have : 0 ≤ G ^ 2 * (c' - 1) := mul_nonneg (sq_nonneg G) (by linarith)
      positivity
    have hcu : 0 ≤ c + u := by nlinarith
    have hroot : √(‖H + g‖ ^ 2 + G ^ 2 * (c' - 1)) ≤ s + u / s := by
      rw [Real.sqrt_le_left]
      · have : s + u / s = (c + u) / s := by
          field_simp
          rw [hs2]
        rw [this, div_pow, hs2, le_div_iff₀ (by rw [← hs2]; positivity)]
        nlinarith [sq_nonneg u]
      · rw [show s + u / s = (c + u) / s by field_simp; rw [hs2]]
        exact div_nonneg hcu hpos.le
    have := mul_le_mul_of_nonneg_left hroot hD
    have e : -(D / s) * u + D * (s + u / s) = D * s := by
      field_simp
      ring
    linarith

omit [InnerProductSpace ℝ E] in
-- The losses extended by zero to all of `ℕ`.
private noncomputable def ext {T : ℕ} (g : Fin T → E) (k : ℕ) : E :=
  if hk : k < T then g ⟨k, hk⟩ else 0

-- The sum of the first `t` losses as a sum over `range t`.
omit [InnerProductSpace ℝ E] in
private theorem sum_prefix {T : ℕ} (g : Fin T → E) {t : ℕ} (ht : t ≤ T) :
    ∑ i : Fin t, g (Fin.castLE ht i) = ∑ k ∈ range t, ext g k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => ext g k) t]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ext, dite_eq_left (lt_of_lt_of_le i.isLt ht)]
  rfl

-- The regret bound of the potential strategy, for `G ≥ 0`.
private theorem regret_potential_le {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) {T : ℕ}
    (g : Fin T → E) (hg : ∀ t, ‖g t‖ ≤ G) :
    regret D (potentialStrategy D G T) g ≤ D * G * √T := by
  set P : ℕ → E := fun n => ∑ k ∈ range n, ext g k with hP
  set x : ℕ → E := fun k =>
    -(D / √(‖P k‖ ^ 2 + G ^ 2 * ((T : ℝ) - k))) • P k with hx
  have hext : ∀ k, ‖ext g k‖ ≤ G := by
    intro k
    unfold ext
    split_ifs
    · exact hg _
    · simpa using hG
  have hplay : ∀ t : Fin T, play (potentialStrategy D G T) g t = x t := by
    intro t
    simp only [play, potentialStrategy, hx, hP, sum_prefix g t.isLt.le]
  have hsum : ∑ t : Fin T, g t = P T := by
    change ∑ t : Fin T, g t = ∑ k ∈ range T, ext g k
    rw [← Fin.sum_univ_eq_sum_range (fun k => ext g k) T]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ext, dite_eq_left t.isLt]
  have hregret : regret D (potentialStrategy D G T) g =
      ∑ k ∈ range T, ⟪x k, ext g k⟫_ℝ + D * ‖P T‖ := by
    rw [regret_eq hD, hsum, ← Fin.sum_univ_eq_sum_range (fun k => ⟪x k, ext g k⟫_ℝ) T]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hplay t]
    simp only [ext, dite_eq_left t.isLt]
  have key : ∀ n ≤ T, ∑ k ∈ range n, ⟪x k, ext g k⟫_ℝ +
      D * √(‖P n‖ ^ 2 + G ^ 2 * ((T : ℝ) - n)) ≤ D * √(G ^ 2 * T) := by
    intro n
    induction n with
    | zero => intro _; simp [hP]
    | succ n ih =>
      intro hn
      have hnT : n < T := hn
      have hc' : (1 : ℝ) ≤ (T : ℝ) - n := by
        have : ((n + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast hn
        push_cast at this
        linarith
      have step := potential_step hD hc' (P n) (ext g n) (hext n)
      have hPn : P (n + 1) = P n + ext g n := by
        simp only [hP, sum_range_succ]
      have hcast : (T : ℝ) - ((n + 1 : ℕ) : ℝ) = ((T : ℝ) - n) - 1 := by
        push_cast
        ring
      rw [sum_range_succ, hPn, hcast]
      have := ih hnT.le
      simp only [hx] at step ⊢
      linarith
  have hT := key T le_rfl
  rw [sub_self, mul_zero, add_zero, Real.sqrt_sq (norm_nonneg _)] at hT
  rw [hregret]
  calc _ ≤ D * √(G ^ 2 * T) := hT
    _ = D * G * √T := by
      rw [Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG]
      ring

/-- **For a radius $D \ge 0$, the potential strategy stays in the ball and has regret at most
$D G \sqrt{T}$ against losses of norm at most $G$.** For a real inner product space $E$, a radius
$D \ge 0$, a real $G$ and a horizon $T \ge 0$, let $x_t = -D S_t / \sqrt{\|S_t\|^2 + G^2 (T - t)}$,
where $S_t$ is the sum of the losses before round $t$, $\sqrt{y} = 0$ for $y \le 0$ and a quotient
by $0$ is $0$. Then $\|x_t\| \le D$ in every round $t < T$ after every list of earlier losses, and
the regret of this strategy against the best fixed point of the closed ball of radius $D$ in
hindsight is at most $D G \sqrt{T}$ for every sequence of $T$ losses of norm at most $G$.

Source: in substance J. Abernethy, P. L. Bartlett, A. Rakhlin and A. Tewari, *Optimal strategies and
minimax lower bounds for online convex games*, Proceedings of the 21st Annual Conference on Learning
Theory (COLT 2008), 2008, for the unit ball and losses of norm at most $1$. -/
theorem regret_potentialStrategy_le {D : ℝ} (hD : 0 ≤ D) (G : ℝ) (T : ℕ) :
    (∀ t < T, ∀ h : Fin t → E, ‖(potentialStrategy D G T t h : E)‖ ≤ D) ∧
      ∀ g : Fin T → E, (∀ t, ‖g t‖ ≤ G) → regret D (potentialStrategy D G T) g ≤ D * G * √T := by
  refine ⟨fun t ht h => norm_potentialStrategy_le hD G ht h, fun g hg => ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [regret_eq hD]
    simp
  · exact regret_potential_le hD ((norm_nonneg _).trans (hg ⟨0, hT⟩)) g hg

/-! ### The adversary -/

-- A vector orthogonal to `w` in the plane of `e 0` and `e 1`.
private def perp (e : Fin 2 → E) (w : E) : E := ⟪w, e 1⟫_ℝ • e 0 - ⟪w, e 0⟫_ℝ • e 1

open Classical in
-- A unit vector orthogonal to `w`.
private noncomputable def unitPerp (e : Fin 2 → E) (w : E) : E :=
  if perp e w = 0 then e 0 else ‖perp e w‖⁻¹ • perp e w

-- `perp e w` is orthogonal to `w`.
private theorem inner_perp (e : Fin 2 → E) (w : E) : ⟪w, perp e w⟫_ℝ = 0 := by
  simp only [perp, inner_sub_right, real_inner_smul_right]
  ring

-- `unitPerp e w` is orthogonal to `w`.
private theorem inner_unitPerp {e : Fin 2 → E} (he : Orthonormal ℝ e) (w : E) :
    ⟪w, unitPerp e w⟫_ℝ = 0 := by
  unfold unitPerp
  split_ifs with h
  · have h1 : ⟪perp e w, e 1⟫_ℝ = -⟪w, e 0⟫_ℝ := by
      simp only [perp, inner_sub_left, real_inner_smul_left,
        he.2 (show (0 : Fin 2) ≠ 1 by decide), real_inner_self_eq_norm_sq, he.1 1]
      ring
    rw [h, inner_zero_left] at h1
    linarith
  · rw [real_inner_smul_right, inner_perp, mul_zero]

-- `unitPerp e w` is a unit vector.
private theorem norm_unitPerp {e : Fin 2 → E} (he : Orthonormal ℝ e) (w : E) :
    ‖unitPerp e w‖ = 1 := by
  unfold unitPerp
  split_ifs with h
  · exact he.1 0
  · exact norm_smul_inv_norm h

-- The adversary's loss: of norm `G`, orthogonal to `w`, with `⟪x, ·⟫ ≥ 0`.
private noncomputable def advLoss (e : Fin 2 → E) (G : ℝ) (w x : E) : E :=
  if 0 ≤ ⟪x, unitPerp e w⟫_ℝ then G • unitPerp e w else -(G • unitPerp e w)

-- The loss of the adversary has norm `G`.
private theorem norm_advLoss {e : Fin 2 → E} (he : Orthonormal ℝ e) {G : ℝ} (hG : 0 ≤ G)
    (w x : E) : ‖advLoss e G w x‖ = G := by
  unfold advLoss
  split_ifs <;> simp [norm_smul, norm_unitPerp he, Real.norm_of_nonneg hG]

-- The loss of the adversary is orthogonal to `w`.
private theorem inner_advLoss {e : Fin 2 → E} (he : Orthonormal ℝ e) (G : ℝ) (w x : E) :
    ⟪w, advLoss e G w x⟫_ℝ = 0 := by
  unfold advLoss
  split_ifs <;> simp [real_inner_smul_right, inner_unitPerp he]

-- The point played has a nonnegative inner product with the loss of the adversary.
private theorem inner_advLoss_nonneg (e : Fin 2 → E) {G : ℝ} (hG : 0 ≤ G) (w x : E) :
    0 ≤ ⟪x, advLoss e G w x⟫_ℝ := by
  unfold advLoss
  split_ifs with h
  · rw [real_inner_smul_right]
    exact mul_nonneg hG h
  · rw [inner_neg_right, real_inner_smul_right]
    push Not at h
    nlinarith

-- The losses of the adversary against the strategy `A`, round after round.
private noncomputable def advHist (e : Fin 2 → E) (G : ℝ) (A : Strategy E) :
    (k : ℕ) → (Fin k → E)
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (advHist e G A k)
      (advLoss e G (∑ i, advHist e G A k i) (A k (advHist e G A k)))

-- The history of length `T` extends the history of length `t ≤ T`.
private theorem advHist_castLE (e : Fin 2 → E) (G : ℝ) (A : Strategy E) :
    ∀ (T t : ℕ) (h : t ≤ T) (i : Fin t),
      advHist e G A T (Fin.castLE h i) = advHist e G A t i := by
  intro T
  induction T with
  | zero =>
    intro t h i
    obtain rfl : t = 0 := by omega
    exact i.elim0
  | succ T ih =>
    intro t h i
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have h' : t ≤ T := by omega
      have hc : Fin.castLE h i = Fin.castSucc (Fin.castLE h' i) := rfl
      rw [hc]
      simp only [advHist, Fin.snoc_castSucc]
      exact ih t h' i

-- The squared norm of the sum of the first `k` losses of the adversary is `k G²`.
private theorem norm_sum_advHist_sq {e : Fin 2 → E} (he : Orthonormal ℝ e) {G : ℝ}
    (hG : 0 ≤ G) (A : Strategy E) (k : ℕ) :
    ‖∑ i, advHist e G A k i‖ ^ 2 = k * G ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [advHist, Fin.sum_snoc]
    rw [norm_add_sq_real, ih, inner_advLoss he, norm_advLoss he hG]
    push_cast
    ring

/-- **In a space with two orthonormal vectors, every deterministic strategy has regret at least
$D G \sqrt{T}$ against some losses of norm $G$, for $D, G \ge 0$.** For a real inner product space
$E$ that contains two orthonormal vectors, reals $D, G \ge 0$, a deterministic strategy with points
anywhere in $E$ and a horizon $T \ge 0$, there are losses $g_0, \dots, g_{T-1}$ of norm $G$, chosen
for this strategy, such that $\langle x_t, g_t \rangle \ge 0$ in every round $t$, where $x_t$ is the
point played, $\|g_0 + \dots + g_{T-1}\| = G \sqrt{T}$, and the regret against the best fixed point
of the closed ball of radius $D$ in hindsight is at least $D G \sqrt{T}$.

Source: in substance, a lower bound of this order and constant for the unit ball, with losses
orthogonal to the sum of the earlier ones, is in J. Abernethy, P. L. Bartlett, A. Rakhlin and A.
Tewari, *Optimal strategies and minimax lower bounds for online convex games*, Proceedings of the
21st Annual Conference on Learning Theory (COLT 2008), 2008. Derived here: losses in the plane of
two orthonormal vectors, with the sign of each chosen against the point played, with the proof. -/
theorem exists_regret_ge {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) {e : Fin 2 → E}
    (he : Orthonormal ℝ e) (A : Strategy E) (T : ℕ) :
    ∃ g : Fin T → E, (∀ t, ‖g t‖ = G) ∧ (∀ t, 0 ≤ ⟪play A g t, g t⟫_ℝ) ∧
      ‖∑ t, g t‖ = G * √T ∧ D * G * √T ≤ regret D A g := by
  set g : Fin T → E := advHist e G A T with hg
  have hplay : ∀ t : Fin T, play A g t = A t (advHist e G A t) := by
    intro t
    simp only [play, hg]
    congr 1
    funext i
    exact advHist_castLE e G A T t t.isLt.le i
  have hgt : ∀ t : Fin T, g t =
      advLoss e G (∑ i, advHist e G A t i) (A t (advHist e G A t)) := by
    intro t
    have := advHist_castLE e G A T (t + 1) t.isLt (Fin.last t)
    have hc : Fin.castLE t.isLt (Fin.last (t : ℕ)) = t := Fin.ext rfl
    rw [hc] at this
    rw [hg, this]
    simp only [advHist, Fin.snoc_last]
  have hnorm : ‖∑ t, g t‖ = G * √T := by
    have h2 := norm_sum_advHist_sq he hG A T
    rw [← Real.sqrt_sq (norm_nonneg _), hg, h2, mul_comm, Real.sqrt_mul (sq_nonneg G),
      Real.sqrt_sq hG]
  have hin : ∀ t, 0 ≤ ⟪play A g t, g t⟫_ℝ := by
    intro t
    rw [hplay, hgt]
    exact inner_advLoss_nonneg e hG _ _
  refine ⟨g, fun t => by rw [hgt]; exact norm_advLoss he hG _ _, hin, hnorm, ?_⟩
  rw [regret_eq hD, hnorm]
  have : 0 ≤ ∑ t, ⟪play A g t, g t⟫_ℝ := Finset.sum_nonneg fun t _ => hin t
  nlinarith

/-- **In a space with two orthonormal vectors, the least regret that a deterministic strategy can
guarantee against losses of norm at most $G$ is $D G \sqrt{T}$, for $D, G \ge 0$.** For a real inner
product space $E$ that contains two orthonormal vectors, reals $D, G \ge 0$ and a horizon $T \ge 0$,
the least real $c$ such that some deterministic strategy has regret at most $c$, against the best
fixed point of the closed ball of radius $D$ in hindsight, for every sequence of $T$ losses of norm
at most $G$, is $D G \sqrt{T}$.

Source: in substance J. Abernethy, P. L. Bartlett, A. Rakhlin and A. Tewari, *Optimal strategies and
minimax lower bounds for online convex games*, Proceedings of the 21st Annual Conference on Learning
Theory (COLT 2008), 2008, for the unit ball and losses of norm at most $1$. -/
theorem isLeast_guaranteedRegret {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) {e : Fin 2 → E}
    (he : Orthonormal ℝ e) (T : ℕ) :
    IsLeast {c : ℝ | ∃ A : Strategy E, ∀ g : Fin T → E, (∀ t, ‖g t‖ ≤ G) →
      regret D A g ≤ c} (D * G * √T) := by
  refine ⟨⟨potentialStrategy D G T, (regret_potentialStrategy_le hD G T).2⟩, ?_⟩
  rintro c ⟨A, hA⟩
  obtain ⟨g, hgn, -, -, hge⟩ := exists_regret_ge hD hG he A T
  exact hge.trans (hA g fun t => (hgn t).le)

/-! ### One dimension, two rounds -/

/-- **Strategy minus the sum of the earlier losses, on the line.** The strategy on $\mathbb{R}$ that
plays in round $t$ the number $-(g_0 + \dots + g_{t-1})$; in two rounds it plays $x_0 = 0$ and
$x_1 = -g_0$.

Source: introduced here as notation. -/
def negSumStrategy : Strategy ℝ := fun _ h => -∑ i, h i

-- The regret of two rounds on the line.
private theorem regret_real_two (A : Strategy ℝ) (g : Fin 2 → ℝ) :
    regret 1 A g = A 0 Fin.elim0 * g 0 + A 1 (fun _ => g 0) * g 1 + |g 0 + g 1| := by
  rw [regret_eq zero_le_one, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : play A g 0 = A 0 Fin.elim0 := by
    simp only [play]
    congr 1
    funext i
    exact absurd i.isLt (by simp)
  have h1 : play A g 1 = A 1 (fun _ => g 0) := by
    simp only [play]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [h0, h1]
  simp only [RCLike.inner_apply', conj_trivial, one_mul, Real.norm_eq_abs]

-- The strategy `negSumStrategy` has regret at most `1` in two rounds.
private theorem regret_negSumStrategy_le (g : Fin 2 → ℝ) (hg : ∀ t, ‖g t‖ ≤ 1) :
    regret 1 negSumStrategy g ≤ 1 := by
  rw [regret_real_two]
  simp only [negSumStrategy, Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_mul,
    zero_add, Finset.univ_unique, Finset.sum_singleton]
  have h0 := hg 0
  have h1 := hg 1
  rw [Real.norm_eq_abs, abs_le] at h0 h1
  rcases le_total 0 (g 0 + g 1) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg (sub_nonneg.2 h0.2) (sub_nonneg.2 h1.2)]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (neg_le_iff_add_nonneg.1 h0.1) (neg_le_iff_add_nonneg.1 h1.1)]

/-- **On the line, with the ball $[-1, 1]$ and two losses in $[-1, 1]$, the least guaranteed regret
is $1 < \sqrt{2}$.** On $\mathbb{R}$, with the regret against the best fixed point of $[-1, 1]$ in
hindsight and two losses $g_0, g_1 \in [-1, 1]$: the strategy that plays $x_0 = 0$ and $x_1 = -g_0$
has regret at most $1$ against every such pair, the least real $c$ such that some deterministic
strategy has regret at most $c$ against every such pair is $1$, and $1 < \sqrt{2}$.

Source: in substance, for points in $[-1, 1]$ and losses $\pm 1$, the value $1$ corresponds, through
the prediction $p = (1 - x)/2$ of the bit $(1 + g)/2$, which halves the regret, to the value $1/2$
for two bits of predicting bits against the two constant forecasts of T. M. Cover, *Behavior of
sequential predictors of binary sequences*, Transactions of the Fourth Prague Conference on
Information Theory, Statistical Decision Functions, Random Processes (1965), published 1967. Derived
here: points anywhere on the line and losses in $[-1, 1]$, with the proof. -/
theorem isLeast_guaranteedRegret_real_two :
    (∀ g : Fin 2 → ℝ, (∀ t, ‖g t‖ ≤ 1) → regret 1 negSumStrategy g ≤ 1) ∧
      IsLeast {c : ℝ | ∃ A : Strategy ℝ, ∀ g : Fin 2 → ℝ, (∀ t, ‖g t‖ ≤ 1) →
        regret 1 A g ≤ c} 1 ∧ (1 : ℝ) < √2 := by
  refine ⟨regret_negSumStrategy_le, ⟨⟨negSumStrategy, regret_negSumStrategy_le⟩, ?_⟩, ?_⟩
  · rintro c ⟨A, hA⟩
    obtain ⟨s, hs, hxs⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 ≤ A 0 Fin.elim0 * s := by
      by_cases h : 0 ≤ A 0 Fin.elim0
      · exact ⟨1, by norm_num, by linarith⟩
      · push Not at h
        exact ⟨-1, by norm_num, by linarith⟩
    obtain ⟨r, hr, hxr⟩ : ∃ r : ℝ, |r| = 1 ∧ 1 ≤ A 1 (fun _ => s) * r + |s + r| := by
      by_cases h : -1 ≤ A 1 (fun _ => s) * s
      · refine ⟨s, hs, ?_⟩
        rw [← two_mul, abs_mul, hs]
        norm_num
        linarith
      · push Not at h
        refine ⟨-s, by rw [abs_neg, hs], ?_⟩
        rw [add_neg_cancel, abs_zero]
        linarith
    have hle := hA ![s, r] (by
      intro t
      fin_cases t <;> simp [hs, hr])
    rw [regret_real_two] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    linarith
  · rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### Randomized strategies -/

/-- **In a complete space with two orthonormal vectors, a randomized strategy has mean regret at
least $D G \sqrt{T}$ against some losses of norm $G$ that depend on its law only, for
$D, G \ge 0$.** For a complete real inner product space $E$ that contains two orthonormal vectors,
reals $D, G \ge 0$, a horizon $T \ge 0$, a probability measure $P$ on a measurable space $\Omega$
and a deterministic strategy $A_\omega$ for each $\omega \in \Omega$, such that the point played by
$A_\omega$ in every round after every list of earlier losses is an integrable function of $\omega$,
there are losses $g_0, \dots, g_{T-1}$ of norm $G$, which do not depend on $\omega$, such that the
mean over $P$ of the regret of $A_\omega$ against the best fixed point of the closed ball of radius
$D$ in hindsight is at least $D G \sqrt{T}$.

Source: derived here. -/
theorem exists_integral_regret_ge [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → Strategy E)
    (hA : ∀ t (h : Fin t → E), Integrable (fun ω => A ω t h) P)
    {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) {e : Fin 2 → E} (he : Orthonormal ℝ e) (T : ℕ) :
    ∃ g : Fin T → E, (∀ t, ‖g t‖ = G) ∧ D * G * √T ≤ ∫ ω, regret D (A ω) g ∂P := by
  set M : Strategy E := fun t h => ∫ ω, A ω t h ∂P with hM
  obtain ⟨g, hgn, -, -, hge⟩ := exists_regret_ge hD hG he M T
  refine ⟨g, hgn, hge.trans_eq ?_⟩
  have hint : ∀ t : Fin T, Integrable (fun ω => ⟪play (A ω) g t, g t⟫_ℝ) P :=
    fun t => (hA _ _).inner_const (g t)
  simp_rw [regret_eq hD]
  rw [integral_add (integrable_finsetSum _ fun t _ => hint t) (integrable_const _),
    integral_finsetSum _ fun t _ => hint t, integral_const, probReal_univ, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [play, hM]
  rw [real_inner_comm, ← integral_inner (hA _ _)]
  congr 1
  funext ω
  exact real_inner_comm _ _

end Cslib.MachineLearning.BallRegret
