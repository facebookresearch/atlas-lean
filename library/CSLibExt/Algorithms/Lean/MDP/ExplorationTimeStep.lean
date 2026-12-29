/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.LatentVariable.GaussianMixture

/-!
# Mean square distance from the mean path under fresh and held actions

A robot can choose a new action every tenth of a second or every millisecond. With a fresh draw from
the policy at each position, how far does it go from the path of its average behaviour? Let a policy
draw an action $a$ with probability $\pi(a \mid x)$ at the position $x$, each action giving a
velocity $f(x, a)$, and let $F(x) = \sum_a \pi(a \mid x) f(x, a)$ be the mean velocity. At step $k$
the conditional law of $a_k$ given the history through $X_k$ is $\pi(\cdot\mid X_k)$. The position
moves as $X_{k+1}=X_k+\delta f(X_k,a_k)$ and the mean path as $y_{k+1}=y_k+\delta F(y_k)$;
expectations are finite sums.

* **Bounds for fresh draws.** If $F$ is $L$-Lipschitz, the velocities deviate from
  $F$ by at most $s$ in mean square and the time step is $\delta \ge 0$, then after the time $T =
  k\delta$ the mean square distance between $X_k$ and $y_k$, from the same start, is at most $\delta
  T s^2 e^{2LT}$, and the probability that it is at least $d > 0$ is at most $\delta T s^2
  e^{2LT}/d^2$.
* **Only the holding time counts.** For position-independent velocities and probabilities, after $n$
  independent draws with each action held for $m$ steps, the mean square distance from the same
  start is $hTV$, where $h=m\delta$, $T=nh$ and $V$ is the velocity variance.

At fixed $T$, the bound for fresh draws from a common start is proportional to $\delta$. Nothing is
said about learning, about a limit process in continuous time, or about noise correlated in time
other than by holding.

## Statements

* `expectAfter_sq_le`: mean square and tail bounds for fresh draws.
* `expectAfter_sq_const`: only the holding time counts.

## Proof

After one step, the mean square distance is the square of the mean displacement plus $\delta^2$
times the mean square deviation of the velocities; the mean displacement grows the distance by at
most the factor $1 + \delta L$. Repeating this gives the bound with $(1 + \delta L)^{2j} \le
e^{2\delta L j}$, and Markov's inequality gives the probability. With velocities and probabilities
independent of position, the mean difference of the positions after one step is their initial
difference, and $m$ steps with a held action are one step of length $m\delta$.

## References

* C. Tallec, L. Blier and Y. Ollivier, *Making Deep Q-learning Methods Robust to Time
  Discretization*, ICML 2019 (not read; unverified)
* R. Munos, *Policy Gradient in Continuous Time*, Journal of Machine Learning Research 7, 2006 (not
  read; unverified)
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.ExplorationTimeStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Type*} [Fintype A]

/-- **The mean velocity of a randomized policy.** Let $E$ be a real inner product space and $A$ a
finite set of actions, and for each position $x \in E$ let $\pi(a \mid x)$ be real weights and $f(x,
a) \in E$ velocities. The mean velocity at $x$ is $F(x) = \sum_a \pi(a \mid x)\, f(x, a)$.

Source: The policy average of the velocities is used in R. Munos, *Policy Gradient in Continuous
Time*, Journal of Machine Learning Research 7, 2006 (not read; unverified). The finite weighted sum
is written here also for arbitrary real weights. -/
def meanVelocity (π : E → A → ℝ) (f : E → A → E) (x : E) : E := ∑ a, π x a • f x a

/-- **Weighted sum over action sequences for a position and a mean path after $k$ steps.** Let $E$
be a real inner product space and $A$ a finite set of actions, and for each position $x \in E$ let
$\pi(a \mid x)$ be real weights and $f(x, a) \in E$ velocities. With the mean velocity $F$, a real
time step $\delta$ and a function $\varphi : E \times E \to \mathbb{R}$, let $\mathcal{E}_0(x, y) =
\varphi(x, y)$ and $\mathcal{E}_{k+1}(x, y) = \sum_a \pi(a \mid x)\, \mathcal{E}_k(x + \delta f(x,
a),\, y + \delta F(y))$; for probability weights it is the expectation of $\varphi(X_k, y_k)$ when
the position moves with the velocity of an action drawn from $\pi(\cdot \mid X_j)$ at each step and
$y$ with the mean velocity.

Source: introduced here. -/
noncomputable def expectAfter (π : E → A → ℝ) (f : E → A → E) (δ : ℝ) (φ : E → E → ℝ) :
    ℕ → E → E → ℝ
  | 0, x, y => φ x y
  | k + 1, x, y =>
    ∑ a, π x a * expectAfter π f δ φ k (x + δ • f x a) (y + δ • meanVelocity π f y)

/-- **Weighted sum over decisions with each action held for $m$ steps.** Let $E$ be a real inner
product space and $A$ a finite set of actions, and for each position $x \in E$ let $\pi(a \mid x)$
be real weights and $f(x, a) \in E$ velocities. With the mean velocity $F$, a real time step
$\delta$, a natural number $m$ and a function $\varphi : E \times E \to \mathbb{R}$, let
$\mathcal{H}_0(x, y) = \varphi(x, y)$ and $\mathcal{H}_{n+1}(x, y) = \sum_a \pi(a \mid x)\,
\mathcal{H}_n(g_a^m(x), G^m(y))$, where $g_a(z) = z + \delta f(z, a)$, $G(z) = z + \delta F(z)$ and
$g^m$ is the $m$-th iterate, the identity for $m=0$. For probability weights, each decision draws an
action and holds it for $m$ steps.

Source: introduced here. -/
noncomputable def expectHeld (π : E → A → ℝ) (f : E → A → E) (δ : ℝ) (m : ℕ) (φ : E → E → ℝ) :
    ℕ → E → E → ℝ
  | 0, x, y => φ x y
  | n + 1, x, y =>
    ∑ a, π x a * expectHeld π f δ m φ n ((fun z ↦ z + δ • f z a)^[m] x)
      ((fun z ↦ z + δ • meanVelocity π f z)^[m] y)

/-! ### One step -/

-- The spread after one step: the square of the mean displacement plus `δ²` times the spread of
-- the velocities around their mean.
private theorem sum_mul_norm_step_sq (π : E → A → ℝ) (f : E → A → E) (hπ1 : ∀ x, ∑ a, π x a = 1)
    (δ : ℝ) (x y : E) :
    ∑ a, π x a * ‖x + δ • f x a - (y + δ • meanVelocity π f y)‖ ^ 2 =
      δ ^ 2 * ∑ a, π x a * ‖f x a - meanVelocity π f x‖ ^ 2 +
        ‖x - y + δ • (meanVelocity π f x - meanVelocity π f y)‖ ^ 2 := by
  have h := Cslib.MachineLearning.LatentVariable.GaussianMixture.sum_mul_norm_sub_sq univ (π x)
    (fun a ↦ x - y + δ • (f x a - meanVelocity π f y)) (by rw [hπ1]; norm_num) 0
  have hmean : ∑ a, π x a • (x - y + δ • (f x a - meanVelocity π f y)) =
      x - y + δ • (meanVelocity π f x - meanVelocity π f y) := by
    have e1 : ∀ a, π x a • (x - y + δ • (f x a - meanVelocity π f y)) =
        π x a • (x - y) + δ • (π x a • f x a) - π x a • (δ • meanVelocity π f y) := by
      intro a
      simp only [smul_add, smul_sub]
      rw [smul_comm (π x a) δ (f x a)]
      abel
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, ←
      Finset.smul_sum, hπ1, one_smul]
    unfold meanVelocity
    rw [smul_sub]
    abel
  have hpt : ∀ a, x - y + δ • (f x a - meanVelocity π f y) =
      x + δ • f x a - (y + δ • meanVelocity π f y) := fun a ↦ by
    rw [smul_sub]
    abel
  rw [hπ1 x, inv_one, one_smul, one_mul, hmean] at h
  simp only [sub_zero, hpt] at h
  rw [h]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have : x + δ • f x a - (y + δ • meanVelocity π f y) -
        (x - y + δ • (meanVelocity π f x - meanVelocity π f y)) =
        δ • (f x a - meanVelocity π f x) := by
      simp only [smul_sub]
      abel
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

/-! ### Order and scaling of the expectation -/

-- With nonnegative weights, the expectation is monotone in the function of the positions.
private theorem expectAfter_mono {π : E → A → ℝ} (f : E → A → E) (δ : ℝ)
    (hπ0 : ∀ x a, 0 ≤ π x a) {φ ψ : E → E → ℝ} (h : ∀ x y, φ x y ≤ ψ x y) :
    ∀ k x y, expectAfter π f δ φ k x y ≤ expectAfter π f δ ψ k x y := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x y
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ih _ _) (hπ0 x a)

-- The expectation of a multiple is the multiple of the expectation.
private theorem expectAfter_const_mul (π : E → A → ℝ) (f : E → A → E) (δ c : ℝ)
    (φ : E → E → ℝ) :
    ∀ k x y, expectAfter π f δ (fun x y ↦ c * φ x y) k x y = c * expectAfter π f δ φ k x y := by
  intro k
  induction k with
  | zero => intro x y; rfl
  | succ k ih =>
    intro x y
    simp only [expectAfter, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-! ### The theorems -/

/-- **If the mean velocity is $L$-Lipschitz and the mean square velocity deviation is at most $s^2$
everywhere, then after $k$ fresh policy draws at the current positions with step $\delta \ge 0$, the
mean square distance from the mean path with the same start is at most $\delta T s^2 e^{2LT}$, where
$T=k\delta$.** Let $E$ be a real inner product space, $A$ a finite set of actions, and for each
position $x \in E$ let $\pi(a \mid x)$ be nonnegative weights of sum $1$ and $f(x, a) \in E$
velocities, with mean velocity $F(x) = \sum_a \pi(a \mid x) f(x, a)$. With a time step $\delta \ge
0$, the position moves as $X_{k+1} = X_k + \delta f(X_k, a_k)$, the conditional law of $a_k$ given
the history through $X_k$ being $\pi(\cdot \mid X_k)$, and the path of the mean velocity as
$y_{k+1} = y_k + \delta F(y_k)$. The expectation after $k$ steps of a function $\varphi(X_k, y_k)$,
from $X_0 = x$ and $y_0 = y$, is the value $\mathcal{E}_k(x, y)$ of the recursion $\mathcal{E}_0(x,
y) = \varphi(x, y)$ and $$\mathcal{E}_{k+1}(x, y) = \sum_a \pi(a \mid x)\, \mathcal{E}_k\big(x +
\delta f(x, a),\ y + \delta F(y)\big).$$ Assume that $\|F(x) - F(x')\| \le L\|x - x'\|$ for all $x,
x'$, with $L \ge 0$, and that $\sum_a \pi(a \mid x) \|f(x, a) - F(x)\|^2 \le s^2$ for every $x$.
Then, for every $k$, with $T = k\delta$:

1. from any start $X_0 = x$ and $y_0 = y$, the mean square distance $\mathbb{E}\|X_k - y_k\|^2$ is
   at most $(1 + \delta L)^{2k} \|x - y\|^2 + \delta^2 s^2 \sum_{j<k} (1 + \delta L)^{2j}$;
2. from a common start $X_0 = y_0$, it is at most $\delta T s^2 e^{2LT}$;
3. from a common start, for every $d > 0$ the probability that $\|X_k - y_k\| \ge d$ is at most
   $\delta T s^2 e^{2LT}/d^2$.

Source: derived here. That exploration by actions drawn independently at each step fades as the time
step goes to $0$ is observed in C. Tallec, L. Blier and Y. Ollivier, *Making Deep Q-learning Methods
Robust to Time Discretization*, ICML 2019 (not read; unverified); control in continuous time by
policy gradient is the subject of R. Munos, *Policy Gradient in Continuous Time*, Journal of Machine
Learning Research 7, 2006 (not read; unverified). -/
theorem expectAfter_sq_le {π : E → A → ℝ} {f : E → A → E} (hπ0 : ∀ x a, 0 ≤ π x a)
    (hπ1 : ∀ x, ∑ a, π x a = 1) {L : ℝ≥0} (hF : LipschitzWith L (meanVelocity π f)) {s : ℝ}
    (hs : ∀ x, ∑ a, π x a * ‖f x a - meanVelocity π f x‖ ^ 2 ≤ s ^ 2) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ k x y, expectAfter π f δ (fun x y ↦ ‖x - y‖ ^ 2) k x y ≤
      (1 + δ * L) ^ (2 * k) * ‖x - y‖ ^ 2 +
        δ ^ 2 * s ^ 2 * ∑ j ∈ range k, (1 + δ * L) ^ (2 * j)) ∧
    (∀ k x, expectAfter π f δ (fun x y ↦ ‖x - y‖ ^ 2) k x x ≤
      δ * (k * δ) * s ^ 2 * Real.exp (2 * L * (k * δ))) ∧
    (∀ k x, ∀ d : ℝ, 0 < d →
      expectAfter π f δ (fun x y ↦ if d ≤ ‖x - y‖ then 1 else 0) k x x ≤
        δ * (k * δ) * s ^ 2 * Real.exp (2 * L * (k * δ)) / d ^ 2) := by
  set q : ℝ := 1 + δ * L with hq
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hq0 : 0 ≤ q := by positivity
  -- one step of the deviation
  have hstep : ∀ x y, ∑ a, π x a * ‖x + δ • f x a - (y + δ • meanVelocity π f y)‖ ^ 2 ≤
      δ ^ 2 * s ^ 2 + q ^ 2 * ‖x - y‖ ^ 2 := by
    intro x y
    rw [sum_mul_norm_step_sq π f hπ1 δ x y]
    have h1 : ‖x - y + δ • (meanVelocity π f x - meanVelocity π f y)‖ ≤ q * ‖x - y‖ := by
      have hlip : ‖meanVelocity π f x - meanVelocity π f y‖ ≤ L * ‖x - y‖ := by
        have := hF.dist_le_mul x y
        rwa [dist_eq_norm, dist_eq_norm] at this
      calc ‖x - y + δ • (meanVelocity π f x - meanVelocity π f y)‖
          ≤ ‖x - y‖ + δ * ‖meanVelocity π f x - meanVelocity π f y‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
        _ ≤ ‖x - y‖ + δ * (L * ‖x - y‖) := by gcongr
        _ = q * ‖x - y‖ := by rw [hq]; ring
    have h2 : ‖x - y + δ • (meanVelocity π f x - meanVelocity π f y)‖ ^ 2 ≤
        q ^ 2 * ‖x - y‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := mul_le_mul_of_nonneg_left (hs x) (sq_nonneg δ)
    linarith
  have hmain : ∀ k x y, expectAfter π f δ (fun x y ↦ ‖x - y‖ ^ 2) k x y ≤
      q ^ (2 * k) * ‖x - y‖ ^ 2 + δ ^ 2 * s ^ 2 * ∑ j ∈ range k, q ^ (2 * j) := by
    intro k
    induction k with
    | zero => intro x y; simp [expectAfter]
    | succ k ih =>
      intro x y
      simp only [expectAfter]
      calc ∑ a, π x a * expectAfter π f δ (fun x y ↦ ‖x - y‖ ^ 2) k (x + δ • f x a)
            (y + δ • meanVelocity π f y)
          ≤ ∑ a, π x a * (q ^ (2 * k) * ‖x + δ • f x a - (y + δ • meanVelocity π f y)‖ ^ 2 +
              δ ^ 2 * s ^ 2 * ∑ j ∈ range k, q ^ (2 * j)) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ih _ _) (hπ0 x a)
        _ = q ^ (2 * k) * ∑ a, π x a * ‖x + δ • f x a - (y + δ • meanVelocity π f y)‖ ^ 2 +
              δ ^ 2 * s ^ 2 * ∑ j ∈ range k, q ^ (2 * j) := by
            have hlin : ∀ (c C : ℝ) (X : A → ℝ),
                ∑ a, π x a * (c * X a + C) = c * ∑ a, π x a * X a + C := by
              intro c C X
              have h1 : ∑ a, π x a * (c * X a + C) =
                  c * ∑ a, π x a * X a + (∑ a, π x a) * C := by
                rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun a _ ↦ by ring
              rw [h1, hπ1 x, one_mul]
            exact hlin _ _ _
        _ ≤ q ^ (2 * k) * (δ ^ 2 * s ^ 2 + q ^ 2 * ‖x - y‖ ^ 2) +
              δ ^ 2 * s ^ 2 * ∑ j ∈ range k, q ^ (2 * j) := by
            gcongr
            exact hstep x y
        _ = q ^ (2 * (k + 1)) * ‖x - y‖ ^ 2 +
              δ ^ 2 * s ^ 2 * ∑ j ∈ range (k + 1), q ^ (2 * j) := by
            rw [sum_range_succ, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
            ring
  -- the bound by the elapsed time
  have htime : ∀ k x, expectAfter π f δ (fun x y ↦ ‖x - y‖ ^ 2) k x x ≤
      δ * (k * δ) * s ^ 2 * Real.exp (2 * L * (k * δ)) := by
    intro k x
    refine (hmain k x x).trans ?_
    rw [sub_self, norm_zero, zero_pow (by norm_num), mul_zero, zero_add]
    have hterm : ∀ j ∈ range k, q ^ (2 * j) ≤ Real.exp (2 * L * (k * δ)) := by
      intro j hj
      have hj' : (j : ℝ) ≤ k := by exact_mod_cast (mem_range.1 hj).le
      calc q ^ (2 * j) ≤ Real.exp (δ * L) ^ (2 * j) := by
            refine pow_le_pow_left₀ hq0 ?_ _
            rw [hq]
            linarith [Real.add_one_le_exp (δ * L)]
        _ = Real.exp (2 * j * (δ * L)) := by
            rw [← Real.exp_nat_mul]
            push_cast
            ring_nf
        _ ≤ Real.exp (2 * L * (k * δ)) := by
            apply Real.exp_le_exp.2
            have : 0 ≤ δ * L := by positivity
            nlinarith
    have hsum : ∑ j ∈ range k, q ^ (2 * j) ≤ k * Real.exp (2 * L * (k * δ)) := by
      have := Finset.sum_le_sum hterm
      rwa [sum_const, card_range, nsmul_eq_mul] at this
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ δ ^ 2 * s ^ 2)
    linarith
  refine ⟨hmain, htime, fun k x d hd ↦ ?_⟩
  have hpt : ∀ x y : E, (if d ≤ ‖x - y‖ then (1 : ℝ) else 0) ≤ (d ^ 2)⁻¹ * ‖x - y‖ ^ 2 := by
    intro x y
    split_ifs with h
    · rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hd.le h 2
    · positivity
  refine (expectAfter_mono f δ hπ0 hpt k x x).trans ?_
  rw [expectAfter_const_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (htime k x) (by positivity)

-- With a velocity that does not depend on the position, `m` steps of size `δ` are one step of
-- size `m δ`.
private theorem iterate_add_smul (w : E) (δ : ℝ) (m : ℕ) (x : E) :
    (fun z ↦ z + δ • w)^[m] x = x + ((m : ℝ) * δ) • w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, add_assoc, ← add_smul]
    push_cast
    ring_nf

-- With weights and velocities that do not depend on the position, holding each action for `m`
-- steps of size `δ` is taking steps of size `m δ`.
private theorem expectHeld_const (p : A → ℝ) (v : A → E) (δ : ℝ) (m : ℕ) (φ : E → E → ℝ) :
    ∀ n x y, expectHeld (fun _ ↦ p) (fun _ ↦ v) δ m φ n x y =
      expectAfter (fun _ ↦ p) (fun _ ↦ v) ((m : ℝ) * δ) φ n x y := by
  intro n
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    simp only [expectHeld, expectAfter, ih]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmean : ∀ z : E, meanVelocity (fun _ ↦ p) (fun _ ↦ v) z = ∑ b, p b • v b := fun _ ↦ rfl
    simp only [hmean]
    rw [iterate_add_smul (v a) δ m x, iterate_add_smul (∑ b, p b • v b) δ m y]

/-- **For position-independent velocities and probabilities, after $n$ independent draws with each
action held for time $h$, the mean square distance from the mean path with the same start is $hTV$,
where $T=nh$ and $V$ is the velocity variance.** Let $E$ be a real inner product space, $A$ a finite
set of actions, $p_a$ real weights of sum $1$ and $v_a \in E$ velocities, with mean $\bar v = \sum_a
p_a v_a$, and let $V = \sum_a p_a \|v_a - \bar v\|^2$, the variance of the velocity when the weights
are probabilities. Let $\delta$ be a real time step. For signed weights, expectations and mean
squares below denote only weighted sums, not probabilistic quantities. Each decision uses the same
weights; for probabilities the draws are independent. With an action drawn at every step, the
position moves as $X_{k+1} = X_k + \delta v_{a_k}$ and the mean path as $y_{k+1} = y_k + \delta \bar
v$; the expectation after $k$ steps of $\varphi(X_k, y_k)$, from $X_0 = x$ and $y_0 = y$, is given
by $\mathcal{E}_0(x, y) = \varphi(x, y)$ and $\mathcal{E}_{k+1}(x, y) = \sum_a p_a\,
\mathcal{E}_k(x + \delta v_a, y + \delta \bar v)$. At each decision sum over $a$ with weights $p_a$,
moving the position by $m\delta v_a$ and the mean path by $m\delta\bar v$. Iterate for $n$
decisions; $m=0$ gives no movement. Then:

1. after $k$ steps from $x$ and $y$, the mean square distance $\mathbb{E}\|X_k - y_k\|^2$ is
   $\|x - y\|^2 + \delta T V$, with $T = k\delta$;
2. after $n$ decisions, each action held for $m$ steps, it is $\|x - y\|^2 + h T V$, with
   $h = m\delta$ and $T = nm\delta$.

Source: For probabilities, item 1 is the variance formula for sums of independent increments. The
loss of exploration with fresh actions at small time steps is discussed in C. Tallec, L. Blier and
Y. Ollivier, *Making Deep Q-learning Methods Robust to Time Discretization*, ICML 2019 (not read;
unverified). Derived here: the signed-weight formulas for the two recursions, including held
actions. -/
theorem expectAfter_sq_const (p : A → ℝ) (hp1 : ∑ a, p a = 1) (v : A → E) (δ : ℝ) :
    (∀ k x y, expectAfter (fun _ ↦ p) (fun _ ↦ v) δ (fun x y ↦ ‖x - y‖ ^ 2) k x y =
      ‖x - y‖ ^ 2 + δ * (k * δ) * ∑ a, p a * ‖v a - ∑ b, p b • v b‖ ^ 2) ∧
    (∀ m n x y, expectHeld (fun _ ↦ p) (fun _ ↦ v) δ m (fun x y ↦ ‖x - y‖ ^ 2) n x y =
      ‖x - y‖ ^ 2 + (m * δ) * (n * m * δ) * ∑ a, p a * ‖v a - ∑ b, p b • v b‖ ^ 2) := by
  set V := ∑ a, p a * ‖v a - ∑ b, p b • v b‖ ^ 2 with hV
  have hexact : ∀ δ' : ℝ, ∀ k x y,
      expectAfter (fun _ ↦ p) (fun _ ↦ v) δ' (fun x y ↦ ‖x - y‖ ^ 2) k x y =
        ‖x - y‖ ^ 2 + δ' * (k * δ') * V := by
    intro δ' k
    induction k with
    | zero => intro x y; simp [expectAfter]
    | succ k ih =>
      intro x y
      simp only [expectAfter, ih]
      have hstep := sum_mul_norm_step_sq (fun _ ↦ p) (fun _ ↦ v) (fun _ ↦ hp1) δ' x y
      have hmean : ∀ z : E, meanVelocity (fun _ ↦ p) (fun _ ↦ v) z = ∑ b, p b • v b :=
        fun _ ↦ rfl
      simp only [hmean, sub_self, smul_zero, add_zero] at hstep
      have h1 : ∑ a, p a * (‖x + δ' • v a - (y + δ' • ∑ b, p b • v b)‖ ^ 2 +
          δ' * (k * δ') * V) = ∑ a, p a * ‖x + δ' • v a - (y + δ' • ∑ b, p b • v b)‖ ^ 2 +
          (∑ a, p a) * (δ' * (k * δ') * V) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      simp only [hmean]
      rw [h1, hstep, hp1, ← hV]
      push_cast
      ring
  refine ⟨hexact δ, fun m n x y ↦ ?_⟩
  rw [expectHeld_const, hexact]
  ring

end Cslib.Algorithms.Lean.MarkovDecision.ExplorationTimeStep
