/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FollowTheRegularizedLeader
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.Cauchy
import MathlibExt.Analysis.InnerProductSpace.ConvexProjection

/-!
# Online learning with one linear problem per round

Online gradient descent projects on the set of decisions in every round. For some sets a
projection is expensive while a linear problem is easy, for instance a shortest path or a planning
problem. Can one learn online with a single linear minimization per round?

**Setting.** $E$ is a real inner product space and $X \subseteq E$ is a complete convex set with
$\|x - y\| \le D$ for $x, y \in X$, with a linear oracle $v$: $v(c) \in X$ minimizes $\langle c,
\cdot \rangle$ over $X$. The losses are $\langle g_t, \cdot \rangle$ with $\|g_t\| \le G$. With
$F_t(x) = \eta \sum_{s < t} \langle g_s, x \rangle + \|x - x_0\|^2$ and a start $x_0 \in X$, online
Frank–Wolfe takes one step of Frank and Wolfe on $F_{t+1}$ per round: $x_{t+1} = (1 - \sigma) x_t +
\sigma v(c_t)$, with $c_t = \eta \sum_{s \le t} g_s + 2 (x_t - x_0)$, the gradient of $F_{t+1}$ at
$x_t$.

* `IsLinearOracle`: a map that minimizes every linear function over $X$.
* `objective`: the regularized cumulative loss $F_t$.
* `run`: the points of online Frank–Wolfe.
* `objective_run_le`: for $\eta \ge 0$, $0 \le \sigma \le 1$, $2 \eta G \le \sigma \sqrt{\sigma} D$
  and $\|g_t\| \le G$ for $t < T$, every point $x_t$ with $t \le T$ lies in $X$ and
  $F_t(x_t) \le F_t(u) + 2 \sigma D^2$ for $u \in X$.
* `regret_le`: under the same conditions with $\eta > 0$, the regret against every $u \in X$ is at
  most $D^2 / \eta + T G (D \sqrt{2 \sigma} + \eta G / 2)$.
* `regret_le_tuned`: for $\|g_t\| \le G$ with $t < T$, $\eta = D / (2 G T^{3/4})$ and
  $\sigma = 1 / \sqrt{T}$, the regret against every $u \in X$ is at most $4 G D T^{3/4}$.
* `regret_convex_le`: the same bound for convex losses with subgradients of norm at most $G$ at the
  points played.

**Reading.** Each round asks the oracle for one linear problem over $X$ and needs no projection, and
for losses of norm at most $G$, $\eta = D / (2 G T^{3/4})$ and $\sigma = 1 / \sqrt{T}$ the regret is
at most $4 G D T^{3/4}$. The oracle is exact here: approximate oracles and bandit feedback are not
treated.

## References

* E. Hazan and S. Kale, *Projection-free online learning*, Proceedings of the 29th International
  Conference on Machine Learning (ICML 2012).
* E. Hazan, *Introduction to Online Convex Optimization*, second edition, MIT Press (2022).
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineFrankWolfe

open Finset
open scoped InnerProductSpace
open Cslib.MachineLearning.FollowTheRegularizedLeader
open MathlibExt.Analysis.InnerProductSpace.ConvexProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A linear oracle of a set.** For a set $X$ of a real inner product space $E$, a map
$v : E \to E$ is a linear oracle of $X$ when, for every $c \in E$, $v(c) \in X$ and
$\langle c, v(c) \rangle \le \langle c, u \rangle$ for every $u \in X$: $v(c)$ minimizes the linear
function $\langle c, \cdot \rangle$ over $X$.

Source: the linear optimization oracle of E. Hazan and S. Kale, *Projection-free online learning*,
Proceedings of the 29th International Conference on Machine Learning (ICML 2012); written here as a
map on $E$. -/
def IsLinearOracle (X : Set E) (v : E → E) : Prop :=
  ∀ c, v c ∈ X ∧ ∀ u ∈ X, ⟪c, v c⟫_ℝ ≤ ⟪c, u⟫_ℝ

/-- **The regularized cumulative loss.** For a rate $\eta$, a start $x_0 \in E$, losses
$g_0, g_1, \dots \in E$ and a round $t$,
$$F_t(x) = \eta \sum_{s < t} \langle g_s, x \rangle + \|x - x_0\|^2,$$
the objective of follow the regularized leader with the regularizer $\|x - x_0\|^2$ and the linear
losses $\eta \langle g_s, \cdot \rangle$.

Source: the objective of the method of E. Hazan and S. Kale, *Projection-free online learning*,
Proceedings of the 29th International Conference on Machine Learning (ICML 2012); written here as
the cumulative objective of follow the regularized leader. -/
noncomputable def objective (η : ℝ) (x₀ : E) (g : ℕ → E) (t : ℕ) (x : E) : ℝ :=
  cumObj (fun y => ‖y - x₀‖ ^ 2) (fun s y => η * ⟪g s, y⟫_ℝ) t x

/-- **Online Frank–Wolfe.** For a map $v : E \to E$, rates $\eta$ and $\sigma$, a start $x_0$ and
losses $g_0, g_1, \dots$, the points are $x_0$ and
$x_{t+1} = (1 - \sigma) x_t + \sigma v(c_t)$, with $c_t = \eta \sum_{s \le t} g_s + 2 (x_t - x_0)$,
the gradient at $x_t$ of $\eta \sum_{s \le t} \langle g_s, \cdot \rangle + \|\cdot - x_0\|^2$.

Source: the online Frank–Wolfe method of E. Hazan and S. Kale, *Projection-free online learning*,
Proceedings of the 29th International Conference on Machine Learning (ICML 2012); written here with
a constant step $\sigma$. -/
noncomputable def run (v : E → E) (η σ : ℝ) (x₀ : E) (g : ℕ → E) : ℕ → E
  | 0 => x₀
  | t + 1 => (1 - σ) • run v η σ x₀ g t +
      σ • v (η • ∑ s ∈ range (t + 1), g s + (2 : ℝ) • (run v η σ x₀ g t - x₀))

/-! ### The objective -/

-- The objective as a linear term plus the squared distance to the start.
private theorem objective_eq (η : ℝ) (x₀ : E) (g : ℕ → E) (t : ℕ) (x : E) :
    objective η x₀ g t x = η * ⟪∑ s ∈ range t, g s, x⟫_ℝ + ‖x - x₀‖ ^ 2 := by
  simp only [objective, cumObj, sum_inner, mul_sum]
  ring

-- One more round adds one linear term.
private theorem objective_succ (η : ℝ) (x₀ : E) (g : ℕ → E) (t : ℕ) (x : E) :
    objective η x₀ g (t + 1) x = objective η x₀ g t x + η * ⟪g t, x⟫_ℝ := by
  simp only [objective, cumObj, sum_range_succ]
  ring

-- The objective is a quadratic with gradient `η S + 2 (x - x₀)`.
private theorem objective_add (η : ℝ) (x₀ : E) (g : ℕ → E) (t : ℕ) (x d : E) :
    objective η x₀ g t (x + d) = objective η x₀ g t x +
      ⟪η • ∑ s ∈ range t, g s + (2 : ℝ) • (x - x₀), d⟫_ℝ + ‖d‖ ^ 2 := by
  rw [objective_eq, objective_eq, show x + d - x₀ = (x - x₀) + d by abel, norm_add_sq_real,
    inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

-- On a complete convex set the objective has a minimizer, with quadratic growth around it.
private theorem exists_minimizer {X : Set E} (hX : Convex ℝ X) (hXc : IsComplete X) {x₀ : E}
    (hx₀ : x₀ ∈ X) (η : ℝ) (g : ℕ → E) (t : ℕ) :
    ∃ y ∈ X, ∀ u ∈ X, objective η x₀ g t y + ‖u - y‖ ^ 2 ≤ objective η x₀ g t u := by
  set z : E := x₀ - (η / 2) • ∑ s ∈ range t, g s
  have hne : X.Nonempty := ⟨x₀, hx₀⟩
  set y := convexProjection X z
  have hchar := convexProjection_variational hne hXc hX z
  refine ⟨y, convexProjection_mem hne hXc hX z, fun u hu => ?_⟩
  have h := objective_add η x₀ g t y (u - y)
  rw [add_sub_cancel] at h
  have hc : η • ∑ s ∈ range t, g s + (2 : ℝ) • (y - x₀) = (-2 : ℝ) • (z - y) := by
    simp only [z]
    module
  rw [hc, real_inner_smul_left] at h
  linarith [hchar u hu]

-- The run stays in the set.
private theorem run_mem {X : Set E} (hX : Convex ℝ X) {v : E → E} (hv : IsLinearOracle X v)
    {x₀ : E} (hx₀ : x₀ ∈ X) {η σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (g : ℕ → E) :
    ∀ t, run v η σ x₀ g t ∈ X := by
  intro t
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    exact hX ih (hv _).1 (by linarith) hσ0 (by ring)

/-! ### One round -/

-- The algebra of one round: the invariant passes from one round to the next.
private theorem round_algebra {h H a q r s D : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : s ^ 2 = 2)
    (hs0 : 0 ≤ s) (hD : 0 ≤ D) (hq0 : 0 ≤ q) (hq : 2 * q ≤ r ^ 2 * r * D)
    (hh : h ≤ 2 * r ^ 2 * D ^ 2) (ha : a ≤ s * r * D) (hH : H ≤ h + q * a + q ^ 2 / 4) :
    H ≤ (s * r * D + q / 2) ^ 2 ∧ (1 - r ^ 2) * H + r ^ 2 * r ^ 2 * D ^ 2 ≤ 2 * r ^ 2 * D ^ 2 := by
  have hs1 : s ≤ 3 / 2 := by nlinarith
  have hs2 : 1 ≤ s := by nlinarith
  have hqa : q * a ≤ q * (s * r * D) := mul_le_mul_of_nonneg_left ha hq0
  have hH1 : H ≤ (s * r * D + q / 2) ^ 2 := by
    have e : (s * r * D + q / 2) ^ 2 = 2 * r ^ 2 * D ^ 2 + q * (s * r * D) + q ^ 2 / 4 := by
      have : (s * r * D + q / 2) ^ 2 = s ^ 2 * r ^ 2 * D ^ 2 + q * (s * r * D) + q ^ 2 / 4 := by
        ring
      rw [this, hs]
    rw [e]
    linarith
  refine ⟨hH1, ?_⟩
  have hqb : q / 2 ≤ r ^ 2 * r * D / 4 := by linarith
  have hsrD : 0 ≤ s * r * D := by positivity
  have hH2 : H ≤ (s * r * D + r ^ 2 * r * D / 4) ^ 2 :=
    hH1.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hp0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hp1 : r ^ 2 ≤ 1 := by nlinarith
  have e : (s * r * D + r ^ 2 * r * D / 4) ^ 2 =
      r ^ 2 * D ^ 2 * (2 + s * r ^ 2 / 2 + r ^ 2 * r ^ 2 / 16) := by
    have : (s * r * D + r ^ 2 * r * D / 4) ^ 2 =
        r ^ 2 * D ^ 2 * (s ^ 2 + s * r ^ 2 / 2 + r ^ 2 * r ^ 2 / 16) := by ring
    rw [this, hs]
  rw [e] at hH2
  have hm := mul_le_mul_of_nonneg_left hH2 (sub_nonneg.2 hp1)
  have hpoly : (1 - r ^ 2) * (2 + s * r ^ 2 / 2 + r ^ 2 * r ^ 2 / 16) + r ^ 2 ≤ 2 := by
    have e2 : (1 - r ^ 2) * (2 + s * r ^ 2 / 2 + r ^ 2 * r ^ 2 / 16) + r ^ 2 - 2 =
        -(r ^ 2 * (1 - s / 2)) - r ^ 2 * r ^ 2 * (s / 2 - 1 / 16) - r ^ 2 * r ^ 2 * r ^ 2 / 16 := by
      ring
    have t1 : 0 ≤ r ^ 2 * (1 - s / 2) := mul_nonneg hp0 (by linarith)
    have t2 : 0 ≤ r ^ 2 * r ^ 2 * (s / 2 - 1 / 16) := mul_nonneg (by positivity) (by linarith)
    have t3 : 0 ≤ r ^ 2 * r ^ 2 * r ^ 2 / 16 := by positivity
    linarith
  have hk : 0 ≤ r ^ 2 * D ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hpoly hk
  nlinarith

-- One round: the gap to the minimum stays at most `2 σ D²`, and the point played is close to
-- the next minimizer.
private theorem round_step {X : Set E} {D : ℝ} (hD : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {v : E → E} (hv : IsLinearOracle X v) {x₀ : E} {η σ G : ℝ} (hη : 0 ≤ η) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hηG : 2 * η * G ≤ σ * √σ * D) {g : ℕ → E} {t : ℕ} (hgt : ‖g t‖ ≤ G)
    {x y₀ y₁ : E} (hx : x ∈ X) (hy₁ : y₁ ∈ X)
    (hm₀ : ∀ u ∈ X, objective η x₀ g t y₀ + ‖u - y₀‖ ^ 2 ≤ objective η x₀ g t u)
    (hm₁ : ∀ u ∈ X, objective η x₀ g (t + 1) y₁ + ‖u - y₁‖ ^ 2 ≤ objective η x₀ g (t + 1) u)
    (hgap : objective η x₀ g t x ≤ objective η x₀ g t y₀ + 2 * σ * D ^ 2) :
    objective η x₀ g (t + 1)
        ((1 - σ) • x + σ • v (η • ∑ s ∈ range (t + 1), g s + (2 : ℝ) • (x - x₀))) ≤
      objective η x₀ g (t + 1) y₁ + 2 * σ * D ^ 2 ∧
    ‖x - y₁‖ ≤ D * √(2 * σ) + η * G / 2 := by
  have hsucc := objective_succ η x₀ g t
  have hadd := objective_add η x₀ g (t + 1)
  obtain ⟨c, hc⟩ : ∃ c, c = η • ∑ s ∈ range (t + 1), g s + (2 : ℝ) • (x - x₀) := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨F₀, hF₀⟩ : ∃ F, objective η x₀ g t = F := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, objective η x₀ g (t + 1) = F := ⟨_, rfl⟩
  rw [hF₀] at hm₀ hgap hsucc
  rw [hF₁] at hm₁ hsucc hadd ⊢
  have hw : v c ∈ X := (hv c).1
  have hG : 0 ≤ G := (norm_nonneg _).trans hgt
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x hx x hx)
  have hr0 : 0 ≤ √σ := Real.sqrt_nonneg σ
  have hr2 : √σ ^ 2 = σ := Real.sq_sqrt hσ0
  have hr1 : √σ ≤ 1 := by nlinarith
  have hs0 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
  have hs2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2σ : √(2 * σ) = √2 * √σ := Real.sqrt_mul (by norm_num) σ
  -- the gap at round t and the distances to the minimizers
  have ha2 : ‖x - y₀‖ ^ 2 ≤ F₀ x - F₀ y₀ := by linarith [hm₀ x hx]
  have hh : F₀ x - F₀ y₀ ≤ 2 * √σ ^ 2 * D ^ 2 := by rw [hr2]; linarith
  have hδ : F₀ y₀ + ‖y₁ - y₀‖ ^ 2 ≤ F₀ y₁ := hm₀ y₁ hy₁
  have hxy : ‖x - y₁‖ ≤ ‖x - y₀‖ + ‖y₁ - y₀‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x y₀ y₁
    rwa [norm_sub_rev y₀ y₁] at this
  have hinner : ⟪g t, x - y₁⟫_ℝ ≤ G * (‖x - y₀‖ + ‖y₁ - y₀‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul hgt hxy (norm_nonneg _) hG)
  -- the gap at round t + 1 before the step
  have hH : F₁ x - F₁ y₁ ≤ (F₀ x - F₀ y₀) + η * G * ‖x - y₀‖ + (η * G) ^ 2 / 4 := by
    have e3 : ⟪g t, x - y₁⟫_ℝ = ⟪g t, x⟫_ℝ - ⟪g t, y₁⟫_ℝ := inner_sub_right _ _ _
    have hi := mul_le_mul_of_nonneg_left hinner hη
    have hsq : η * G * ‖y₁ - y₀‖ - ‖y₁ - y₀‖ ^ 2 ≤ (η * G) ^ 2 / 4 := by
      nlinarith [sq_nonneg (‖y₁ - y₀‖ - η * G / 2)]
    rw [hsucc x, hsucc y₁]
    have : η * ⟪g t, x - y₁⟫_ℝ ≤
        η * G * ‖x - y₀‖ + η * G * ‖y₁ - y₀‖ := by
      calc η * ⟪g t, x - y₁⟫_ℝ ≤ η * (G * (‖x - y₀‖ + ‖y₁ - y₀‖)) := hi
        _ = _ := by ring
    rw [e3] at this
    linarith
  have ha : ‖x - y₀‖ ≤ √2 * √σ * D := by
    have h1 : ‖x - y₀‖ ^ 2 ≤ (√2 * √σ * D) ^ 2 := by
      rw [mul_pow, mul_pow, hs2]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have hq : 2 * (η * G) ≤ √σ ^ 2 * √σ * D := by rw [hr2]; linarith
  obtain ⟨hH1, hfin⟩ := round_algebra hr0 hr1 hs2 hs0 hD0 (mul_nonneg hη hG) hq hh ha hH
  rw [hr2] at hfin
  refine ⟨?_, ?_⟩
  · -- the step of Frank and Wolfe
    have hstep : (1 - σ) • x + σ • v c = x + σ • (v c - x) := by module
    rw [hstep, hadd x (σ • (v c - x))]
    have eo := hadd x (y₁ - x)
    rw [add_sub_cancel] at eo
    rw [← hc] at eo ⊢
    have horacle : ⟪c, v c⟫_ℝ ≤ ⟪c, y₁⟫_ℝ := (hv c).2 y₁ hy₁
    have hcy : ⟪c, y₁ - x⟫_ℝ ≤ F₁ y₁ - F₁ x := by
      have := sq_nonneg ‖y₁ - x‖
      linarith
    have hcw : ⟪c, σ • (v c - x)⟫_ℝ ≤ σ * (F₁ y₁ - F₁ x) := by
      rw [real_inner_smul_right, inner_sub_right]
      rw [inner_sub_right] at hcy
      exact mul_le_mul_of_nonneg_left (by linarith) hσ0
    have hwx : ‖σ • (v c - x)‖ ^ 2 ≤ σ ^ 2 * D ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hD (v c) hw x hx) 2) (sq_nonneg σ)
    nlinarith
  · have h1 : ‖x - y₁‖ ^ 2 ≤ (√2 * √σ * D + η * G / 2) ^ 2 := by
      have := hm₁ x hx
      linarith
    have h2 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    rw [h2σ]
    linarith

/-- **For a complete convex set $X$ of diameter at most $D$ with a linear oracle, a start
$x_0 \in X$, rates $\eta \ge 0$ and $0 \le \sigma \le 1$ with $2 \eta G \le \sigma \sqrt{\sigma} D$,
and losses of norm at most $G$ in the rounds $t < T$, every point $x_t$ of online Frank–Wolfe with
$t \le T$ lies in $X$ and has $F_t(x_t) \le F_t(u) + 2 \sigma D^2$ for every $u \in X$.**

Let $E$ be a real inner product space, $X \subseteq E$ a convex set with $\|x - y\| \le D$ for
$x, y \in X$, $v$ a linear oracle of $X$ ($v(c) \in X$ and $\langle c, v(c) \rangle \le
\langle c, u \rangle$ for every $u \in X$), $x_0 \in X$ a start and $g_0, g_1, \dots \in E$ the
losses. With $F_t(x) = \eta \sum_{s < t} \langle g_s, x \rangle + \|x - x_0\|^2$, online
Frank–Wolfe plays $x_0$ and then $x_{t+1} = (1 - \sigma) x_t + \sigma v(c_t)$, with
$c_t = \eta \sum_{s \le t} g_s + 2 (x_t - x_0)$.

Let $X$ be complete, $\eta \ge 0$, $0 \le \sigma \le 1$, $2 \eta G \le \sigma \sqrt{\sigma} D$ and
$\|g_t\| \le G$ for every $t < T$. Then for every $t \le T$, $x_t \in X$ and
$F_t(x_t) \le F_t(u) + 2 \sigma D^2$ for every $u \in X$.

Source: the method is that of E. Hazan and S. Kale, *Projection-free online learning*, Proceedings
of the 29th International Conference on Machine Learning (ICML 2012); for decreasing steps
$\sigma_t$, a bound of $F_t(x_t) - \min_X F_t$ by a constant times $\sigma_t D^2$ is, in substance,
the key step of the analysis of online conditional gradient in E. Hazan, *Introduction to Online
Convex Optimization*, second edition, MIT Press (2022). Derived here: the invariant for a constant
step $\sigma$ with $2 \eta G \le \sigma \sqrt{\sigma} D$, with its proof. -/
theorem objective_run_le {X : Set E} (hX : Convex ℝ X) (hXc : IsComplete X) {D : ℝ}
    (hD : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D) {v : E → E} (hv : IsLinearOracle X v) {x₀ : E}
    (hx₀ : x₀ ∈ X) {η σ G : ℝ} (hη : 0 ≤ η) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hηG : 2 * η * G ≤ σ * √σ * D) {g : ℕ → E} {T : ℕ} (hg : ∀ t < T, ‖g t‖ ≤ G) :
    ∀ t ≤ T, run v η σ x₀ g t ∈ X ∧ ∀ u ∈ X,
      objective η x₀ g t (run v η σ x₀ g t) ≤ objective η x₀ g t u + 2 * σ * D ^ 2 := by
  have hrun := run_mem hX hv hx₀ hσ0 hσ1 (η := η) g
  choose xs hxsX hxs using fun t => exists_minimizer hX hXc hx₀ η g t
  have key : ∀ t ≤ T, objective η x₀ g t (run v η σ x₀ g t) ≤
      objective η x₀ g t (xs t) + 2 * σ * D ^ 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : objective η x₀ g 0 (run v η σ x₀ g 0) = 0 := by
        simp [objective, cumObj, run]
      rw [h0, objective_eq]
      simp only [range_zero, sum_empty, inner_zero_left, mul_zero, zero_add]
      positivity
    | succ t ih =>
      intro ht
      exact (round_step hD hv hη hσ0 hσ1 hηG (hg t (by omega)) (hrun t) (hxsX (t + 1))
        (hxs t) (hxs (t + 1)) (ih (by omega))).1
  refine fun t ht => ⟨hrun t, fun u hu => ?_⟩
  have h1 := hxs t u hu
  have h2 := key t ht
  nlinarith [sq_nonneg ‖u - xs t‖]

/-- **For a complete convex set $X$ of diameter at most $D$ with a linear oracle, a start
$x_0 \in X$, rates $\eta > 0$ and $0 \le \sigma \le 1$ with $2 \eta G \le \sigma \sqrt{\sigma} D$,
and losses of norm at most $G$ in the rounds $t < T$, the regret of online Frank–Wolfe after $T$
rounds against every $u \in X$ is at most $D^2 / \eta + T G (D \sqrt{2 \sigma} + \eta G / 2)$.**

Let $E$ be a real inner product space, $X \subseteq E$ a convex set with $\|x - y\| \le D$ for
$x, y \in X$, $v$ a linear oracle of $X$ ($v(c) \in X$ and $\langle c, v(c) \rangle \le
\langle c, u \rangle$ for every $u \in X$), $x_0 \in X$ a start and $g_0, g_1, \dots \in E$ the
losses. With $F_t(x) = \eta \sum_{s < t} \langle g_s, x \rangle + \|x - x_0\|^2$, online
Frank–Wolfe plays $x_0$ and then $x_{t+1} = (1 - \sigma) x_t + \sigma v(c_t)$, with
$c_t = \eta \sum_{s \le t} g_s + 2 (x_t - x_0)$.

Let $X$ be complete, $\eta > 0$, $0 \le \sigma \le 1$, $2 \eta G \le \sigma \sqrt{\sigma} D$ and
$\|g_t\| \le G$ for every $t < T$. Then for every $u \in X$,
$$\sum_{t < T} \langle g_t, x_t - u \rangle \le \frac{D^2}{\eta} +
T G \Bigl(D \sqrt{2 \sigma} + \frac{\eta G}{2}\Bigr).$$

Source: the method is that of E. Hazan and S. Kale, *Projection-free online learning*, Proceedings
of the 29th International Conference on Machine Learning (ICML 2012); the split of the regret
through the minimizers of $F_t$, with the second part bounded by the be-the-leader lemma, is, in
substance, that of the analysis of online conditional gradient in E. Hazan, *Introduction to Online
Convex Optimization*, second edition, MIT Press (2022). Derived here: this bound for a constant step
$\sigma$, with its constants, with its proof. -/
theorem regret_le {X : Set E} (hX : Convex ℝ X) (hXc : IsComplete X) {D : ℝ}
    (hD : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D) {v : E → E} (hv : IsLinearOracle X v) {x₀ : E}
    (hx₀ : x₀ ∈ X) {η σ G : ℝ} (hη : 0 < η) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hηG : 2 * η * G ≤ σ * √σ * D) {g : ℕ → E} {T : ℕ} (hg : ∀ t < T, ‖g t‖ ≤ G)
    {u : E} (hu : u ∈ X) :
    ∑ t ∈ range T, ⟪g t, run v η σ x₀ g t - u⟫_ℝ ≤
      D ^ 2 / η + T * G * (D * √(2 * σ) + η * G / 2) := by
  have hrun := run_mem hX hv hx₀ hσ0 hσ1 (η := η) g
  choose xs hxsX hxs using fun t => exists_minimizer hX hXc hx₀ η g t
  have h1 := objective_run_le hX hXc hD hv hx₀ hη.le hσ0 hσ1 hηG hg
  -- the points played are close to the next minimizers
  have hdist : ∀ t ∈ range T, ⟪g t, run v η σ x₀ g t - xs (t + 1)⟫_ℝ ≤
      G * (D * √(2 * σ) + η * G / 2) := by
    intro t ht
    have ht' := mem_range.1 ht
    have hgap := (h1 t ht'.le).2 (xs t) (hxsX t)
    have hd := (round_step hD hv hη.le hσ0 hσ1 hηG (hg t ht') (hrun t) (hxsX (t + 1))
      (hxs t) (hxs (t + 1)) hgap).2
    have hG : 0 ≤ G := (norm_nonneg _).trans (hg t ht')
    exact (real_inner_le_norm _ _).trans (mul_le_mul (hg t ht') hd (norm_nonneg _) hG)
  -- be the leader for the minimizers
  have hftrl : IsFTRLRun X (fun y => ‖y - x₀‖ ^ 2) (fun s y => η * ⟪g s, y⟫_ℝ) xs :=
    fun t => ⟨hxsX t, isMinOn_iff.2 fun u hu => by
      have := hxs t u hu
      change objective η x₀ g t (xs t) ≤ objective η x₀ g t u
      nlinarith [sq_nonneg ‖u - xs t‖]⟩
  have hbtl := be_the_leader hftrl hu T
  rw [sum_sub_distrib, sum_sub_distrib] at hbtl
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x₀ hx₀ x₀ hx₀)
  have huD : ‖u - x₀‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD u hu x₀ hx₀) 2
  have hlead : η * ∑ t ∈ range T, ⟪g t, xs (t + 1) - u⟫_ℝ ≤ D ^ 2 := by
    have e : η * ∑ t ∈ range T, ⟪g t, xs (t + 1) - u⟫_ℝ =
        ∑ t ∈ range T, η * ⟪g t, xs (t + 1)⟫_ℝ - ∑ t ∈ range T, η * ⟪g t, u⟫_ℝ := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by rw [inner_sub_right]; ring
    rw [e]
    nlinarith [sq_nonneg ‖xs 0 - x₀‖]
  have hlead' : ∑ t ∈ range T, ⟪g t, xs (t + 1) - u⟫_ℝ ≤ D ^ 2 / η := by
    rw [le_div_iff₀ hη]
    linarith
  have hsplit : ∑ t ∈ range T, ⟪g t, run v η σ x₀ g t - u⟫_ℝ =
      ∑ t ∈ range T, ⟪g t, run v η σ x₀ g t - xs (t + 1)⟫_ℝ +
        ∑ t ∈ range T, ⟪g t, xs (t + 1) - u⟫_ℝ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [← inner_add_right]; congr 1; abel
  have hsum := sum_le_sum hdist
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  rw [hsplit]
  linarith

/-- **For a complete convex set $X$ of diameter at most $D$ with a linear oracle, a start
$x_0 \in X$ and losses of norm at most $G$ in the rounds $t < T$, online Frank–Wolfe with
$\eta = D / (2 G T^{3/4})$ and $\sigma = 1 / \sqrt{T}$ has regret at most $4 G D T^{3/4}$ after
$T$ rounds against every $u \in X$.**

Let $E$ be a real inner product space, $X \subseteq E$ a convex set with $\|x - y\| \le D$ for
$x, y \in X$, $v$ a linear oracle of $X$ ($v(c) \in X$ and $\langle c, v(c) \rangle \le
\langle c, u \rangle$ for every $u \in X$), $x_0 \in X$ a start and $g_0, g_1, \dots \in E$ the
losses. With $F_t(x) = \eta \sum_{s < t} \langle g_s, x \rangle + \|x - x_0\|^2$, online
Frank–Wolfe plays $x_0$ and then $x_{t+1} = (1 - \sigma) x_t + \sigma v(c_t)$, with
$c_t = \eta \sum_{s \le t} g_s + 2 (x_t - x_0)$.

Let $X$ be complete, $\|g_t\| \le G$ for every $t < T$, $\eta = D / (2 G T^{3/4})$ and
$\sigma = 1 / \sqrt{T}$, with $a / 0 = 0$. Then for every $u \in X$,
$\sum_{t < T} \langle g_t, x_t - u \rangle \le 4 G D T^{3/4}$.

Source: in substance, the regret of order $T^{3/4}$ of online Frank–Wolfe is a result of E. Hazan
and S. Kale, *Projection-free online learning*, Proceedings of the 29th International Conference on
Machine Learning (ICML 2012); the method is treated with the constant $8$ in E. Hazan, *Introduction
to Online Convex Optimization*, second edition, MIT Press (2022). Derived here: the constant $4$,
with its proof. -/
theorem regret_le_tuned {X : Set E} (hX : Convex ℝ X) (hXc : IsComplete X) {D : ℝ}
    (hD : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D) {v : E → E} (hv : IsLinearOracle X v) {x₀ : E}
    (hx₀ : x₀ ∈ X) {G : ℝ} {g : ℕ → E} {T : ℕ} (hg : ∀ t < T, ‖g t‖ ≤ G) {u : E} (hu : u ∈ X) :
    ∑ t ∈ range T, ⟪g t, run v (D / (2 * G * (T : ℝ) ^ (3 / 4 : ℝ))) (1 / √T) x₀ g t - u⟫_ℝ ≤
      4 * G * D * (T : ℝ) ^ (3 / 4 : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x₀ hx₀ x₀ hx₀)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hg 0 hT)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  -- r = T ^ (1 / 4)
  set r := (T : ℝ) ^ (1 / 4 : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hT1 (by norm_num)
  have hr0 : 0 < r := by linarith
  have hr3 : (T : ℝ) ^ (3 / 4 : ℝ) = r ^ 3 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr4 : (T : ℝ) = r ^ 4 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsq : √(T : ℝ) = r ^ 2 := by
    rw [hr4, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hσ : 1 / √(T : ℝ) = 1 / r ^ 2 := by rw [hsq]
  have hσ0 : 0 ≤ 1 / r ^ 2 := by positivity
  have hσ1 : 1 / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hsσ : √(1 / r ^ 2) = 1 / r := by
    rw [show 1 / r ^ 2 = (1 / r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hσ, hr3]
  rcases hG0.eq_or_lt with hG | hG
  · -- no loss
    have hz : ∀ t ∈ range T, ⟪g t, run v (D / (2 * G * r ^ 3)) (1 / r ^ 2) x₀ g t - u⟫_ℝ = 0 := by
      intro t ht
      have := norm_le_zero_iff.1 ((hg t (mem_range.1 ht)).trans_eq hG.symm)
      rw [this, inner_zero_left]
    rw [sum_eq_zero hz, ← hG]
    simp
  rcases hD0.eq_or_lt with hD' | hD'
  · -- a single point
    have hrun := run_mem hX hv hx₀ hσ0 hσ1 (η := D / (2 * G * r ^ 3)) g
    have hz : ∀ t ∈ range T, ⟪g t, run v (D / (2 * G * r ^ 3)) (1 / r ^ 2) x₀ g t - u⟫_ℝ = 0 := by
      intro t _
      have := norm_le_zero_iff.1 ((hD _ (hrun t) u hu).trans_eq hD'.symm)
      rw [this, inner_zero_right]
    rw [sum_eq_zero hz, ← hD']
    simp
  have hη : 0 < D / (2 * G * r ^ 3) := by positivity
  have hηG : 2 * (D / (2 * G * r ^ 3)) * G ≤ 1 / r ^ 2 * √(1 / r ^ 2) * D := by
    rw [hsσ]
    apply le_of_eq
    field_simp
  have h := regret_le hX hXc hD hv hx₀ hη hσ0 hσ1 hηG hg hu
  refine h.trans ?_
  have h2 : √(2 * (1 / r ^ 2)) = √2 / r := by
    rw [Real.sqrt_mul (by norm_num), hsσ]
    ring
  rw [h2, hr4]
  have hs : √(2 : ℝ) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs0 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
  have e : D ^ 2 / (D / (2 * G * r ^ 3)) + r ^ 4 * G * (D * (√2 / r) +
      D / (2 * G * r ^ 3) * G / 2) = G * D * (2 * r ^ 3 + √2 * r ^ 3 + r / 4) := by
    field_simp
    ring
  rw [e]
  have hrr : r ≤ r ^ 3 := by nlinarith
  have hGD : 0 < G * D := mul_pos hG hD'
  nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ r ^ 3)]

/-- **For a complete convex set $X$ of diameter at most $D$ with a linear oracle, a start
$x_0 \in X$, and losses $f_t$ with subgradients $g_t$ of norm at most $G$ at the points $x_t$ of
online Frank–Wolfe with $\eta = D / (2 G T^{3/4})$ and $\sigma = 1 / \sqrt{T}$, in the rounds
$t < T$, the regret $\sum_{t < T} (f_t(x_t) - f_t(u))$ is at most $4 G D T^{3/4}$ for every
$u \in X$.**

Let $E$ be a real inner product space, $X \subseteq E$ a convex set with $\|x - y\| \le D$ for
$x, y \in X$, $v$ a linear oracle of $X$ ($v(c) \in X$ and $\langle c, v(c) \rangle \le
\langle c, u \rangle$ for every $u \in X$), $x_0 \in X$ a start and $g_0, g_1, \dots \in E$ the
losses. With $F_t(x) = \eta \sum_{s < t} \langle g_s, x \rangle + \|x - x_0\|^2$, online
Frank–Wolfe plays $x_0$ and then $x_{t+1} = (1 - \sigma) x_t + \sigma v(c_t)$, with
$c_t = \eta \sum_{s \le t} g_s + 2 (x_t - x_0)$.

Let $X$ be complete, $\eta = D / (2 G T^{3/4})$ and $\sigma = 1 / \sqrt{T}$, with $a / 0 = 0$, and
for every $t < T$ let $\|g_t\| \le G$ and $f_t(x_t) + \langle g_t, u - x_t \rangle \le f_t(u)$ for
every $u \in X$. Then for every $u \in X$, $\sum_{t < T} (f_t(x_t) - f_t(u)) \le 4 G D T^{3/4}$.

Source: in substance, the regret of order $T^{3/4}$ of online Frank–Wolfe for convex losses is a
result of E. Hazan and S. Kale, *Projection-free online learning*, Proceedings of the 29th
International Conference on Machine Learning (ICML 2012); the method is treated with the constant
$8$ in E. Hazan, *Introduction to Online Convex Optimization*, second edition, MIT Press (2022).
Derived here: the constant $4$, with its proof. -/
theorem regret_convex_le {X : Set E} (hX : Convex ℝ X) (hXc : IsComplete X) {D : ℝ}
    (hD : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D) {v : E → E} (hv : IsLinearOracle X v) {x₀ : E}
    (hx₀ : x₀ ∈ X) {G : ℝ} {g : ℕ → E} {f : ℕ → E → ℝ} {T : ℕ} (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hf : ∀ t < T, ∀ u ∈ X,
      f t (run v (D / (2 * G * (T : ℝ) ^ (3 / 4 : ℝ))) (1 / √T) x₀ g t) +
        ⟪g t, u - run v (D / (2 * G * (T : ℝ) ^ (3 / 4 : ℝ))) (1 / √T) x₀ g t⟫_ℝ ≤ f t u)
    {u : E} (hu : u ∈ X) :
    ∑ t ∈ range T, (f t (run v (D / (2 * G * (T : ℝ) ^ (3 / 4 : ℝ))) (1 / √T) x₀ g t) - f t u) ≤
      4 * G * D * (T : ℝ) ^ (3 / 4 : ℝ) := by
  refine (sum_le_sum fun t ht => ?_).trans (regret_le_tuned hX hXc hD hv hx₀ hg hu)
  have h := hf t (mem_range.1 ht) u hu
  rw [inner_sub_right] at h
  rw [inner_sub_right]
  linarith

end Cslib.MachineLearning.OnlineFrankWolfe
