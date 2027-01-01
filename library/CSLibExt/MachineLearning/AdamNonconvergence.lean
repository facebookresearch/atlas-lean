/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.AdaGrad
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adam without momentum can settle on the worst point of a convex problem

On the interval $[-1, 1]$ the losses are $f_t(x) = g_t x$ for the rounds $t = 0, 1, 2, \dots$,
with $g_t = C$ when $t$ is a multiple of $3$ and $g_t = -1$ otherwise. Over each full period of
three rounds the loss at $x$ is $(C - 2)x$, so for $C > 2$ the point $-1$ is the best and the
point $1$ the worst on $[-1, 1]$. Does Adam without momentum find the best point?

* `grad`: the gradient $g_t$ of round $t$.
* `clip`: clipping to $[-1, 1]$.
* `adamState`, `adamIter`: Adam without momentum ($\beta_1 = 0$), without bias correction and with
  $\varepsilon = 0$, projected on $[-1, 1]$, with a sequence of steps $a_t$.
* `regret`: the regret against a fixed point.
* `loss_of_full_periods`: the loss of $m$ full periods is $m(C - 2)u$ at $u$.
* `adam_settles_on_worst_point`: for $C \ge 2$, $\beta_2 \ge 0$ and $\beta_2 (C^2 + 3) < 3$ the
  points tend to $1$ and the average regret against $-1$ tends to $2(C - 2)/3$, for every start and
  every steps $a_t \to 0$ with divergent sum whose consecutive ratios tend to $1$.
* `adam_with_inverse_sqrt_steps`: the same for the steps $\alpha/\sqrt{t + 1}$ and for the steps
  $\alpha\sqrt{1 - \beta_2^{t+1}}/\sqrt{t + 1}$ of Adam with bias correction.
* `adagrad_norm_regret_le`: AdaGrad-Norm with step scale $\sqrt 2$ and $\varepsilon = 0$, started
  in $[-1, 1]$, has regret at most $2\sqrt 2 \max(|C|, 1)\sqrt T$ on the same losses.

**Reading.** For $C > 2$, Adam without momentum with $0 \le \beta_2 < 3/(C^2 + 3)$ and steps
$\alpha/\sqrt{t + 1}$, with or without bias correction, converges to the point where the loss of
full periods is largest, and its average regret tends to $2(C - 2)/3 > 0$, while
AdaGrad-Norm with step scale $\sqrt 2$, started in $[-1, 1]$, has regret at most of order
$\sqrt T$ on the same losses. The comparison is between these two choices of steps on these
losses. Values $\beta_2 \ge 3/(C^2 + 3)$ are not covered; since $3/(C^2 + 3) \le 3/7$ for
$C \ge 2$, none above $3/7$ is covered, in particular none near $1$.



## References

* S. J. Reddi, S. Kale and S. Kumar, *On the convergence of Adam and beyond*, International
  Conference on Learning Representations (ICLR), 2018.
* D. P. Kingma and J. Ba, *Adam: a method for stochastic optimization*, International Conference
  on Learning Representations (ICLR), 2015.
* M. Zinkevich, *Online convex programming and generalized infinitesimal gradient ascent*,
  Proceedings of the Twentieth International Conference on Machine Learning (ICML), 2003.
* F. Orabona, *A Modern Introduction to Online Learning*, lecture notes, arXiv:1912.13213, 2019.
* R. Ward, X. Wu and L. Bottou, *AdaGrad stepsizes: sharp convergence over nonconvex landscapes*,
  Journal of Machine Learning Research 21 (2020).
-/

@[expose] public section

open Finset Filter Topology Set

namespace Cslib.MachineLearning.AdamNonconvergence

/-- **Gradient of round $t$ in the example.** For a real $C$ and $t \in \mathbb N$,
$g_t = C$ if $t$ is a multiple of $3$ and $g_t = -1$ otherwise; it stands for the gradient of the
loss $x \mapsto g_t x$ of round $t$.

Source: the example of S. J. Reddi, S. Kale and S. Kumar, *On the convergence of Adam and beyond*,
International Conference on Learning Representations (ICLR), 2018; written here with rounds
counted from $0$. -/
def grad (C : ℝ) (t : ℕ) : ℝ := if t % 3 = 0 then C else -1

/-- **Clipping to $[-1, 1]$.** For a real $y$, $\mathrm{clip}(y) = \max(-1, \min(1, y))$.

Source: introduced here as notation. -/
def clip (y : ℝ) : ℝ := max (-1) (min 1 y)

/-- **Adam without momentum, without bias correction and with $\varepsilon = 0$, projected on
$[-1, 1]$, on the losses of the example.** For reals $C$, $\beta_2$, $x_0$, $v_0$ and steps
$a_t$, set $v_{-1} = v_0$ and, for $t \ge 0$, with $g_t$ the gradient of round $t$,
$$v_t = \beta_2 v_{t-1} + (1 - \beta_2) g_t^2, \qquad
x_{t+1} = \mathrm{clip}\bigl(x_t - a_t\, g_t / \sqrt{v_t}\bigr),$$
where $\sqrt v = 0$ for $v \le 0$ and a division by $0$ gives $0$. The value at $t$ is the pair
$(x_t, v_{t-1})$.

Source: the algorithm Adam of D. P. Kingma and J. Ba, *Adam: a method for stochastic
optimization*, International Conference on Learning Representations (ICLR), 2015, with
first-moment parameter $\beta_1 = 0$, without its bias correction and with $\varepsilon = 0$,
projected on the interval as in S. J. Reddi, S. Kale and S. Kumar, *On the convergence of Adam and
beyond*, ICLR 2018; written here with a general sequence of steps. -/
noncomputable def adamState (C β₂ x₀ v₀ : ℝ) (a : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, v₀)
  | t + 1 =>
    let p := adamState C β₂ x₀ v₀ a t
    let v := β₂ * p.2 + (1 - β₂) * grad C t ^ 2
    (clip (p.1 - a t * (grad C t / √v)), v)

/-- **Point played by Adam without momentum in round $t$.** The first component $x_t$ of the
state of Adam without momentum, without bias correction and with $\varepsilon = 0$.

Source: introduced here as notation. -/
noncomputable def adamIter (C β₂ x₀ v₀ : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  (adamState C β₂ x₀ v₀ a t).1

/-- **Regret against a point.** For a real $C$, points $x_t$, a point $u$ and $T \in \mathbb N$,
$\sum_{t < T} g_t (x_t - u)$, the total loss of the points $x_t$ minus that of the fixed point
$u$ for the losses $x \mapsto g_t x$ of the example.

Source: the regret of online convex optimization of M. Zinkevich, *Online convex programming and
generalized infinitesimal gradient ascent*, Proceedings of the Twentieth International
Conference on Machine Learning (ICML), 2003; written here for the losses of the example. -/
def regret (C : ℝ) (x : ℕ → ℝ) (u : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, grad C t * (x t - u)

/-! ### Gradients -/

-- The gradient at a multiple of 3.
private lemma grad_three_mul (C : ℝ) (k : ℕ) : grad C (3 * k) = C := by
  unfold grad; split_ifs with h
  · rfl
  · omega

-- The gradient one round after a multiple of 3.
private lemma grad_three_mul_add_one (C : ℝ) (k : ℕ) : grad C (3 * k + 1) = -1 := by
  unfold grad; split_ifs with h
  · omega
  · rfl

-- The gradient two rounds after a multiple of 3.
private lemma grad_three_mul_add_two (C : ℝ) (k : ℕ) : grad C (3 * k + 2) = -1 := by
  unfold grad; split_ifs with h
  · omega
  · rfl

-- Three consecutive gradients add up to C - 2.
private lemma grad_add_grad_add_grad (C : ℝ) (t : ℕ) :
    grad C t + grad C (t + 1) + grad C (t + 2) = C - 2 := by
  unfold grad
  split_ifs <;> first | ring1 | (exfalso; omega)

-- The sum of the gradients over the first 3m + j rounds.
private lemma sum_grad_three_mul_add (C : ℝ) (m j : ℕ) :
    ∑ t ∈ range (3 * m + j), grad C t = m * (C - 2) + ∑ t ∈ range j, grad C t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h3 := grad_add_grad_add_grad C (3 * m + j)
    rw [show 3 * (m + 1) + j = 3 * m + j + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, show 3 * m + j + 1 + 1 = 3 * m + j + 2 by ring]
    push_cast
    linarith

-- The absolute gradient is at most C.
private lemma abs_grad_le {C : ℝ} (hC : 1 ≤ C) (t : ℕ) : |grad C t| ≤ C := by
  unfold grad; split_ifs
  · rw [abs_of_nonneg (by linarith)]
  · norm_num; exact hC

-- The squared gradient is at most C².
private lemma sq_grad_le {C : ℝ} (hC : 1 ≤ C) (t : ℕ) : grad C t ^ 2 ≤ C ^ 2 := by
  have h := abs_grad_le hC t
  have h0 := abs_nonneg (grad C t)
  rw [← sq_abs]; nlinarith

/-! ### Clipping -/

-- Clipping does not go below the minimum of 1 and its argument.
private lemma min_le_clip (y : ℝ) : min 1 y ≤ clip y := le_max_right _ _

-- Clipping lands in the interval.
private lemma clip_mem (y : ℝ) : clip y ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

-- Clipping does not increase the distance to a point of the interval.
private lemma abs_clip_sub_le (y : ℝ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |clip y - z| ≤ |y - z| := by
  obtain ⟨hz1, hz2⟩ := hz
  unfold clip
  rcases le_total y 1 with h1 | h1 <;> rcases le_total (-1) y with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2]
  · rw [min_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left h1, max_eq_right (by norm_num), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · linarith

-- Three clipped moves: one down by at most D A, two up by at least U₁ A and U₂ A.
private lemma clip_chain {x0 x1 x2 x3 d e1 e2 A D U1 U2 : ℝ} (hA : 0 ≤ A) (hU1 : 0 ≤ U1)
    (hU2 : 0 ≤ U2) (h1 : min 1 (x0 - d) ≤ x1) (h2 : min 1 (x1 + e1) ≤ x2)
    (h3 : min 1 (x2 + e2) ≤ x3) (hd : d ≤ D * A) (he1 : U1 * A ≤ e1) (he2 : U2 * A ≤ e2) :
    min 1 (x0 - D * A) ≤ x1 ∧ min 1 (x0 - D * A) ≤ x2 ∧
      min 1 (x0 + U1 * A + U2 * A - D * A) ≤ x3 := by
  have k1 : 0 ≤ U1 * A := mul_nonneg hU1 hA
  have k2 : 0 ≤ U2 * A := mul_nonneg hU2 hA
  simp only [min_le_iff] at h1 h2 h3 ⊢
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    refine ⟨?_, ?_, ?_⟩ <;> first | (left; linarith) | (right; linarith)

/-! ### The recursion -/

-- One step of the points.
private lemma adamIter_succ (C β₂ x₀ v₀ : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    adamIter C β₂ x₀ v₀ a (t + 1) = clip (adamIter C β₂ x₀ v₀ a t -
      a t * (grad C t / √((adamState C β₂ x₀ v₀ a (t + 1)).2))) := rfl

-- One step of the second moments.
private lemma secondMoment_succ (C β₂ x₀ v₀ : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    (adamState C β₂ x₀ v₀ a (t + 1)).2 =
      β₂ * (adamState C β₂ x₀ v₀ a t).2 + (1 - β₂) * grad C t ^ 2 := rfl

-- The second moments lie in [-β₂ᵗ|v₀|, C² + β₂ᵗ|v₀|].
private lemma secondMoment_bounds {C β₂ : ℝ} (hC : 1 ≤ C) (hb0 : 0 ≤ β₂) (hb1 : β₂ ≤ 1)
    (x₀ v₀ : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    -(β₂ ^ t * |v₀|) ≤ (adamState C β₂ x₀ v₀ a t).2 ∧
      (adamState C β₂ x₀ v₀ a t).2 ≤ C ^ 2 + β₂ ^ t * |v₀| := by
  induction t with
  | zero =>
    change -(β₂ ^ 0 * |v₀|) ≤ v₀ ∧ v₀ ≤ C ^ 2 + β₂ ^ 0 * |v₀|
    simp only [pow_zero, one_mul]
    exact ⟨neg_abs_le v₀, by nlinarith [le_abs_self v₀, sq_nonneg C]⟩
  | succ t ih =>
    rw [secondMoment_succ, pow_succ]
    obtain ⟨h1, h2⟩ := ih
    have hg0 := sq_nonneg (grad C t)
    have hg := sq_grad_le hC t
    have k1 := mul_le_mul_of_nonneg_left h1 hb0
    have k2 := mul_le_mul_of_nonneg_left h2 hb0
    have k3 : 0 ≤ (1 - β₂) * grad C t ^ 2 := mul_nonneg (by linarith) hg0
    have k4 : (1 - β₂) * grad C t ^ 2 ≤ (1 - β₂) * C ^ 2 :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    constructor <;> nlinarith

/-! ### One period -/

-- The moves of one period, when the second moment at its start lies in [-w, C² + w].
private lemma period_bounds {C β₂ x₀ v₀ w : ℝ} {a : ℕ → ℝ} (hC : 1 ≤ C) (hb0 : 0 ≤ β₂)
    (hb1 : β₂ < 1) {k : ℕ} (hw0 : 0 ≤ w) (hw : w < (1 - β₂) * C ^ 2)
    (hV0 : -w ≤ (adamState C β₂ x₀ v₀ a (3 * k)).2)
    (hV1 : (adamState C β₂ x₀ v₀ a (3 * k)).2 ≤ C ^ 2 + w)
    (ha0 : 0 < a (3 * k)) (ha1 : 0 ≤ a (3 * k + 1)) (ha2 : 0 ≤ a (3 * k + 2)) :
    min 1 (adamIter C β₂ x₀ v₀ a (3 * k) - C / √((1 - β₂) * C ^ 2 - w) * a (3 * k)) ≤
        adamIter C β₂ x₀ v₀ a (3 * k + 1) ∧
      min 1 (adamIter C β₂ x₀ v₀ a (3 * k) - C / √((1 - β₂) * C ^ 2 - w) * a (3 * k)) ≤
        adamIter C β₂ x₀ v₀ a (3 * k + 2) ∧
      min 1 (adamIter C β₂ x₀ v₀ a (3 * k) +
          a (3 * k + 1) / a (3 * k) / √(β₂ * C ^ 2 + 1 - β₂ + w) * a (3 * k) +
          a (3 * k + 2) / a (3 * k) / √(β₂ * C ^ 2 + 1 - β₂ + w) * a (3 * k) -
          C / √((1 - β₂) * C ^ 2 - w) * a (3 * k)) ≤
        adamIter C β₂ x₀ v₀ a (3 * k + 3) := by
  set V0 := (adamState C β₂ x₀ v₀ a (3 * k)).2 with hV0d
  set V1 := (adamState C β₂ x₀ v₀ a (3 * k + 1)).2 with hV1d
  set V2 := (adamState C β₂ x₀ v₀ a (3 * k + 2)).2 with hV2d
  set V3 := (adamState C β₂ x₀ v₀ a (3 * k + 3)).2 with hV3d
  set B := β₂ * C ^ 2 + 1 - β₂ with hB
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hB1 : 1 ≤ B := by nlinarith
  have e1 : V1 = β₂ * V0 + (1 - β₂) * C ^ 2 := by
    rw [hV1d, secondMoment_succ, grad_three_mul]
  have e2 : V2 = β₂ * V1 + (1 - β₂) := by
    rw [hV2d, show 3 * k + 2 = 3 * k + 1 + 1 by ring, secondMoment_succ,
      grad_three_mul_add_one]
    ring
  have e3 : V3 = β₂ * V2 + (1 - β₂) := by
    rw [hV3d, show 3 * k + 3 = 3 * k + 2 + 1 by ring, secondMoment_succ,
      grad_three_mul_add_two]
    ring
  have m1 := mul_le_mul_of_nonneg_left hV0 hb0
  have m2 := mul_le_mul_of_nonneg_left hV1 hb0
  have m0 : β₂ * w ≤ w := mul_le_of_le_one_left hw0 hb1.le
  have v1lo : (1 - β₂) * C ^ 2 - w ≤ V1 := by rw [e1]; nlinarith
  have v1hi : V1 ≤ C ^ 2 + w := by rw [e1]; nlinarith
  have m4 := mul_le_mul_of_nonneg_left v1hi hb0
  have m5 : 0 ≤ β₂ * V1 := mul_nonneg hb0 (by linarith)
  have v2hi : V2 ≤ B + w := by rw [e2, hB]; nlinarith
  have v2lo : 1 - β₂ ≤ V2 := by rw [e2]; linarith
  have m6 := mul_le_mul_of_nonneg_left v2hi hb0
  have m7 : 0 ≤ β₂ * V2 := mul_nonneg hb0 (by linarith)
  have v3hi : V3 ≤ B + w := by
    rw [e3]
    have : (1 - β₂) * 1 ≤ (1 - β₂) * (B + w) := mul_le_mul_of_nonneg_left (by linarith)
      (by linarith)
    nlinarith
  have v3lo : 1 - β₂ ≤ V3 := by rw [e3]; linarith
  have hpos1 : 0 < (1 - β₂) * C ^ 2 - w := by linarith
  have s1p : 0 < √((1 - β₂) * C ^ 2 - w) := Real.sqrt_pos.2 hpos1
  have sBp : 0 < √(B + w) := Real.sqrt_pos.2 (by linarith)
  have hV1p : 0 < √V1 := Real.sqrt_pos.2 (by linarith)
  -- the step down
  have d1 : a (3 * k) * (grad C (3 * k) / √V1) ≤
      C / √((1 - β₂) * C ^ 2 - w) * a (3 * k) := by
    rw [grad_three_mul, mul_comm (C / _)]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    exact div_le_div_of_nonneg_left (by linarith) s1p (Real.sqrt_le_sqrt v1lo)
  -- the steps up
  have u1 : a (3 * k + 1) / a (3 * k) / √(B + w) * a (3 * k) ≤
      -(a (3 * k + 1) * (grad C (3 * k + 1) / √V2)) := by
    rw [grad_three_mul_add_one, neg_div, mul_neg, neg_neg, ← mul_div_assoc, mul_one,
      div_div, mul_comm (a (3 * k)), ← div_div, div_mul_cancel₀ _ ha0.ne']
    have hV2p : 0 < √V2 := Real.sqrt_pos.2 (by linarith)
    exact div_le_div_of_nonneg_left ha1 hV2p (Real.sqrt_le_sqrt v2hi)
  have u2 : a (3 * k + 2) / a (3 * k) / √(B + w) * a (3 * k) ≤
      -(a (3 * k + 2) * (grad C (3 * k + 2) / √V3)) := by
    rw [grad_three_mul_add_two, neg_div, mul_neg, neg_neg, ← mul_div_assoc, mul_one,
      div_div, mul_comm (a (3 * k)), ← div_div, div_mul_cancel₀ _ ha0.ne']
    have hV3p : 0 < √V3 := Real.sqrt_pos.2 (by linarith)
    exact div_le_div_of_nonneg_left ha2 hV3p (Real.sqrt_le_sqrt v3hi)
  have x1 := adamIter_succ C β₂ x₀ v₀ a (3 * k)
  have x2 := adamIter_succ C β₂ x₀ v₀ a (3 * k + 1)
  have x3 := adamIter_succ C β₂ x₀ v₀ a (3 * k + 2)
  rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring] at x2
  rw [show 3 * k + 2 + 1 = 3 * k + 3 by ring] at x3
  refine clip_chain ha0.le (div_nonneg (div_nonneg ha1 ha0.le) sBp.le)
    (div_nonneg (div_nonneg ha2 ha0.le) sBp.le) ?_ ?_ ?_ d1 u1 u2
  · rw [x1]; exact min_le_clip _
  · rw [x2, ← sub_neg_eq_add, neg_neg]; exact min_le_clip _
  · rw [x3, ← sub_neg_eq_add, neg_neg]; exact min_le_clip _

/-! ### Steps -/

-- Eventually the steps are positive and consecutive ratios lie in [19/20, 21/20].
private lemma eventually_steps {a : ℕ → ℝ}
    (hsum : Tendsto (fun T => ∑ t ∈ range T, a t) atTop atTop)
    (hratio : Tendsto (fun t => a (t + 1) / a t) atTop (𝓝 1)) :
    ∀ᶠ t in atTop, 0 < a t ∧ 19 / 20 * a t ≤ a (t + 1) ∧ a (t + 1) ≤ 21 / 20 * a t := by
  have hI : ∀ᶠ t in atTop, a (t + 1) / a t ∈ Ioo (19 / 20 : ℝ) (21 / 20) :=
    hratio.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hI
  have hne : ∀ t ≥ N, a t ≠ 0 := fun t ht h0 => by
    have := (hN t ht).1
    rw [h0, div_zero] at this
    norm_num at this
  have hrel : ∀ t ≥ N, a (t + 1) = (a (t + 1) / a t) * a t := fun t ht =>
    (div_mul_cancel₀ _ (hne t ht)).symm
  have hsign : ∀ t ≥ N, (0 < a N → 0 < a t) ∧ (a N < 0 → a t < 0) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨id, id⟩
    | succ t ht ih =>
      have hr := (hN t ht).1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hrel t ht]; exact mul_pos (by linarith) (ih.1 h)
      · rw [hrel t ht]; exact mul_neg_of_pos_of_neg (by linarith) (ih.2 h)
  have hposN : 0 < a N := by
    rcases lt_trichotomy (a N) 0 with h | h | h
    · exfalso
      have hS : ∀ T ≥ N, ∑ t ∈ range T, a t ≤ ∑ t ∈ range N, a t := by
        intro T hT
        induction T, hT using Nat.le_induction with
        | base => exact le_rfl
        | succ T hT ih => rw [sum_range_succ]; linarith [(hsign T hT).2 h]
      obtain ⟨T, hT1, hT2⟩ :=
        ((hsum.eventually_gt_atTop (∑ t ∈ range N, a t)).and (eventually_ge_atTop N)).exists
      linarith [hS T hT2]
    · exact absurd h (hne N le_rfl)
    · exact h
  filter_upwards [eventually_ge_atTop N] with t ht
  have hp := (hsign t ht).1 hposN
  have hr := hN t ht
  refine ⟨hp, ?_, ?_⟩
  · rw [hrel t ht]; nlinarith [hr.1]
  · rw [hrel t ht]; nlinarith [hr.2]

-- Regrouping a sum by blocks of three rounds.
private lemma sum_blocks (a : ℕ → ℝ) (K n : ℕ) :
    ∑ s ∈ range (3 * (K + n)), a s = ∑ s ∈ range (3 * K), a s +
      ∑ j ∈ range n, (a (3 * (K + j)) + a (3 * (K + j) + 1) + a (3 * (K + j) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (K + (n + 1)) = 3 * (K + n) + 1 + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, sum_range_succ, ih, sum_range_succ,
      show 3 * (K + n) + 1 + 1 = 3 * (K + n) + 2 by ring]
    ring

-- The steps at the starts of the periods have a divergent sum.
private lemma tendsto_sum_three_mul {a : ℕ → ℝ} {N : ℕ}
    (hN : ∀ t ≥ N, 0 < a t ∧ 19 / 20 * a t ≤ a (t + 1) ∧ a (t + 1) ≤ 21 / 20 * a t)
    (hsum : Tendsto (fun T => ∑ t ∈ range T, a t) atTop atTop) (K : ℕ) (hK : N ≤ 3 * K) :
    Tendsto (fun n => ∑ j ∈ range n, a (3 * (K + j))) atTop atTop := by
  have hblock : ∀ j, a (3 * (K + j)) + a (3 * (K + j) + 1) + a (3 * (K + j) + 2) ≤
      4 * a (3 * (K + j)) := by
    intro j
    have h0 := hN (3 * (K + j)) (by omega)
    have h1 := hN (3 * (K + j) + 1) (by omega)
    nlinarith [h0.1, h0.2.2, h1.2.2]
  have hle : ∀ n, (∑ s ∈ range (3 * (K + n)), a s - ∑ s ∈ range (3 * K), a s) / 4 ≤
      ∑ j ∈ range n, a (3 * (K + j)) := by
    intro n
    rw [sum_blocks, add_sub_cancel_left, div_le_iff₀ (by norm_num), sum_mul]
    exact sum_le_sum fun j _ => by linarith [hblock j]
  refine tendsto_atTop_mono hle ?_
  refine Tendsto.atTop_div_const (by norm_num) ?_
  refine tendsto_atTop_add_const_right _ _ ?_
  exact hsum.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)

/-! ### Convergence to 1 -/

-- The points tend to 1.
private lemma adamIter_tendsto_one {C β₂ : ℝ} (hC : 2 ≤ C) (hβ₀ : 0 ≤ β₂)
    (hβ : β₂ * (C ^ 2 + 3) < 3) (x₀ v₀ : ℝ) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hsum : Tendsto (fun T => ∑ t ∈ range T, a t) atTop atTop)
    (hratio : Tendsto (fun t => a (t + 1) / a t) atTop (𝓝 1)) :
    Tendsto (adamIter C β₂ x₀ v₀ a) atTop (𝓝 1) := by
  have hC2 : 4 ≤ C ^ 2 := by nlinarith
  have hb1 : β₂ < 1 := by nlinarith
  set B := β₂ * C ^ 2 + 1 - β₂ with hB
  have hB1 : 1 ≤ B := by nlinarith
  have hm : B < 4 * (1 - β₂) := by nlinarith
  have hq : 0 < (1 - β₂) * C ^ 2 := by nlinarith
  -- the coefficients of one period and their limits
  set w : ℕ → ℝ := fun k => β₂ ^ (3 * k) * |v₀| with hwd
  have hw : Tendsto w atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hb1).comp
      (tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩ :
        Tendsto (fun k : ℕ => 3 * k) atTop atTop)).mul_const |v₀|
    rw [zero_mul] at h
    exact h
  have h3 : Tendsto (fun k : ℕ => 3 * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  have hr1 : Tendsto (fun k : ℕ => a (3 * k + 1) / a (3 * k)) atTop (𝓝 1) := hratio.comp h3
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_steps hsum hratio)
  have hr2 : Tendsto (fun k : ℕ => a (3 * k + 2) / a (3 * k)) atTop (𝓝 1) := by
    have h := (hratio.comp (tendsto_add_atTop_nat 1 |>.comp h3)).mul hr1
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop N₁] with k hk
    have hp := (hN₁ (3 * k + 1) (by omega)).1
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ hp.ne']
  set D : ℕ → ℝ := fun k => C / √((1 - β₂) * C ^ 2 - w k) with hDd
  set L : ℕ → ℝ := fun k => a (3 * k + 1) / a (3 * k) / √(B + w k) +
    a (3 * k + 2) / a (3 * k) / √(B + w k) - D k with hLd
  have hsq : Tendsto (fun k => √((1 - β₂) * C ^ 2 - w k)) atTop
      (𝓝 √((1 - β₂) * C ^ 2 - 0)) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hw)
  rw [sub_zero] at hsq
  have hsqB : Tendsto (fun k => √(B + w k)) atTop (𝓝 √(B + 0)) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add hw)
  rw [add_zero] at hsqB
  have hqp : 0 < √((1 - β₂) * C ^ 2) := Real.sqrt_pos.2 hq
  have hBp : 0 < √B := Real.sqrt_pos.2 (by linarith)
  have hD : Tendsto D atTop (𝓝 (C / √((1 - β₂) * C ^ 2))) :=
    tendsto_const_nhds.div hsq hqp.ne'
  have hL : Tendsto L atTop (𝓝 (1 / √B + 1 / √B - C / √((1 - β₂) * C ^ 2))) :=
    ((hr1.div hsqB hBp.ne').add (hr2.div hsqB hBp.ne')).sub hD
  -- the limit margin is positive
  have hm0 : 0 < 1 / √B + 1 / √B - C / √((1 - β₂) * C ^ 2) := by
    have h1b : 0 < 1 - β₂ := by linarith
    have hsplit : √((1 - β₂) * C ^ 2) = √(1 - β₂) * C := by
      rw [Real.sqrt_mul h1b.le, Real.sqrt_sq (by linarith)]
    have hs1 : 0 < √(1 - β₂) := Real.sqrt_pos.2 h1b
    have hlt : √B < 2 * √(1 - β₂) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt h1b.le]
      linarith
    rw [hsplit, ← add_div, sub_pos, div_mul_eq_div_div, div_right_comm,
      div_self (by linarith), div_lt_div_iff₀ hs1 hBp]
    linarith
  set m := 1 / √B + 1 / √B - C / √((1 - β₂) * C ^ 2) with hmd
  set Dl := C / √((1 - β₂) * C ^ 2) with hDl
  have evL : ∀ᶠ k in atTop, m / 2 ≤ L k := hL.eventually (le_mem_nhds (half_lt_self hm0))
  have evD : ∀ᶠ k in atTop, D k ≤ Dl + 1 := hD.eventually (ge_mem_nhds (lt_add_one _))
  have evw : ∀ᶠ k in atTop, w k < (1 - β₂) * C ^ 2 := hw.eventually (gt_mem_nhds hq)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((evL.and evD).and evw)
  set X := adamIter C β₂ x₀ v₀ a with hX
  set K₀ := N₁ + N₂ + 1 with hK₀
  have hper : ∀ k ≥ K₀, min 1 (X (3 * k) - (Dl + 1) * a (3 * k)) ≤ X (3 * k + 1) ∧
      min 1 (X (3 * k) - (Dl + 1) * a (3 * k)) ≤ X (3 * k + 2) ∧
      min 1 (X (3 * k) + m / 2 * a (3 * k)) ≤ X (3 * k + 3) := by
    intro k hk
    obtain ⟨⟨hLk, hDk⟩, hwk⟩ := hN₂ k (by omega)
    obtain ⟨hV0, hV1⟩ :=
      secondMoment_bounds (C := C) (by linarith) hβ₀ hb1.le x₀ v₀ a (3 * k)
    have h0 := hN₁ (3 * k) (by omega)
    have h1 := hN₁ (3 * k + 1) (by omega)
    have h2 := hN₁ (3 * k + 2) (by omega)
    have hw0 : 0 ≤ w k := by positivity
    have hP := period_bounds (x₀ := x₀) (v₀ := v₀) (a := a) (k := k) (w := w k)
      (by linarith) hβ₀ hb1 hw0 hwk (by simpa [hwd] using hV0)
      (by simpa [hwd] using hV1) h0.1 h1.1.le h2.1.le
    have hA := h0.1.le
    have hDa : D k * a (3 * k) ≤ (Dl + 1) * a (3 * k) := mul_le_mul_of_nonneg_right hDk hA
    have hLa : m / 2 * a (3 * k) ≤ L k * a (3 * k) := mul_le_mul_of_nonneg_right hLk hA
    simp only [hLd] at hLa
    refine ⟨le_trans (min_le_min_left _ (by simp only [hDd] at hDa; linarith)) hP.1,
      le_trans (min_le_min_left _ (by simp only [hDd] at hDa; linarith)) hP.2.1,
      le_trans (min_le_min_left _ ?_) hP.2.2⟩
    simp only [hDd] at hLa
    nlinarith
  have hle : ∀ t ≥ 1, X t ≤ 1 := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hX, adamIter_succ]
    exact (clip_mem _).2
  have hpos : ∀ k ≥ K₀, 0 ≤ a (3 * k) := fun k hk => (hN₁ (3 * k) (by omega)).1.le
  have hdiv := tendsto_sum_three_mul (fun t ht => hN₁ t ht) hsum K₀ (by omega)
  have hexists : ∃ K ≥ K₀, X (3 * K) = 1 := by
    by_contra hne
    push Not at hne
    have hlt : ∀ K ≥ K₀, X (3 * K) < 1 := fun K hK =>
      lt_of_le_of_ne (hle _ (by omega)) (hne K hK)
    have hgrow : ∀ n, X (3 * K₀) + m / 2 * ∑ j ∈ range n, a (3 * (K₀ + j)) ≤
        X (3 * (K₀ + n)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h3 := (hper (K₀ + n) (by omega)).2.2
        rw [show 3 * (K₀ + n) + 3 = 3 * (K₀ + (n + 1)) by ring] at h3
        rw [sum_range_succ]
        rcases min_le_iff.1 h3 with h | h
        · exact absurd h (not_le.2 (hlt _ (by omega)))
        · linarith
    obtain ⟨n, hn⟩ := (hdiv.eventually_ge_atTop (2 / m * (2 - X (3 * K₀)))).exists
    have h1 := hgrow n
    have h2 := hle (3 * (K₀ + n)) (by omega)
    have h4 : 2 / m * (2 - X (3 * K₀)) * (m / 2) = 2 - X (3 * K₀) := by
      field_simp
    have h5 := mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ m / 2)
    nlinarith
  obtain ⟨K, hK, hK1⟩ := hexists
  have hone : ∀ k ≥ K, X (3 * k) = 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hK1
    | succ k hk ih =>
      have h3 := (hper k (by omega)).2.2
      have hmk : 0 ≤ m / 2 * a (3 * k) := mul_nonneg (by linarith) (hpos k (by omega))
      rw [ih, show 3 * k + 3 = 3 * (k + 1) by ring, min_eq_left (by linarith)] at h3
      exact le_antisymm (hle _ (by omega)) h3
  have hDl1 : 0 ≤ Dl + 1 := by
    have : 0 ≤ Dl := div_nonneg (by linarith) hqp.le
    linarith
  have htail : ∀ t ≥ 3 * K, 1 - (Dl + 1) * a (3 * (t / 3)) ≤ X t := by
    intro t ht
    obtain ⟨k, hk⟩ : ∃ k, k = t / 3 := ⟨_, rfl⟩
    have hkK : K ≤ k := by omega
    have hp := mul_nonneg hDl1 (hpos k (by omega))
    have h1 := hone k hkK
    obtain ⟨h1', h2', -⟩ := hper k (by omega)
    rw [h1, min_eq_right (by linarith)] at h1' h2'
    rw [← hk]
    rcases (by omega : t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2) with h | h | h
    · rw [h, h1]; linarith
    · rw [h]; exact h1'
    · rw [h]; exact h2'
  have hfac : Tendsto (fun t => a (3 * (t / 3))) atTop (𝓝 0) :=
    ha.comp (tendsto_atTop_atTop.2 fun b => ⟨3 * b, fun t ht => by omega⟩)
  have hlow : Tendsto (fun t => 1 - (Dl + 1) * a (3 * (t / 3))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hfac.const_mul (Dl + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 * K)] with t ht using htail t ht
  · filter_upwards [eventually_ge_atTop 1] with t ht using hle t ht

/-! ### Average regret -/

-- The sum of the gradients stays within C + 2 of (C - 2)T/3.
private lemma abs_sum_grad_sub_le {C : ℝ} (hC : 2 ≤ C) (T : ℕ) :
    |∑ t ∈ range T, grad C t - (C - 2) * T / 3| ≤ C + 2 := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 3 ∧ T = 3 * k + j :=
    ⟨T / 3, T % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod T 3).symm⟩
  have g0 : grad C 0 = C := grad_three_mul C 0
  have g1 : grad C 1 = -1 := grad_three_mul_add_one C 0
  rw [sum_grad_three_mul_add]
  interval_cases j
  · simp only [sum_range_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat]
    rw [abs_le]; constructor <;> linarith
  · simp only [sum_range_one, g0, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [abs_le]; constructor <;> linarith
  · simp only [sum_range_succ, sum_range_zero, zero_add, g0, g1, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    rw [abs_le]; constructor <;> linarith

-- For points tending to 1, the average regret against -1 tends to 2(C - 2)/3.
private lemma tendsto_average_regret {C : ℝ} (hC : 2 ≤ C) {x : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 1)) :
    Tendsto (fun T : ℕ => regret C x (-1) T / T) atTop (𝓝 (2 * (C - 2) / 3)) := by
  have hdec : ∀ T : ℕ, regret C x (-1) T / T = 2 * ((∑ t ∈ range T, grad C t) / T) +
      (T : ℝ)⁻¹ * ∑ t ∈ range T, grad C t * (x t - 1) := by
    intro T
    have h : regret C x (-1) T =
        2 * ∑ t ∈ range T, grad C t + ∑ t ∈ range T, grad C t * (x t - 1) := by
      unfold regret
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [h]; ring
  simp_rw [hdec]
  have hb : Tendsto (fun T : ℕ => (∑ t ∈ range T, grad C t - (C - 2) * T / 3) / T) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) (tendsto_const_div_atTop_nhds_zero_nat (C + 2))
    rw [norm_div, Real.norm_eq_abs, Real.norm_natCast]
    exact div_le_div_of_nonneg_right (abs_sum_grad_sub_le hC T) (Nat.cast_nonneg _)
  have h1 : Tendsto (fun T : ℕ => (∑ t ∈ range T, grad C t) / T) atTop (𝓝 ((C - 2) / 3)) := by
    have hev : ∀ᶠ T : ℕ in atTop, (C - 2) / 3 +
        (∑ t ∈ range T, grad C t - (C - 2) * T / 3) / T = (∑ t ∈ range T, grad C t) / T := by
      filter_upwards [eventually_gt_atTop 0] with T hT
      have : (T : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    refine (tendsto_congr' hev).1 ?_
    simpa using hb.const_add ((C - 2) / 3)
  have hu : Tendsto (fun t => grad C t * (x t - 1)) atTop (𝓝 0) := by
    have hx1 : Tendsto (fun t => C * ‖x t - 1‖) atTop (𝓝 0) := by
      simpa using ((hx.sub_const 1).norm.const_mul C)
    refine squeeze_zero_norm (fun t => ?_) hx1
    rw [norm_mul, Real.norm_eq_abs (grad C t)]
    exact mul_le_mul_of_nonneg_right (abs_grad_le (by linarith) t) (norm_nonneg _)
  have h2 := hu.cesaro
  have := (h1.const_mul 2).add h2
  convert this using 2
  ring

/-! ### Theorems -/

/-- **The loss of $m$ full periods at $u$ is $m(C - 2)u$; for $C \ge 2$ it is smallest at $-1$
and largest at $1$ among the points of $[-1, 1]$.** Let $C$ and $u$ be reals and
$m \in \mathbb N$, and let $g_t = C$ when $t$ is a multiple of $3$ and $g_t = -1$ otherwise.

1. $\sum_{t < 3m} g_t u = m(C - 2)u$.
2. If $C \ge 2$ and $-1 \le u \le 1$, then
   $\sum_{t < 3m} g_t \cdot (-1) \le \sum_{t < 3m} g_t u \le \sum_{t < 3m} g_t \cdot 1$.

Source: in substance S. J. Reddi, S. Kale and S. Kumar, *On the convergence of Adam and beyond*,
International Conference on Learning Representations (ICLR), 2018, for the point $-1$. Derived
here: the formula and the comparison with $1$. -/
theorem loss_of_full_periods (C u : ℝ) (m : ℕ) :
    ∑ t ∈ range (3 * m), grad C t * u = m * (C - 2) * u ∧
      (2 ≤ C → u ∈ Icc (-1 : ℝ) 1 →
        ∑ t ∈ range (3 * m), grad C t * (-1) ≤ ∑ t ∈ range (3 * m), grad C t * u ∧
        ∑ t ∈ range (3 * m), grad C t * u ≤ ∑ t ∈ range (3 * m), grad C t * 1) := by
  have key : ∀ w : ℝ, ∑ t ∈ range (3 * m), grad C t * w = m * (C - 2) * w := by
    intro w
    rw [← sum_mul, show 3 * m = 3 * m + 0 from rfl, sum_grad_three_mul_add]
    simp
  refine ⟨key u, fun hC hu => ?_⟩
  rw [key, key, key]
  have h0 : 0 ≤ (m : ℝ) * (C - 2) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact ⟨mul_le_mul_of_nonneg_left hu.1 h0, mul_le_mul_of_nonneg_left hu.2 h0⟩

/-- **Adam without momentum ($\beta_1 = 0$), without bias correction and with $\varepsilon = 0$,
for $C \ge 2$ and $0 \le \beta_2 < 3/(C^2 + 3)$, tends to $1$ and has average regret against
$-1$ tending to $2(C - 2)/3$, for every start and every steps $a_t \to 0$ with divergent sum
whose consecutive ratios tend to $1$.** Let $C \ge 2$ and $\beta_2 \ge 0$ with
$\beta_2 (C^2 + 3) < 3$, let $x_0$ and $v_0$ be any reals, and let $a_t$ be real steps with
$a_t \to 0$, $\sum_{t < T} a_t \to \infty$ and $a_{t+1}/a_t \to 1$: consecutive steps become
equal in ratio, and the $a_t$ may be negative or zero at first (a division by $0$ gives $0$).
Let $g_t = C$ when $t$ is a multiple of $3$ and $g_t = -1$ otherwise, $v_{-1} = v_0$,
$v_t = \beta_2 v_{t-1} + (1 - \beta_2) g_t^2$ and
$x_{t+1} = \max(-1, \min(1, x_t - a_t g_t/\sqrt{v_t}))$, with $\sqrt v = 0$ for $v \le 0$. Then

1. $x_t \to 1$;
2. $\frac1T \sum_{t < T} g_t (x_t + 1) \to 2(C - 2)/3$: the average regret against the point
   $-1$, the best fixed point for full periods when $C \ge 2$.

For $C > 2$ the point $1$ is where the loss of full periods is largest on $[-1, 1]$.

Source: in substance S. J. Reddi, S. Kale and S. Kumar, *On the convergence of Adam and beyond*,
International Conference on Learning Representations (ICLR), 2018: for this example, with $\beta_2 =
1/(1 + C^2)$, $v_0 = 0$, the start $1$ and steps proportional to the inverse square root of the
round, the point is $1$ at the start of every period and the average regret does not tend to $0$.
Derived here: the limits $1$ and $2(C - 2)/3$ for every start, for this range of $\beta_2$ and for
the general steps, with their proofs. -/
theorem adam_settles_on_worst_point {C β₂ : ℝ} (hC : 2 ≤ C) (hβ₀ : 0 ≤ β₂)
    (hβ : β₂ * (C ^ 2 + 3) < 3) (x₀ v₀ : ℝ) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hsum : Tendsto (fun T => ∑ t ∈ range T, a t) atTop atTop)
    (hratio : Tendsto (fun t => a (t + 1) / a t) atTop (𝓝 1)) :
    Tendsto (adamIter C β₂ x₀ v₀ a) atTop (𝓝 1) ∧
      Tendsto (fun T : ℕ => regret C (adamIter C β₂ x₀ v₀ a) (-1) T / T) atTop
        (𝓝 (2 * (C - 2) / 3)) := by
  have h := adamIter_tendsto_one hC hβ₀ hβ x₀ v₀ ha hsum hratio
  exact ⟨h, tendsto_average_regret hC h⟩

-- The inverse square-root steps tend to 0, have a divergent sum and ratios tending to 1.
private lemma inverse_sqrt_steps {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℕ => α / √(t + 1)) atTop (𝓝 0) ∧
      Tendsto (fun T => ∑ t ∈ range T, α / √((t : ℝ) + 1)) atTop atTop ∧
      Tendsto (fun t : ℕ => α / √((t + 1 : ℕ) + 1) / (α / √(t + 1))) atTop (𝓝 1) := by
  have hs : Tendsto (fun t : ℕ => √((t : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine ⟨tendsto_const_nhds.div_atTop hs, ?_, ?_⟩
  · have hle : ∀ T, ∑ t ∈ range T, α * (1 / ((t : ℝ) + 1)) ≤
        ∑ t ∈ range T, α / √((t : ℝ) + 1) := by
      intro T
      refine sum_le_sum fun t _ => ?_
      have h1 : (1 : ℝ) ≤ t + 1 := by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith
      have hsq : √((t : ℝ) + 1) ≤ t + 1 := by
        have := Real.sqrt_le_sqrt (show (t : ℝ) + 1 ≤ ((t : ℝ) + 1) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (by linarith)] at this
      have hp : 0 < √((t : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hα.le hp hsq
    refine tendsto_atTop_mono hle ?_
    simp_rw [← mul_sum]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hα
  · have hq : Tendsto (fun t : ℕ => ((t : ℝ) + 1) / ((t : ℝ) + 1 + 1)) atTop (𝓝 1) := by
      have := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun t => ?_
      simp
    have hsq := (Real.continuous_sqrt.tendsto 1).comp hq
    rw [Real.sqrt_one] at hsq
    refine hsq.congr fun t => ?_
    have h1 : (0 : ℝ) < t + 1 := by positivity
    have h2 : (0 : ℝ) < √((t : ℝ) + 1) := Real.sqrt_pos.2 h1
    have h3 : (0 : ℝ) < √(((t + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    simp only [Function.comp_apply]
    rw [Real.sqrt_div' _ (by positivity)]
    push_cast
    field_simp

/-- **For $C \ge 2$, $0 \le \beta_2 < 3/(C^2 + 3)$ and $\alpha > 0$, Adam without momentum with
the steps $\alpha/\sqrt{t + 1}$, without or with bias correction, tends to $1$ and has average
regret against $-1$ tending to $2(C - 2)/3$, for every start.** Let $C \ge 2$,
$0 \le \beta_2$ with $\beta_2 (C^2 + 3) < 3$, and $\alpha > 0$, and let $x_0$ and $v_0$ be any
reals.

1. For every $t \in \mathbb N$ and all reals $v$ and $g$,
   $\frac{\alpha\sqrt{1 - \beta_2^{t+1}}}{\sqrt{t + 1}} \cdot \frac{g}{\sqrt v} =
   \frac{\alpha}{\sqrt{t + 1}} \cdot \frac{g}{\sqrt{v/(1 - \beta_2^{t+1})}}$: the steps
   $\alpha\sqrt{1 - \beta_2^{t+1}}/\sqrt{t + 1}$ give the update of Adam that divides $v_t$ by
   $1 - \beta_2^{t+1}$ (its bias correction) and takes the steps $\alpha/\sqrt{t + 1}$.
2. For the steps $a_t = \alpha/\sqrt{t + 1}$ and for the steps
   $a_t = \alpha\sqrt{1 - \beta_2^{t+1}}/\sqrt{t + 1}$, with $g_t = C$ when $t$ is a multiple
   of $3$ and $g_t = -1$ otherwise, $v_{-1} = v_0$,
   $v_t = \beta_2 v_{t-1} + (1 - \beta_2) g_t^2$ and
   $x_{t+1} = \max(-1, \min(1, x_t - a_t g_t/\sqrt{v_t}))$ (with $\sqrt v = 0$ for $v \le 0$
   and a division by $0$ giving $0$): $x_t \to 1$ and
   $\frac1T \sum_{t < T} g_t (x_t + 1) \to 2(C - 2)/3$.

Source: in substance S. J. Reddi, S. Kale and S. Kumar, *On the convergence of Adam and beyond*,
International Conference on Learning Representations (ICLR), 2018: for this example, with $\beta_2 =
1/(1 + C^2)$, $v_0 = 0$, the start $1$ and the steps $\alpha/\sqrt{t + 1}$ (in their counting of
rounds from $1$, $\alpha/\sqrt t$), the point is $1$ at the start of every period and the average
regret does not tend to $0$. Derived here: the limits for every start, for this range of $\beta_2$
and for the steps with bias correction, with their proofs. -/
theorem adam_with_inverse_sqrt_steps {C β₂ α : ℝ} (hC : 2 ≤ C) (hβ₀ : 0 ≤ β₂)
    (hβ : β₂ * (C ^ 2 + 3) < 3) (hα : 0 < α) (x₀ v₀ : ℝ) :
    (∀ (t : ℕ) (v g : ℝ), α * √(1 - β₂ ^ (t + 1)) / √(t + 1) * (g / √v) =
      α / √(t + 1) * (g / √(v / (1 - β₂ ^ (t + 1))))) ∧
    ∀ a ∈ ({fun t : ℕ => α / √(t + 1), fun t : ℕ => α * √(1 - β₂ ^ (t + 1)) / √(t + 1)} :
        Set (ℕ → ℝ)),
      Tendsto (adamIter C β₂ x₀ v₀ a) atTop (𝓝 1) ∧
        Tendsto (fun T : ℕ => regret C (adamIter C β₂ x₀ v₀ a) (-1) T / T) atTop
          (𝓝 (2 * (C - 2) / 3)) := by
  have hC2 : 4 ≤ C ^ 2 := by nlinarith
  have hb1 : β₂ < 1 := by nlinarith
  have hc : ∀ t : ℕ, 0 < 1 - β₂ ^ (t + 1) := fun t => by
    have := pow_lt_one₀ hβ₀ hb1 (n := t + 1) (by omega)
    linarith
  obtain ⟨h0, hS, hR⟩ := inverse_sqrt_steps hα
  refine ⟨fun t v g => ?_, fun a ha => ?_⟩
  · rw [Real.sqrt_div' _ (hc t).le, div_div_eq_mul_div]
    ring
  rcases ha with rfl | ha
  · exact adam_settles_on_worst_point hC hβ₀ hβ x₀ v₀ h0 hS hR
  rw [mem_singleton_iff] at ha
  subst ha
  -- the bias-corrected steps are s t times the inverse square-root steps
  set s : ℕ → ℝ := fun t => √(1 - β₂ ^ (t + 1)) with hsd
  have hsform : (fun t : ℕ => α * √(1 - β₂ ^ (t + 1)) / √(t + 1)) =
      fun t => s t * (α / √(t + 1)) := by
    funext t; simp only [hsd]; ring
  have hs1 : Tendsto s atTop (𝓝 1) := by
    have hp : Tendsto (fun t : ℕ => β₂ ^ (t + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hb1).comp (tendsto_add_atTop_nat 1)
    have := (Real.continuous_sqrt.tendsto (1 - 0)).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)
    rw [sub_zero, Real.sqrt_one] at this
    exact this
  have hspos : ∀ t, 0 < s t := fun t => Real.sqrt_pos.2 (hc t)
  have hslow : ∀ t, √(1 - β₂) ≤ s t := fun t => by
    refine Real.sqrt_le_sqrt ?_
    have : β₂ ^ (t + 1) ≤ β₂ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hβ₀ (pow_le_one₀ hβ₀ hb1.le)
    linarith
  have hsle : ∀ t, s t ≤ 1 := fun t => by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    refine Real.sqrt_le_sqrt ?_
    have := pow_nonneg hβ₀ (t + 1)
    linarith
  rw [hsform]
  refine adam_settles_on_worst_point hC hβ₀ hβ x₀ v₀ ?_ ?_ ?_
  · simpa using hs1.mul h0
  · have hc0 : 0 < √(1 - β₂) := Real.sqrt_pos.2 (by linarith)
    refine tendsto_atTop_mono (fun T => ?_) (hS.const_mul_atTop hc0)
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    exact mul_le_mul_of_nonneg_right (hslow t) (by positivity)
  · have hsr : Tendsto (fun t => s (t + 1) / s t) atTop (𝓝 1) := by
      have := (hs1.comp (tendsto_add_atTop_nat 1)).div hs1 one_ne_zero
      rw [div_one] at this
      exact this
    have := hsr.mul hR
    rw [mul_one] at this
    refine this.congr fun t => ?_
    rw [mul_div_mul_comm]

/-- **AdaGrad-Norm with step scale $\sqrt 2$ and $\varepsilon = 0$, started in $[-1, 1]$, has
regret at most $2\sqrt 2 \max(|C|, 1)\sqrt T$ against every point of $[-1, 1]$ on the losses of
the example.** Let $C$ be a real, let $x_0, u \in [-1, 1]$ and $T \in \mathbb N$, and let
$g_t = C$ when $t$ is a multiple of $3$ and $g_t = -1$ otherwise. Let
$x_{t+1} = \max\bigl(-1, \min\bigl(1, x_t - \sqrt 2\, g_t / \sqrt{\textstyle\sum_{s \le t} g_s^2}
\bigr)\bigr)$, where a division by $0$ gives $0$. Then
$\sum_{t < T} g_t (x_t - u) \le 2\sqrt 2 \max(|C|, 1)\sqrt T$.

Source: the algorithm AdaGrad-Norm of R. Ward, X. Wu and L. Bottou, *AdaGrad stepsizes: sharp
convergence over nonconvex landscapes*, Journal of Machine Learning Research 21 (2020); the bound
is a case of the regret bound of F. Orabona, *A Modern Introduction to Online Learning*, lecture
notes, arXiv:1912.13213, 2019, Section 4.2.1, Theorem 4.14, on an interval of length $2$ with
all squared gradients at most $\max(|C|, 1)^2$. -/
theorem adagrad_norm_regret_le (C : ℝ) {x₀ u : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) (T : ℕ) :
    regret C (AdaGrad.adagradNormIter clip (fun t _ => grad C t) (2 / √2) 0 x₀) u T ≤
      2 * √2 * max |C| 1 * √T := by
  have h := (AdaGrad.adagradNorm_regret_le (K := Icc (-1 : ℝ) 1) (proj := clip)
    (g := fun t _ => grad C t) (ε := 0) (f := fun t x => grad C t * x) (D := 2)
    (fun y => clip_mem y) (fun y z hz => by
      simpa only [Real.norm_eq_abs] using abs_clip_sub_le y hz)
    (fun t x _ y _ => by
      have hin : (inner ℝ (grad C t) (y - x) : ℝ) = (y - x) * grad C t := rfl
      rw [hin]; nlinarith)
    (by norm_num)
    (fun x hx y hy => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    le_rfl hx₀ hu T).2 (max |C| 1) (fun t x _ => by
      rw [Real.norm_eq_abs]
      unfold grad; split_ifs
      · exact le_max_left _ _
      · norm_num)
  unfold regret
  calc ∑ t ∈ range T, grad C t *
        (AdaGrad.adagradNormIter clip (fun t _ => grad C t) (2 / √2) 0 x₀ t - u)
      = ∑ t ∈ range T, (grad C t *
          AdaGrad.adagradNormIter clip (fun t _ => grad C t) (2 / √2) 0 x₀ t -
            grad C t * u) := sum_congr rfl fun t _ => by ring
    _ ≤ √2 * max |C| 1 * 2 * √T := h
    _ = 2 * √2 * max |C| 1 * √T := by ring

end Cslib.MachineLearning.AdamNonconvergence
