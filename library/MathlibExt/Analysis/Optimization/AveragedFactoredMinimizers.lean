/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Averaging the factors of two minimizers of a loss of a product

When is the average of two trained models worse than both? For a loss $\ell(\langle a, b \rangle)$
of the inner product of two parameter vectors, the output of the average of two minimizers has a
closed form. When two runs of gradient descent from balanced starts $(v_1, v_1)$ and $(v_2, v_2)$
converge to minimizers, with $\eta \ell' < 1$ along the runs, the average of the two limits is
worse than both for a loss with a unique minimizer $u > 0$, unless $v_1$ and $v_2$ point in the
same direction.

Throughout, $E$ is a real inner product space, $a, b \in E$ are the two factors and $\ell$ is a real
function of the output $\langle a, b \rangle$. The update with a step $\eta$ and a real function $g$
replaces $(a, b)$ by $(a - \eta g(\langle a, b \rangle) b, \, b - \eta g(\langle a, b \rangle) a)$;
for the derivative $g = \ell'$ of a differentiable $\ell$ it is a step of gradient descent on
$(a, b) \mapsto \ell(\langle a, b \rangle)$.

* `averaged_output`: for all $a_1, b_1, a_2, b_2 \in E$ and real $t$, the output of
  $((1 - t) a_1 + t a_2, (1 - t) b_1 + t b_2)$ is
  $(1-t)\langle a_1,b_1\rangle + t\langle a_2,b_2\rangle - t(1-t)\langle a_1-a_2,b_1-b_2\rangle$.
* `averaged_minimizers`: if $\ell$ has the unique minimizer $u$, the pairs $(a_1, b_1)$ and
  $(a_2, b_2)$ have output $u$ and $0 < t < 1$, then their average has the output
  $u - t (1 - t) \langle a_1 - a_2, b_1 - b_2 \rangle$ and a loss at least $\ell(u)$, equal to
  $\ell(u)$ exactly when $\langle a_1 - a_2, b_1 - b_2 \rangle = 0$.
* `run_imbalance`: along the update, for every real function $g$ and real $\eta$, the map
  $x \mapsto \langle a_t, x \rangle a_t - \langle b_t, x \rangle b_t$ is
  $\prod_{k<t} (1 - \eta^2 g(\langle a_k, b_k \rangle)^2)$ times the same map at the start.
* `balanced_run`: along the update from a start $(v, v)$, $b_t = a_t$ and $a_t$ is a multiple of
  $v$ for every $t$, a positive multiple when $\eta g(\langle a_t, b_t \rangle) < 1$ for every $t$.
* `averaged_balanced_limits`: for two runs of the update from $(v_1, v_1)$ and $(v_2, v_2)$ with
  $v_1, v_2 \ne 0$ and $\eta g(\langle a_t, b_t \rangle) < 1$ along both runs, whose first
  factors converge to points $w_1$ and $w_2$ of output $u$: the second factors converge to the
  same points, $w_i = (\sqrt u / \|v_i\|) v_i$, the average
  $((w_1 + w_2)/2, (w_1 + w_2)/2)$ has the output
  $u (1 + \langle v_1, v_2 \rangle / (\|v_1\| \|v_2\|)) / 2$, and if $\ell$ has the unique
  minimizer $u > 0$, its loss is at least $\ell(u)$, with equality exactly when
  $\|v_2\| v_1 = \|v_1\| v_2$.

**Reading.** On the real line, the minimizers $(2, 1/2)$ and $(1/2, 2)$ of $(u - 1)^2$ average to
the output $25/16$; in the plane, the minimizers $(e_1, e_1)$ and $(e_2, e_2)$ of the same loss,
with orthogonal unit vectors $e_1$ and $e_2$, average to the output $1/2$. Gradient descent with
the step $1/4$ on $\frac12 (u - 2)^2$ from the balanced starts $1$ and $-1$ converges to $\sqrt 2$
and $-\sqrt 2$, whose average has the output $0$ and the loss $2$.

## References

* S. S. Du, W. Hu and J. D. Lee, *Algorithmic regularization in learning deep homogeneous models:
  layers are automatically balanced*, Advances in Neural Information Processing Systems 31 (2018).
* Y. Wang, M. Chen, T. Zhao and M. Tao, *Large learning rate tames homogeneity: convergence and
  balancing effect*, International Conference on Learning Representations (2022).
-/

@[expose] public section

namespace MathlibExt.Analysis.Optimization.AveragedFactoredMinimizers

open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **For all vectors $a_1, b_1, a_2, b_2$ of a real inner product space and every real $t$, the
output of the average $((1 - t) a_1 + t a_2, (1 - t) b_1 + t b_2)$ is
$(1-t)\langle a_1,b_1\rangle + t\langle a_2,b_2\rangle - t(1-t)\langle a_1-a_2,b_1-b_2\rangle$.**
Here the output of a pair $(a, b)$ of vectors is their inner product $\langle a, b \rangle$.

Source: derived here. -/
theorem averaged_output (a₁ b₁ a₂ b₂ : E) (t : ℝ) :
    ⟪(1 - t) • a₁ + t • a₂, (1 - t) • b₁ + t • b₂⟫ =
      (1 - t) * ⟪a₁, b₁⟫ + t * ⟪a₂, b₂⟫ - t * (1 - t) * ⟪a₁ - a₂, b₁ - b₂⟫ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, RCLike.conj_to_real]
  ring

/-- **If a loss $\ell$ of the output $\langle a, b \rangle$ has the unique minimizer $u$, the
average with weights $1 - t$ and $t$, $0 < t < 1$, of two pairs of output $u$ has the output
$u - t (1 - t) \langle a_1 - a_2, b_1 - b_2 \rangle$ and a loss at least $\ell(u)$, equal to
$\ell(u)$ exactly when $\langle a_1 - a_2, b_1 - b_2 \rangle = 0$.** Let $E$ be a real inner product
space, let $\ell$ be a real function on $\mathbb R$ with $\ell(u) < \ell(v)$ for every $v \ne u$,
let $a_1, b_1, a_2, b_2 \in E$ with $\langle a_1, b_1 \rangle = \langle a_2, b_2 \rangle = u$, and
let $0 < t < 1$. Write $c = \langle (1 - t) a_1 + t a_2, (1 - t) b_1 + t b_2 \rangle$ for the
output of the average. Then:

1. $c = u - t (1 - t) \langle a_1 - a_2, b_1 - b_2 \rangle$;
2. $\ell(u) \le \ell(c)$;
3. $\ell(c) = \ell(u)$ exactly when $\langle a_1 - a_2, b_1 - b_2 \rangle = 0$.

Source: derived here. -/
theorem averaged_minimizers {ℓ : ℝ → ℝ} {u : ℝ} (hℓ : ∀ v, v ≠ u → ℓ u < ℓ v)
    {a₁ b₁ a₂ b₂ : E} (h₁ : ⟪a₁, b₁⟫ = u) (h₂ : ⟪a₂, b₂⟫ = u) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) :
    ⟪(1 - t) • a₁ + t • a₂, (1 - t) • b₁ + t • b₂⟫ = u - t * (1 - t) * ⟪a₁ - a₂, b₁ - b₂⟫ ∧
      ℓ u ≤ ℓ ⟪(1 - t) • a₁ + t • a₂, (1 - t) • b₁ + t • b₂⟫ ∧
      (ℓ ⟪(1 - t) • a₁ + t • a₂, (1 - t) • b₁ + t • b₂⟫ = ℓ u ↔ ⟪a₁ - a₂, b₁ - b₂⟫ = 0) := by
  have hout : ⟪(1 - t) • a₁ + t • a₂, (1 - t) • b₁ + t • b₂⟫ =
      u - t * (1 - t) * ⟪a₁ - a₂, b₁ - b₂⟫ := by
    rw [averaged_output, h₁, h₂]
    ring
  have hpos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  refine ⟨hout, ?_, ?_⟩
  · rw [hout]
    by_cases hc : u - t * (1 - t) * ⟪a₁ - a₂, b₁ - b₂⟫ = u
    · rw [hc]
    · exact (hℓ _ hc).le
  · rw [hout]
    constructor
    · intro heq
      by_contra hne
      have hc : u - t * (1 - t) * ⟪a₁ - a₂, b₁ - b₂⟫ ≠ u := by
        intro h
        exact hne (by
          have : t * (1 - t) * ⟪a₁ - a₂, b₁ - b₂⟫ = 0 := by linarith
          rcases mul_eq_zero.1 this with h0 | h0
          · exact absurd h0 hpos.ne'
          · exact h0)
      exact (hℓ _ hc).ne' heq
    · intro h0
      rw [h0, mul_zero, sub_zero]

-- One step of the update multiplies the imbalance `⟨a, x⟩ a - ⟨b, x⟩ b` by `1 - c²`.
private lemma step_balance (a b x : E) (c : ℝ) :
    ⟪a - c • b, x⟫ • (a - c • b) - ⟪b - c • a, x⟫ • (b - c • a) =
      (1 - c ^ 2) • (⟪a, x⟫ • a - ⟪b, x⟫ • b) := by
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  module

/-- **Along the update $a_{t+1} = a_t - \eta g(\langle a_t, b_t \rangle) b_t$,
$b_{t+1} = b_t - \eta g(\langle a_t, b_t \rangle) a_t$, the map
$x \mapsto \langle a_t, x \rangle a_t - \langle b_t, x \rangle b_t$ is
$\prod_{k<t} (1 - \eta^2 g(\langle a_k, b_k \rangle)^2)$ times the same map at the start.** Let
$E$ be a real inner product space, let $g$ be a real function on $\mathbb R$, let $\eta$ be a real
number, and let $(a_t)$ and $(b_t)$ be sequences in $E$ with
$a_{t+1} = a_t - \eta g(\langle a_t, b_t \rangle) b_t$ and
$b_{t+1} = b_t - \eta g(\langle a_t, b_t \rangle) a_t$ for every $t$. When $g$ is the derivative
of a differentiable function $\ell$, this is gradient descent with the step $\eta$ on
$(a, b) \mapsto \ell(\langle a, b \rangle)$. Write
$D_t(x) = \langle a_t, x \rangle a_t - \langle b_t, x \rangle b_t$ for $x \in E$. Then for every
$t \ge 0$ and every $x \in E$,
$$D_t(x) = \Bigl(\prod_{k<t} \bigl(1 - \eta^2 g(\langle a_k, b_k \rangle)^2\bigr)\Bigr) D_0(x),$$
with the empty product $1$ for $t = 0$.

Source: in substance, the conservation of $a a^\top - b b^\top$ along the gradient flow of such
losses is in S. S. Du, W. Hu and J. D. Lee, *Algorithmic regularization in learning deep homogeneous
models: layers are automatically balanced*, Advances in Neural Information Processing Systems 31
(2018), and for two real factors and the loss $\frac12 (u - \mu)^2$ the factor of one step of
gradient descent is in Y. Wang, M. Chen, T. Zhao and M. Tao, *Large learning rate tames homogeneity:
convergence and balancing effect*, International Conference on Learning Representations (2022).
Derived here: the form for vectors of an inner product space and every function $g$, and the product
formula. -/
theorem run_imbalance {g : ℝ → ℝ} {η : ℝ} {a b : ℕ → E}
    (hstep : ∀ t, a (t + 1) = a t - (η * g ⟪a t, b t⟫) • b t ∧
      b (t + 1) = b t - (η * g ⟪a t, b t⟫) • a t) (t : ℕ) (x : E) :
    ⟪a t, x⟫ • a t - ⟪b t, x⟫ • b t =
      (∏ k ∈ Finset.range t, (1 - (η * g ⟪a k, b k⟫) ^ 2)) • (⟪a 0, x⟫ • a 0 - ⟪b 0, x⟫ • b 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [(hstep t).1, (hstep t).2, step_balance, ih, Finset.prod_range_succ, smul_smul, mul_comm]

/-- **Along the update $a_{t+1} = a_t - \eta g(\langle a_t, b_t \rangle) b_t$,
$b_{t+1} = b_t - \eta g(\langle a_t, b_t \rangle) a_t$ from a balanced start $a_0 = b_0 = v$, the
two factors stay equal and are multiples of $v$, positive multiples when
$\eta g(\langle a_t, b_t \rangle) < 1$ for every $t$.** Let $E$ be a real inner product space, let
$g$ be a real function on $\mathbb R$, let $\eta$ be a real number, let $v \in E$, and let $(a_t)$
and $(b_t)$ be sequences in $E$ with $a_0 = b_0 = v$,
$a_{t+1} = a_t - \eta g(\langle a_t, b_t \rangle) b_t$ and
$b_{t+1} = b_t - \eta g(\langle a_t, b_t \rangle) a_t$ for every $t$. Then:

1. $b_t = a_t$ for every $t$;
2. for every $t$ there is a real $s$ with $a_t = s v$;
3. if $\eta g(\langle a_t, b_t \rangle) < 1$ for every $t$, then for every $t$ there is a real
   $s > 0$ with $a_t = s v$.

Source: derived here. -/
theorem balanced_run {g : ℝ → ℝ} {η : ℝ} {a b : ℕ → E} {v : E} (ha0 : a 0 = v) (hb0 : b 0 = v)
    (hstep : ∀ t, a (t + 1) = a t - (η * g ⟪a t, b t⟫) • b t ∧
      b (t + 1) = b t - (η * g ⟪a t, b t⟫) • a t) :
    (∀ t, b t = a t) ∧ (∀ t, ∃ s : ℝ, a t = s • v) ∧
      ((∀ t, η * g ⟪a t, b t⟫ < 1) → ∀ t, ∃ s : ℝ, 0 < s ∧ a t = s • v) := by
  have hba : ∀ t, b t = a t := by
    intro t
    induction t with
    | zero => rw [ha0, hb0]
    | succ t ih => rw [(hstep t).1, (hstep t).2, ih]
  have hrec : ∀ t, a (t + 1) = (1 - η * g ⟪a t, b t⟫) • a t := by
    intro t
    rw [(hstep t).1, hba t, sub_smul, one_smul]
  refine ⟨hba, fun t => ?_, fun hpos t => ?_⟩
  · induction t with
    | zero => exact ⟨1, by rw [ha0, one_smul]⟩
    | succ t ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨(1 - η * g ⟪a t, b t⟫) * s, by rw [hrec, hs, smul_smul]⟩
  · induction t with
    | zero => exact ⟨1, one_pos, by rw [ha0, one_smul]⟩
    | succ t ih =>
      obtain ⟨s, hs0, hs⟩ := ih
      exact ⟨(1 - η * g ⟪a t, b t⟫) * s, mul_pos (by linarith [hpos t]) hs0,
        by rw [hrec, hs, smul_smul]⟩

-- The limit of a balanced run with positive factors, at a point of output `u`.
private lemma limit_of_balanced {g : ℝ → ℝ} {η u : ℝ} {a b : ℕ → E} {v w : E} (hv : v ≠ 0)
    (ha0 : a 0 = v) (hb0 : b 0 = v)
    (hstep : ∀ t, a (t + 1) = a t - (η * g ⟪a t, b t⟫) • b t ∧
      b (t + 1) = b t - (η * g ⟪a t, b t⟫) • a t)
    (hpos : ∀ t, η * g ⟪a t, b t⟫ < 1) (hlim : Tendsto a atTop (𝓝 w)) (hw : ⟪w, w⟫ = u) :
    w = (√u / ‖v‖) • v := by
  obtain ⟨-, -, hposrun⟩ := balanced_run ha0 hb0 hstep
  choose s hs0 hsv using hposrun hpos
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hs_eq : ∀ t, s t = ⟪a t, v⟫ / ‖v‖ ^ 2 := by
    intro t
    rw [hsv t, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  set σ := ⟪w, v⟫ / ‖v‖ ^ 2 with hσ
  have hslim : Tendsto s atTop (𝓝 σ) := by
    have h1 : Tendsto (fun t => ⟪a t, v⟫) atTop (𝓝 ⟪w, v⟫) := hlim.inner tendsto_const_nhds
    have h2 := h1.div_const (‖v‖ ^ 2)
    refine h2.congr fun t => ?_
    rw [hs_eq]
  have hw' : w = σ • v := by
    have h1 : Tendsto (fun t => s t • v) atTop (𝓝 (σ • v)) := hslim.smul_const v
    have h2 : Tendsto (fun t => s t • v) atTop (𝓝 w) := hlim.congr fun t => hsv t
    exact tendsto_nhds_unique h2 h1
  have hσ0 : 0 ≤ σ := ge_of_tendsto' hslim fun t => (hs0 t).le
  have hu : (σ * ‖v‖) ^ 2 = u := by
    rw [← hw, hw', real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hσv : σ * ‖v‖ = √u := by
    rw [← hu, Real.sqrt_sq (by positivity)]
  rw [hw']
  congr 1
  field_simp
  linarith [hσv]

/-- **Two gradient descent runs on $\ell(\langle a, b \rangle)$ from balanced starts $(v_1, v_1)$
and $(v_2, v_2)$, $v_1, v_2 \ne 0$, with $\eta \ell'(\langle a_t, b_t \rangle) < 1$ along both runs,
that converge to points of output $u$ end at $(\sqrt u / \|v_i\|) v_i$, and the average of the two
limits has the output $u (1 + \langle v_1, v_2 \rangle / (\|v_1\| \|v_2\|)) / 2$; for a loss with
the unique minimizer $u > 0$ the average is worse than both limits unless $v_1$ and $v_2$ point in
the same direction.** Let $E$ be a real inner product space, let $g$ be a real function on
$\mathbb R$ (the derivative $\ell'$ for gradient descent), let $\eta$ and $u$ be real numbers, and
let $v_1, v_2 \in E$ be nonzero. For $i = 1, 2$, let $(a^i_t)$ and $(b^i_t)$ be sequences in $E$
with $a^i_0 = b^i_0 = v_i$, $a^i_{t+1} = a^i_t - \eta g(\langle a^i_t, b^i_t \rangle) b^i_t$,
$b^i_{t+1} = b^i_t - \eta g(\langle a^i_t, b^i_t \rangle) a^i_t$ and
$\eta g(\langle a^i_t, b^i_t \rangle) < 1$ for every $t$, and assume that $a^i_t \to w_i$ as
$t \to \infty$ with $\langle w_i, w_i \rangle = u$. Let
$c = \langle (w_1 + w_2)/2, (w_1 + w_2)/2 \rangle$. Then:

1. $b^1_t \to w_1$ and $b^2_t \to w_2$;
2. $w_1 = (\sqrt u / \|v_1\|) v_1$ and $w_2 = (\sqrt u / \|v_2\|) v_2$;
3. $c = u (1 + \langle v_1, v_2 \rangle / (\|v_1\| \|v_2\|)) / 2$;
4. for every real function $\ell$ with $\ell(u) < \ell(x)$ for every $x \ne u$, if $u > 0$, then
   $\ell(u) \le \ell(c)$, with equality exactly when $\|v_2\| v_1 = \|v_1\| v_2$.

Source: derived here. -/
theorem averaged_balanced_limits {g : ℝ → ℝ} {η u : ℝ} {a₁ b₁ a₂ b₂ : ℕ → E}
    {v₁ v₂ w₁ w₂ : E} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (ha₁ : a₁ 0 = v₁) (hb₁ : b₁ 0 = v₁) (ha₂ : a₂ 0 = v₂) (hb₂ : b₂ 0 = v₂)
    (hstep₁ : ∀ t, a₁ (t + 1) = a₁ t - (η * g ⟪a₁ t, b₁ t⟫) • b₁ t ∧
      b₁ (t + 1) = b₁ t - (η * g ⟪a₁ t, b₁ t⟫) • a₁ t)
    (hstep₂ : ∀ t, a₂ (t + 1) = a₂ t - (η * g ⟪a₂ t, b₂ t⟫) • b₂ t ∧
      b₂ (t + 1) = b₂ t - (η * g ⟪a₂ t, b₂ t⟫) • a₂ t)
    (hpos₁ : ∀ t, η * g ⟪a₁ t, b₁ t⟫ < 1) (hpos₂ : ∀ t, η * g ⟪a₂ t, b₂ t⟫ < 1)
    (hlim₁ : Tendsto a₁ atTop (𝓝 w₁)) (hlim₂ : Tendsto a₂ atTop (𝓝 w₂))
    (hw₁ : ⟪w₁, w₁⟫ = u) (hw₂ : ⟪w₂, w₂⟫ = u) :
    Tendsto b₁ atTop (𝓝 w₁) ∧ Tendsto b₂ atTop (𝓝 w₂) ∧
      w₁ = (√u / ‖v₁‖) • v₁ ∧ w₂ = (√u / ‖v₂‖) • v₂ ∧
      ⟪(1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂, (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂⟫ =
        u * (1 + ⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖)) / 2 ∧
      ∀ ℓ : ℝ → ℝ, (∀ x, x ≠ u → ℓ u < ℓ x) → 0 < u →
        (ℓ u ≤ ℓ ⟪(1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂, (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂⟫ ∧
          (ℓ ⟪(1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂, (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂⟫ = ℓ u ↔
            ‖v₂‖ • v₁ = ‖v₁‖ • v₂)) := by
  have hb₁a := (balanced_run ha₁ hb₁ hstep₁).1
  have hb₂a := (balanced_run ha₂ hb₂ hstep₂).1
  have hW₁ := limit_of_balanced hv₁ ha₁ hb₁ hstep₁ hpos₁ hlim₁ hw₁
  have hW₂ := limit_of_balanced hv₂ ha₂ hb₂ hstep₂ hpos₂ hlim₂ hw₂
  have hu0 : 0 ≤ u := hw₁ ▸ real_inner_self_nonneg
  have hn₁ : 0 < ‖v₁‖ := norm_pos_iff.2 hv₁
  have hn₂ : 0 < ‖v₂‖ := norm_pos_iff.2 hv₂
  have hmid : ⟪(1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂, (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂⟫ =
      u * (1 + ⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖)) / 2 := by
    have h12 : ⟪w₁, w₂⟫ = u * (⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖)) := by
      have hsq : √u * √u = u := Real.mul_self_sqrt hu0
      rw [hW₁, hW₂, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, div_mul_div_comm,
        hsq]
      ring
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hw₁, hw₂, real_inner_comm w₁ w₂, h12]
    ring
  refine ⟨hlim₁.congr fun t => (hb₁a t).symm, hlim₂.congr fun t => (hb₂a t).symm, hW₁, hW₂,
    hmid, fun ℓ hℓ hu => ?_⟩
  rw [hmid]
  have hcos : u * (1 + ⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖)) / 2 = u ↔ ‖v₂‖ • v₁ = ‖v₁‖ • v₂ := by
    rw [← inner_eq_norm_mul_iff_real]
    have hpos : 0 < ‖v₁‖ * ‖v₂‖ := mul_pos hn₁ hn₂
    constructor
    · intro h
      have h1 : ⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖) = 1 := by
        have := mul_left_cancel₀ hu.ne' (show u * ((1 + ⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖)) / 2) =
          u * 1 by linarith)
        linarith
      rwa [div_eq_one_iff_eq hpos.ne'] at h1
    · intro h
      rw [h, div_self hpos.ne']
      ring
  constructor
  · by_cases hc : u * (1 + ⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖)) / 2 = u
    · rw [hc]
    · exact (hℓ _ hc).le
  · constructor
    · intro heq
      by_contra hne
      exact (hℓ _ (fun h => hne (hcos.1 h))).ne' heq
    · intro h
      rw [hcos.2 h]

end MathlibExt.Analysis.Optimization.AveragedFactoredMinimizers
