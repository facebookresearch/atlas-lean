/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.MirrorDescent
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Deriv

/-!
# Legendre functions

Let $D \subseteq \mathbb{R}^d$ be a nonempty open convex set with closure $\bar D$. We call $F$
*Legendre* on $\bar D$ when it is continuous and strictly convex on $\bar D$, continuously
differentiable on $D$, and the norm of its gradient blows up as $x \in D$ approaches any point of
$\bar D \setminus D$. For $x \in \bar D$ and $y \in D$, its Bregman divergence $D_F(x, y)$ is the
number $F(x) - F(y) - \sum_i (x_i - y_i) \, \partial_i F(y)$, and the set $D^* = \nabla F(D)$ of
the gradients of $F$ at points of $D$ is called the dual space.

Here $F$ is a real function on all of $\mathbb{R}^d$, and the conditions involve only its values on
$\bar D$. The norm on $\mathbb{R}^d$ is the maximum norm $\|v\| = \max_i |v_i|$, which is $0$ when
$d = 0$. The component $\partial_i F(y)$ of the gradient is the value of the Fréchet derivative of
$F$ at $y$ on the $i$-th coordinate vector. When $F$ is not differentiable at $y$, this derivative
is taken to be $0$, and so are all the components, whether or not the ordinary partial derivatives
of $F$ exist at $y$; the expression for $D_F(x, y)$ then reduces to $F(x) - F(y)$.

The results are the following.

* The Fréchet derivative of $F$ at $y$, applied to a vector $v$, is $\sum_i v_i \, \partial_i F(y)$,
  so the Bregman divergence of $F$ with its derivative is the expression above.
* A Legendre function on $\bar D$ stays Legendre when it is changed outside $\bar D$.
* At each point of $\bar D \setminus D$, the gradient of a Legendre function leaves every compact
  subset of $\mathbb{R}^d$ as $x \in D$ approaches the point. Leaving every compact set does not
  depend on the choice of a norm on the finite-dimensional space $\mathbb{R}^d$; no statement about
  the boundary condition for other norms is proved here.
* $D_F(x, y) > 0$ for $x \in \bar D$, $y \in D$ and $x \ne y$.
* The gradient is injective on $D$, so it is a bijection from $D$ onto $D^*$.

## References

* [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed
  Bandit Problems* (§5.2, Definition 5.3, p. 70)][bubeck2012regret]
-/

@[expose] public section

open Filter Topology Set Finset
open MathlibExt.Analysis.Convex.MirrorDescent MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.Analysis.Convex.LegendreFunction

variable {d : ℕ}

/-- **Legendre function.** Let $D \subseteq \mathbb{R}^d$ be a nonempty open convex set with
closure $\bar D$, and let $F$ be a real function on $\mathbb{R}^d$. We say that $F$ is Legendre on
$\bar D$ if it is continuous on $\bar D$, strictly convex on $\bar D$ and continuously
differentiable on $D$, and if $\|\nabla F(x)\| \to +\infty$ as $x \in D$ tends to any point of
$\bar D \setminus D$. Here $\nabla F(x)$, for $x \in D$, is the gradient, the vector of the partial
derivatives of $F$ at $x$, and $\|v\| = \max_i |v_i|$ is the maximum norm, which is $0$ when
$d = 0$.

Source: [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic
Multi-armed Bandit Problems* (§5.2, Definition 5.3, p. 70)][bubeck2012regret]. The source takes
$F$ defined on $\bar D$ only, does not ask $D$ to be nonempty, says that $F$ is strictly convex
without naming the set, and allows any norm on $\mathbb{R}^d$; here $F$ is a function on
$\mathbb{R}^d$, $D$ is nonempty, $F$ is strictly convex on $\bar D$, and the norm is the maximum
norm. -/
structure IsLegendre (F : (Fin d → ℝ) → ℝ) (D : Set (Fin d → ℝ)) : Prop where
  -- The set `D` is open, convex and nonempty.
  isOpen : IsOpen D
  convex : Convex ℝ D
  nonempty : D.Nonempty
  -- `F` is continuous and strictly convex on the closure, and `C¹` on `D`.
  continuousOn : ContinuousOn F (closure D)
  strictConvexOn : StrictConvexOn ℝ (closure D) F
  contDiffOn : ContDiffOn ℝ 1 F D
  -- The norm of the gradient tends to infinity at every boundary point, from inside `D`.
  tendsto_norm_grad : ∀ z ∈ closure D \ D, Tendsto (fun x => ‖grad F x‖) (𝓝[D] z) atTop

/-- **Dual space of a Legendre function.** For a set $D \subseteq \mathbb{R}^d$ and a real function
$F$ on $\mathbb{R}^d$, the dual space $D^*$ is the set $\nabla F(D)$ of the gradients
$\nabla F(x)$, $x \in D$. The components of $\nabla F(x)$ are the values of the Fréchet derivative
of $F$ at $x$ on the coordinate vectors. When $F$ is not differentiable at $x$, this derivative is
taken to be $0$, and so is $\nabla F(x)$, whether or not the ordinary partial derivatives of $F$
exist at $x$.

Source: [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic
Multi-armed Bandit Problems* (§5.2, p. 70)][bubeck2012regret], which defines it when $F$ is
Legendre. -/
noncomputable def dualSpace (F : (Fin d → ℝ) → ℝ) (D : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  grad F '' D

theorem mem_dualSpace {F : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)} {v : Fin d → ℝ} :
    v ∈ dualSpace F D ↔ ∃ x ∈ D, grad F x = v :=
  Iff.rfl

/-- **Derivative and gradient.** For a real function $F$ on $\mathbb{R}^d$, a point $y$ and a
vector $v$, the Fréchet derivative of $F$ at $y$ applied to $v$ is
$\sum_i v_i \, \partial_i F(y)$, where $\partial_i F(y)$ is the value of that derivative on the
$i$-th coordinate vector. When $F$ is not differentiable at $y$, the derivative is taken to be $0$,
and so are all the components $\partial_i F(y)$, whether or not the ordinary partial derivatives
of $F$ exist at $y$; both sides are then $0$. -/
theorem fderiv_apply_eq_sum_mul_grad (F : (Fin d → ℝ) → ℝ) (y v : Fin d → ℝ) :
    fderiv ℝ F y v = ∑ i, v i * grad F y i := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- **Bregman divergence in gradient form.** For a real function $F$ on $\mathbb{R}^d$ and points
$x, y$, the Bregman divergence of $F$ with its Fréchet derivative, at $x$ from the base point $y$,
is $F(x) - F(y) - \sum_i (x_i - y_i) \, \partial_i F(y)$, where $\partial_i F(y)$ is the value of
the derivative of $F$ at $y$ on the $i$-th coordinate vector. When $F$ is not differentiable at
$y$, the derivative is taken to be $0$, and so are all the components $\partial_i F(y)$, whether or
not the ordinary partial derivatives of $F$ exist at $y$; the expression then reduces to
$F(x) - F(y)$.

Source: [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic
Multi-armed Bandit Problems* (§5.2, p. 70)][bubeck2012regret], where this is $D_F(x, y)$ for $F$
Legendre on $\bar D$, $x \in \bar D$ and $y \in D$. -/
theorem bregman_fderiv_eq (F : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) :
    bregman F (fderiv ℝ F) y x = F x - F y - ∑ i, (x i - y i) * grad F y i := by
  rw [bregman, fderiv_apply_eq_sum_mul_grad]
  rfl

namespace IsLegendre

variable {F G : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}

theorem differentiableAt (h : IsLegendre F D) {y : Fin d → ℝ} (hy : y ∈ D) :
    DifferentiableAt ℝ F y :=
  (h.contDiffOn.differentiableOn one_ne_zero y hy).differentiableAt (h.isOpen.mem_nhds hy)

theorem dualSpace_nonempty (h : IsLegendre F D) : (dualSpace F D).Nonempty :=
  h.nonempty.image _

/-- **Only the values on the closure matter.** Write $\bar D$ for the closure of
$D \subseteq \mathbb{R}^d$, and suppose that $F$ is Legendre on $\bar D$. If a real function $G$
on $\mathbb{R}^d$ agrees with $F$ on $\bar D$, then $G$ is Legendre on $\bar D$ as well. -/
theorem congr (h : IsLegendre F D) (hFG : EqOn F G (closure D)) : IsLegendre G D := by
  have hgrad : ∀ x ∈ D, grad G x = grad F x := by
    intro x hx
    have hev : G =ᶠ[𝓝 x] F :=
      Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hx) fun y hy => (hFG (subset_closure hy)).symm
    funext i
    simp only [grad, pderiv, hev.fderiv_eq]
  refine ⟨h.isOpen, h.convex, h.nonempty, h.continuousOn.congr hFG.symm,
    h.strictConvexOn.congr hFG, h.contDiffOn.congr fun x hx => (hFG (subset_closure hx)).symm,
    fun z hz => ?_⟩
  refine (h.tendsto_norm_grad z hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hgrad x hx]

/-- **Boundary condition without a norm.** Write $\bar D$ for the closure of
$D \subseteq \mathbb{R}^d$, and suppose that $F$ is Legendre on $\bar D$. At each point
$z \in \bar D \setminus D$, the gradient $\nabla F(x)$ leaves every compact subset of
$\mathbb{R}^d$ as $x \in D$ tends to $z$. -/
theorem tendsto_grad_cocompact (h : IsLegendre F D) {z : Fin d → ℝ} (hz : z ∈ closure D \ D) :
    Tendsto (grad F) (𝓝[D] z) (cocompact (Fin d → ℝ)) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  exact h.tendsto_norm_grad z hz

end IsLegendre

-- The first-order inequality for a strictly convex function is strict away from the base point:
-- if `f` is strictly convex on `s`, `a, x ∈ s`, `x ≠ a` and `f` is differentiable at `a`, then
-- `f a + f' a (x - a) < f x`.
private theorem add_fderiv_lt_of_strictConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {a x : E} (hf : StrictConvexOn ℝ s f) (ha : a ∈ s)
    (hx : x ∈ s) (hxa : x ≠ a) (hfd : DifferentiableAt ℝ f a) :
    f a + fderiv ℝ f a (x - a) < f x := by
  set g : ℝ → ℝ := fun t => f (a + t • (x - a)) with hg_def
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (x - a) ∈ s := by
    intro t ht
    have := hf.1 ha hx (sub_nonneg.2 ht.2) ht.1 (by ring)
    rwa [show (1 - t) • a + t • x = a + t • (x - a) by module] at this
  have hsub : x - a ≠ 0 := sub_ne_zero.2 hxa
  have hg : StrictConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc 0 1, fun t ht u hu htu α β hα hβ hαβ => ?_⟩
    have hne : a + t • (x - a) ≠ a + u • (x - a) := by
      intro heq
      apply htu
      have h0 : (t - u) • (x - a) = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.2 (add_left_cancel heq)
      exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hsub)
    have key := hf.2 (hmem t ht) (hmem u hu) hne hα hβ hαβ
    have hpt : a + (α • t + β • u) • (x - a) = α • (a + t • (x - a)) + β • (a + u • (x - a)) := by
      rw [smul_eq_mul, smul_eq_mul, add_smul, mul_smul, mul_smul, smul_add, smul_add]
      rw [show α • a + α • t • (x - a) + (β • a + β • u • (x - a)) =
        (α + β) • a + (α • t • (x - a) + β • u • (x - a)) by module, hαβ, one_smul]
    simp only [hg_def]
    rw [hpt]
    exact key
  have hpath : HasDerivAt (fun t : ℝ => a + t • (x - a)) (x - a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - a)).const_add a
  have hf0 : HasFDerivAt f (fderiv ℝ f a) (a + (0 : ℝ) • (x - a)) := by
    simpa using hfd.hasFDerivAt
  have hderiv : HasDerivAt g (fderiv ℝ f a (x - a)) 0 := by
    simpa [Function.comp_def, hg_def] using (hf0.comp (0 : ℝ) hpath.hasFDerivAt).hasDerivAt
  have hlt := hg.lt_slope_of_hasDerivAt (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ zero_lt_one hderiv
  rw [slope_def_field] at hlt
  simp only [hg_def, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hlt
  linarith

namespace IsLegendre

variable {F : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}

/-- **Positivity of the Bregman divergence.** Write $\bar D$ for the closure of
$D \subseteq \mathbb{R}^d$, and suppose that $F$ is Legendre on $\bar D$. For $x \in \bar D$ and
$y \in D$ with $x \ne y$, the Bregman divergence $D_F(x, y)$, the number
$F(x) - F(y) - \sum_i (x_i - y_i) \, \partial_i F(y)$, is positive.

Source: [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic
Multi-armed Bandit Problems* (§5.2, p. 70)][bubeck2012regret], which notes that it follows from
the definition. -/
theorem bregman_pos (h : IsLegendre F D) {x y : Fin d → ℝ} (hx : x ∈ closure D) (hy : y ∈ D)
    (hxy : x ≠ y) : 0 < bregman F (fderiv ℝ F) y x := by
  have := add_fderiv_lt_of_strictConvexOn h.strictConvexOn (subset_closure hy) hx hxy
    (h.differentiableAt hy)
  rw [bregman]
  linarith

/-- **Injectivity of the gradient.** Write $\bar D$ for the closure of $D \subseteq \mathbb{R}^d$,
and suppose that $F$ is Legendre on $\bar D$. If $x, y \in D$ and $\nabla F(x) = \nabla F(y)$,
then $x = y$. -/
theorem injOn_grad (h : IsLegendre F D) : InjOn (grad F) D := by
  intro x hx y hy hxy
  by_contra hne
  have hL : fderiv ℝ F x = fderiv ℝ F y := by
    ext v
    rw [fderiv_apply_eq_sum_mul_grad, fderiv_apply_eq_sum_mul_grad, hxy]
  have h1 := h.bregman_pos (subset_closure hx) hy hne
  have h2 := h.bregman_pos (subset_closure hy) hx (Ne.symm hne)
  rw [bregman] at h1 h2
  rw [hL, show y - x = -(x - y) by abel, map_neg] at h2
  linarith

/-- **The gradient maps the domain onto the dual space.** Write $\bar D$ for the closure of
$D \subseteq \mathbb{R}^d$, and suppose that $F$ is Legendre on $\bar D$. The gradient $\nabla F$ is
a bijection from $D$ onto the dual space $D^* = \nabla F(D)$.

Source: [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic
Multi-armed Bandit Problems* (§5.2, p. 70)][bubeck2012regret], which states that the gradient
maps $D$ to $D^*$ and has an inverse there. -/
theorem bijOn_grad (h : IsLegendre F D) : BijOn (grad F) D (dualSpace F D) :=
  h.injOn_grad.bijOn_image

end IsLegendre

end MathlibExt.Analysis.Convex.LegendreFunction
