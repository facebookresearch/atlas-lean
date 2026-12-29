/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.FirstOrderCondition
public import MathlibExt.Analysis.Convex.MirrorDescent
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Rate of the Bregman gradient method under relative smoothness

For a function `ω` with derivative selection `ω'` and Bregman divergence
`V_y(x) = ω x - ω y - ω'(y) (x - y)` (`MathlibExt.Analysis.Convex.MirrorDescent.bregman`), the
Bregman gradient method for a function `f` with derivative selection `f'` and a constant `γ` takes
`x_{t+1}` to minimize `u ↦ f(x_t) + f'(x_t) (u - x_t) + γ V_{x_t}(u)` over a set `X`. The module
bounds the values of the iterates when `ω` and `f` are convex on `X` with derivatives `ω'(x)` and
`f'(x)` at every `x ∈ X`, `γ ≥ 0`, and `f` is smooth relative to `ω`:
`f x ≤ f y + f'(y) (x - y) + γ V_y(x)` for every `x ∈ X` and every `y` in a subset of `X` that holds
the iterates.

* `bregman_gradient_method_rate_of_subset`: on a real normed space, the values decrease, and for
  every `u ∈ X` and every `N`, `∑_{t=1}^N (f(x_t) - f(u)) ≤ γ V_{x_0}(u)`, so
  `f(x_N) - f(u) ≤ γ V_{x_0}(u) / N` when `N ≥ 1`.
* `bregman_gradient_method_rate`: on a nonempty compact convex `X ⊆ ℝⁿ`, with `γ > 0`, the
  derivatives `Dω` and `Df`, the smoothness inequality for `y` in the relative interior of `X`
  (Mathlib's `intrinsicInterior`) and `u` a minimizer of `f` over `X`: the decrease, and for
  `N ≥ 1` the sum bound and the rate.

Method: the optimality criterion of each step, the three-point identity, and telescoping.

Related: `MathlibExt.Analysis.Convex.MirrorDescent.bregman_prox_step_le`,
`MathlibExt.Analysis.Convex.MirrorDescent.mirror_descent_sum_le`,
`MathlibExt.Analysis.Convex.MirrorProx.mirror_prox_average_le`.
-/

public section

namespace MathlibExt.Analysis.Convex.BregmanGradientMethod

open MathlibExt.Analysis.Convex.MirrorDescent (bregman bregman_three_point)
open MathlibExt.Analysis.Convex.FirstOrderCondition
  (add_fderiv_le_of_convexOn isMinOn_iff_forall_fderiv_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the method, for convex `ω` and `f` on `X` with derivatives `ω'` and `f'` on `X`,
`γ ≥ 0` and `y, z ∈ X`: if `z` minimizes the model `u ↦ f(y) + f'(y) (u - y) + γ V_y(u)` over `X`
and the smoothness inequality holds at `(z, y)`, then `f(z) ≤ f(u) + γ (V_y(u) - V_z(u))` for every
`u ∈ X`. -/
private theorem step_le {X : Set E} {ω f : E → ℝ} {ω' f' : E → E →L[ℝ] ℝ} {γ : ℝ}
    (hω : ConvexOn ℝ X ω) (hω' : ∀ x ∈ X, HasFDerivAt ω (ω' x) x) (hf : ConvexOn ℝ X f)
    (hf' : ∀ x ∈ X, HasFDerivAt f (f' x) x) (hγ : 0 ≤ γ) {y z : E} (hy : y ∈ X) (hz : z ∈ X)
    (hsmooth : f z ≤ f y + f' y (z - y) + γ * bregman ω ω' y z)
    (hmin : IsMinOn (fun u => f y + f' y (u - y) + γ * bregman ω ω' y u) X z) {u : E}
    (hu : u ∈ X) : f z ≤ f u + γ * (bregman ω ω' y u - bregman ω ω' z u) := by
  -- The model is `γ ω` plus an affine function, hence convex on `X`.
  have hconv : ConvexOn ℝ X fun u => f y + f' y (u - y) + γ * bregman ω ω' y u := by
    have h := ((hω.smul hγ).add ((f' y - γ • ω' y).toLinearMap.convexOn hω.1)).add_const
      (f y - f' y y - γ * ω y + γ * ω' y y)
    refine h.congr fun v _ => ?_
    simp only [bregman, Pi.add_apply, smul_eq_mul, ContinuousLinearMap.coe_coe, sub_apply,
      smul_apply, map_sub]
    ring
  -- Its derivative at `z` is `f'(y) + γ (ω'(z) - ω'(y))`.
  have hderiv : HasFDerivAt (fun u => f y + f' y (u - y) + γ * bregman ω ω' y u)
      (f' y + γ • (ω' z - ω' y)) z := by
    have h := (((f' y - γ • ω' y).hasFDerivAt).add ((hω' z hz).const_mul γ)).const_add
      (f y - f' y y - γ * ω y + γ * ω' y y)
    convert h using 1
    · funext v
      simp only [bregman, Pi.add_apply, smul_eq_mul, sub_apply, smul_apply, map_sub]
      ring
    · ext v
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring
  have hopt := (isMinOn_iff_forall_fderiv_nonneg hconv hz hderiv).1 hmin u hu
  rw [add_apply, smul_apply, smul_eq_mul, ← bregman_three_point ω ω' y z u] at hopt
  have hfirst := add_fderiv_le_of_convexOn hf hy hu (hf' y hy)
  have hlin : f' y (z - y) = f' y (u - y) - f' y (u - z) := by
    rw [← map_sub]
    congr 1
    abel
  rw [hlin] at hsmooth
  nlinarith

/-- **The Bregman gradient method under relative smoothness, for every comparison point.** Let
$E$ be a real normed space, $X \subseteq E$, and let $\omega$ and $f$ be convex on $X$ with
derivatives $\omega'(x)$ and $f'(x)$ at every $x \in X$; write
$V_y(x) = \omega(x) - \omega(y) - \omega'(y)(x - y)$. Let $\gamma \ge 0$ and $S \subseteq X$ with
$f(x) \le f(y) + f'(y)(x - y) + \gamma V_y(x)$ for all $x \in X$ and $y \in S$. Let
$x_0, x_1, x_2, \ldots \in S$, each $x_{t+1}$ minimizing
$u \mapsto f(x_t) + f'(x_t)(u - x_t) + \gamma V_{x_t}(u)$ over $X$. Then $f(x_{t+1}) \le f(x_t)$
for every $t \ge 0$, and for every $u \in X$ and every $N \ge 0$,
$\sum_{t=1}^{N} (f(x_t) - f(u)) \le \gamma V_{x_0}(u)$, and
$f(x_N) - f(u) \le \gamma V_{x_0}(u) / N$ if $N \ge 1$.

Source: derived here. -/
theorem bregman_gradient_method_rate_of_subset {X S : Set E} {ω f : E → ℝ}
    {ω' f' : E → E →L[ℝ] ℝ} {γ : ℝ} (hω : ConvexOn ℝ X ω)
    (hω' : ∀ x ∈ X, HasFDerivAt ω (ω' x) x) (hf : ConvexOn ℝ X f)
    (hf' : ∀ x ∈ X, HasFDerivAt f (f' x) x) (hγ : 0 ≤ γ) (hS : S ⊆ X)
    (hsmooth : ∀ x ∈ X, ∀ y ∈ S, f x ≤ f y + f' y (x - y) + γ * bregman ω ω' y x)
    {x : ℕ → E} (hx : ∀ t, x t ∈ S)
    (hstep : ∀ t, IsMinOn (fun u => f (x t) + f' (x t) (u - x t) + γ * bregman ω ω' (x t) u) X
      (x (t + 1))) :
    (∀ t, f (x (t + 1)) ≤ f (x t)) ∧
      ∀ u ∈ X, ∀ N : ℕ,
        ∑ t ∈ Finset.Icc 1 N, (f (x t) - f u) ≤ γ * bregman ω ω' (x 0) u ∧
          (1 ≤ N → f (x N) - f u ≤ γ * bregman ω ω' (x 0) u / N) := by
  have hX (t : ℕ) : x t ∈ X := hS (hx t)
  -- The divergence is nonnegative on `X`, by the first-order condition for `ω`.
  have hV {y v : E} (hy : y ∈ X) (hv : v ∈ X) : 0 ≤ bregman ω ω' y v := by
    have := add_fderiv_le_of_convexOn hω hy hv (hω' y hy)
    simp only [bregman]
    linarith
  have hstep' (t : ℕ) {u : E} (hu : u ∈ X) :
      f (x (t + 1)) ≤ f u + γ * (bregman ω ω' (x t) u - bregman ω ω' (x (t + 1)) u) :=
    step_le hω hω' hf hf' hγ (hX t) (hX (t + 1)) (hsmooth _ (hX (t + 1)) _ (hx t)) (hstep t) hu
  have hdec (t : ℕ) : f (x (t + 1)) ≤ f (x t) := by
    have h := hstep' t (hX t)
    have h0 : bregman ω ω' (x t) (x t) = 0 := by simp [bregman]
    have h1 := hV (hX (t + 1)) (hX t)
    rw [h0] at h
    nlinarith
  refine ⟨hdec, fun u hu N => ?_⟩
  -- Summing the steps telescopes.
  have hsum (N : ℕ) : ∑ t ∈ Finset.Icc 1 N, (f (x t) - f u) ≤
      γ * (bregman ω ω' (x 0) u - bregman ω ω' (x N) u) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have := hstep' N hu
      nlinarith
  have hbound : ∑ t ∈ Finset.Icc 1 N, (f (x t) - f u) ≤ γ * bregman ω ω' (x 0) u := by
    have := hsum N
    have := mul_nonneg hγ (hV (hX N) hu)
    nlinarith
  refine ⟨hbound, fun hN => ?_⟩
  -- The last value is the smallest, by the monotonicity of the values.
  have hanti : Antitone fun t => f (x t) := antitone_nat_of_succ_le hdec
  have hle : ∑ t ∈ Finset.Icc 1 N, (f (x N) - f u) ≤ ∑ t ∈ Finset.Icc 1 N, (f (x t) - f u) :=
    Finset.sum_le_sum fun t ht => by
      have := hanti (Finset.mem_Icc.1 ht).2
      linarith
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hle
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hNpos]
  push_cast at hle
  nlinarith

/-- **Rate of the Bregman gradient method under relative smoothness.** Let
$X \subseteq \mathbb{R}^n$ be a nonempty compact convex set and $X^o$ its relative interior. Let
$\omega$ and $f$ be convex on $X$ and differentiable at every point of $X$, with derivatives
$D\omega$ and $Df$, and let
$V_y(x) = \omega(x) - \omega(y) - D\omega(y)(x - y)$. Let $\gamma > 0$ with
$f(x) \le f(y) + Df(y)(x - y) + \gamma V_y(x)$ for all $x \in X$ and $y \in X^o$. Let
$x_0, x_1, x_2, \ldots \in X^o$, each $x_{t+1}$ minimizing
$u \mapsto f(x_t) + Df(x_t)(u - x_t) + \gamma V_{x_t}(u)$ over $X$, and let $x^\star$ minimize $f$
over $X$. Then:

1. $f(x_{t+1}) \le f(x_t)$ for every $t \ge 0$;
2. for every $N \ge 1$, $\sum_{t=1}^{N} (f(x_t) - f(x^\star)) \le \gamma V_{x_0}(x^\star)$, and
   hence $f(x_N) - f(x^\star) \le \gamma V_{x_0}(x^\star) / N$.

The conclusion holds without the compactness of $X$, and with any point of $X$ in place of
$x^\star$; the nonemptiness and the convexity of $X$ follow from the other hypotheses. It is the
case of `bregman_gradient_method_rate_of_subset` in which the smoothness inequality is required on
the relative interior.

Source: Derived here from the [rate of the Bregman gradient method under relative smoothness](https://github.com/facebookresearch/atlas-lean/blob/349c2bc31265865278d84425488faf534050b932/graph/roadmap/Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-gradient-method-relative-smoothness-rate.md). -/
theorem bregman_gradient_method_rate {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (_hne : X.Nonempty) (_hcompact : IsCompact X) (_hconvex : Convex ℝ X)
    {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : ConvexOn ℝ X ω)
    (hωd : ∀ x ∈ X, DifferentiableAt ℝ ω x) (hf : ConvexOn ℝ X f)
    (hfd : ∀ x ∈ X, DifferentiableAt ℝ f x) {γ : ℝ} (hγ : 0 < γ)
    (hsmooth : ∀ x ∈ X, ∀ y ∈ intrinsicInterior ℝ X,
      f x ≤ f y + fderiv ℝ f y (x - y) + γ * bregman ω (fderiv ℝ ω) y x)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : ∀ t, x t ∈ intrinsicInterior ℝ X)
    (hstep : ∀ t, IsMinOn
      (fun u => f (x t) + fderiv ℝ f (x t) (u - x t) + γ * bregman ω (fderiv ℝ ω) (x t) u) X
      (x (t + 1)))
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : xstar ∈ X) (_hmin : IsMinOn f X xstar) :
    (∀ t, f (x (t + 1)) ≤ f (x t)) ∧
      ∀ N : ℕ, 1 ≤ N →
        ∑ t ∈ Finset.Icc 1 N, (f (x t) - f xstar) ≤ γ * bregman ω (fderiv ℝ ω) (x 0) xstar ∧
          f (x N) - f xstar ≤ γ * bregman ω (fderiv ℝ ω) (x 0) xstar / N := by
  obtain ⟨hdec, hrate⟩ := bregman_gradient_method_rate_of_subset hω
    (fun x hx => (hωd x hx).hasFDerivAt) hf (fun x hx => (hfd x hx).hasFDerivAt) hγ.le
    intrinsicInterior_subset hsmooth hx hstep
  exact ⟨hdec, fun N hN => ⟨(hrate xstar hxstar N).1, (hrate xstar hxstar N).2 hN⟩⟩

end MathlibExt.Analysis.Convex.BregmanGradientMethod
