/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import MathlibExt.Complexity.RelabelingOrbitProjection
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging over a group under invariant nonnegative weights does not raise a convex risk

A finite group $G$ acts on a finite set of inputs, and real weights $P(x, y)$ on the pairs of an
input and a label, the labels in a finite set, are unchanged by the group: $P(g x, y) = P(x, y)$ for
all $g$, $x$ and $y$. For the law of an input $X$ and a label $Y$, this says that $(gX, Y)$ has the
law of $(X, Y)$ for every $g$. The risk of a real predictor $f$ for a loss $\ell$ is
$R(f) = \sum_{x, y} P(x, y) \ell(f(x), y)$, and $f$ is replaced by its average over the group,
$\bar f(x) = \frac1{|G|} \sum_g f(g x)$, which is invariant. For the squared loss against real
values $v(y)$ of the labels, the squared risk of $f$ equals that of $\bar f$ plus the sum, weighted
by $P$, of the variance of $f$ on the orbits. For nonnegative weights and every loss convex in the
prediction, the risk of $\bar f$ is at most that of $f$.

* `expect_smul_eq`: the average $\bar f$ is invariant, $\bar f(h x) = \bar f(x)$.
* `sq_risk_eq_add`: for the squared loss,
  $R(f) = R(\bar f) + \sum_{x, y} P(x, y) \frac1{|G|} \sum_g (f(g x) - \bar f(x))^2$.
* `risk_expect_le`: for nonnegative weights and a loss convex in the prediction for every label,
  $R(\bar f) \le R(f)$.

**Reading.** For an input uniform on $\{-1, 1\}$, the label value $0$, the group $\{\pm 1\}$ acting
by multiplication and $f(x) = x$: the squared risk of $f$ is $1$, that of its average is $0$, and
the mean variance of $f$ on the orbits is $1$ (test).

## References

* S. Chen, E. Dobriban and J. H. Lee, *A group-theoretic framework for data augmentation*, Journal
  of Machine Learning Research 21 (2020).
-/

@[expose] public section

namespace Cslib.MachineLearning.GroupAveraging

open Finset
open scoped BigOperators

variable {G X Y : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X] [Fintype Y]

omit [Fintype X] in
/-- **The average of a predictor over a finite group is invariant.** Let a finite group $G$ act on a
set of inputs and let $f$ be a real predictor. Then
$\bar f(x) = \frac1{|G|} \sum_g f(g x)$ satisfies $\bar f(h x) = \bar f(x)$ for every $h \in G$
and every input $x$.

Source: in substance, S. Chen, E. Dobriban and J. H. Lee, *A group-theoretic framework for data
augmentation*, Journal of Machine Learning Research 21 (2020); derived here: this statement. -/
theorem expect_smul_eq (f : X → ℝ) (h : G) (x : X) :
    𝔼 g : G, f (g • h • x) = 𝔼 g : G, f (g • x) := by
  -- the invariance of the average of `k ↦ f (k • x)` for the action of `G` on itself, at `(h, 1)`
  have hinv := (MathlibExt.Combinatorics.relabeling_orbit_projection (G := G) (X := G)
    fun k => f (k • x)).1 h 1
  simpa only [smul_eq_mul, mul_one, mul_smul] using hinv

omit [Fintype G] in
-- the risk of a translated predictor is the risk of the predictor, by the invariance of the law
private lemma sum_smul_eq {P : X → Y → ℝ} (hP : ∀ (g : G) x y, P (g • x) y = P x y) (F : X → Y → ℝ)
    (g : G) : ∑ x, ∑ y, P x y * F (g • x) y = ∑ x, ∑ y, P x y * F x y := by
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun x => ?_
  refine sum_congr rfl fun y _ => ?_
  simp [hP]

omit [Fintype X] in
-- the mean squared distance of the values on an orbit to a number is the squared distance of their
-- mean plus their spread: the squared-distance part of the orbit projection for the action of `G`
-- on itself, with a constant target
private lemma expect_sq_sub (f : X → ℝ) (x : X) (c : ℝ) :
    𝔼 g : G, (f (g • x) - c) ^ 2 =
      (𝔼 g : G, f (g • x) - c) ^ 2 + 𝔼 g : G, (f (g • x) - 𝔼 g' : G, f (g' • x)) ^ 2 := by
  have h := MathlibExt.Combinatorics.relabeling_orbit_projection (G := G) (X := G)
    fun k => f (k • x)
  dsimp only at h
  have hA : ∀ k : G, 𝔼 g : G, f ((g • k) • x) = 𝔼 g : G, f (g • x) := fun k => by
    simpa only [smul_eq_mul, mul_one] using h.1 k 1
  have hsq := (h.2.1 (fun _ => c) fun _ _ => rfl).1
  simp only [hA, Fintype.expect_const] at hsq
  rw [hsq, add_comm]

/-- **For real weights unchanged by a finite group and the squared loss, the risk of a predictor is
the risk of its average over the group plus the weighted variance of the predictor on the orbits.**
Let a finite group $G$ act on a finite set of inputs, and let $P(x, y)$ be real weights on the pairs
of an input and a label, the labels in a finite set, unchanged by the group: $P(g x, y) = P(x, y)$
for all $g$, $x$ and $y$; for the law of an input $X$ and a label $Y$, this says that $(gX, Y)$ has
the law of $(X, Y)$. Let $v(y)$ be real values of the labels, $f$ a real predictor and
$\bar f(x) = \frac1{|G|} \sum_g f(g x)$. Then

$$
\sum_{x, y} P(x, y) (f(x) - v(y))^2 = \sum_{x, y} P(x, y) (\bar f(x) - v(y))^2 +
\sum_{x, y} P(x, y) \frac1{|G|} \sum_g (f(g x) - \bar f(x))^2.
$$

Source: in substance, S. Chen, E. Dobriban and J. H. Lee, *A group-theoretic framework for data
augmentation*, Journal of Machine Learning Research 21 (2020); derived here: this identity for real
weights, on finite sets. -/
theorem sq_risk_eq_add {P : X → Y → ℝ} (hP : ∀ (g : G) x y, P (g • x) y = P x y) (v : Y → ℝ)
    (f : X → ℝ) :
    ∑ x, ∑ y, P x y * (f x - v y) ^ 2 = ∑ x, ∑ y, P x y * (𝔼 g : G, f (g • x) - v y) ^ 2 +
      ∑ x, ∑ y, P x y * 𝔼 g : G, (f (g • x) - 𝔼 g' : G, f (g' • x)) ^ 2 := by
  -- the risk of `f` is the mean over the group of the risks of its translates
  have hmean : ∑ x, ∑ y, P x y * (f x - v y) ^ 2 =
      𝔼 g : G, ∑ x, ∑ y, P x y * (f (g • x) - v y) ^ 2 := by
    simp only [sum_smul_eq hP (fun x y => (f x - v y) ^ 2), Fintype.expect_const]
  rw [hmean, Finset.expect_sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.expect_sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_expect, expect_sq_sub f x (v y), mul_add]

/-- **For nonnegative weights unchanged by a finite group and a loss convex in the prediction,
averaging a predictor over the group does not increase its risk.** Let a finite group $G$ act on a
finite set of inputs, and let $P(x, y) \ge 0$ be weights on the pairs of an input and a label, the
labels in a finite set, unchanged by the group: $P(g x, y) = P(x, y)$ for all $g$, $x$ and $y$; for
the law of an input $X$ and a label $Y$, this says that $(gX, Y)$ has the law of $(X, Y)$. Let
$\ell(u, y)$ be a loss convex in the real prediction $u$ for every label $y$, $f$ a real predictor
and $\bar f(x) = \frac1{|G|} \sum_g f(g x)$. Then
$\sum_{x, y} P(x, y) \ell(\bar f(x), y) \le \sum_{x, y} P(x, y) \ell(f(x), y)$.

Source: in substance, S. Chen, E. Dobriban and J. H. Lee, *A group-theoretic framework for data
augmentation*, Journal of Machine Learning Research 21 (2020); derived here: this statement on
finite sets. -/
theorem risk_expect_le {P : X → Y → ℝ} (hP0 : ∀ x y, 0 ≤ P x y)
    (hP : ∀ (g : G) x y, P (g • x) y = P x y) {ℓ : ℝ → Y → ℝ}
    (hℓ : ∀ y, ConvexOn ℝ Set.univ fun u => ℓ u y) (f : X → ℝ) :
    ∑ x, ∑ y, P x y * ℓ (𝔼 g : G, f (g • x)) y ≤ ∑ x, ∑ y, P x y * ℓ (f x) y := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  -- Jensen's inequality at every input
  have hjensen : ∀ x y, ℓ (𝔼 g : G, f (g • x)) y ≤ 𝔼 g : G, ℓ (f (g • x)) y := by
    intro x y
    have h := (hℓ y).map_sum_le (t := (univ : Finset G)) (w := fun _ => (Fintype.card G : ℝ)⁻¹)
      (p := fun g => f (g • x)) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hG.ne'])
      fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul, ← mul_sum] at h
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, card_univ, div_eq_inv_mul,
      div_eq_inv_mul]
    exact h
  -- the risk of `f` is the mean over the group of the risks of its translates
  have hmean : ∑ x, ∑ y, P x y * ℓ (f x) y = 𝔼 g : G, ∑ x, ∑ y, P x y * ℓ (f (g • x)) y := by
    simp only [sum_smul_eq hP (fun x y => ℓ (f x) y), Fintype.expect_const]
  rw [hmean, Finset.expect_sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [Finset.expect_sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (hjensen x y) (hP0 x y)

end Cslib.MachineLearning.GroupAveraging
