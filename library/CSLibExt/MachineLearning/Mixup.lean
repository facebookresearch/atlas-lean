/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixup for least squares with an intercept has the same best predictors as least squares

A data set has $n \ge 1$ examples $(x_k, y_k)$, with inputs in a real vector space and real
labels, and a predictor $f$ is affine: $f(t a + (1 - t) b) = t f(a) + (1 - t) f(b)$ for all inputs
and every real $t$. Mixup trains with the squared loss on mixed examples
$(\lambda x_k + (1 - \lambda) x_l, \lambda y_k + (1 - \lambda) y_l)$, where the two indices $k$ and
$l$ are drawn uniformly and independently ($l = k$ allowed) and $\lambda$ is drawn independently of
them, from a law with finitely many values $\lambda_j$ of weights $w_j \ge 0$ and total $1$. Let
$r_k = f(x_k) - y_k$ be the residuals and $s = 2 \sum_j w_j \lambda_j (1 - \lambda_j)$, which is at
most $1/2$. The mixup loss is $(1 - s)$ times the mean squared residual plus $s$ times the squared
mean residual. For a class of affine predictors closed under adding constants, mixup and least
squares therefore have the same best predictors.

* `mixupLoss`: the mixup loss.
* `mixupLoss_eq`: for an affine predictor, the mixup loss is
  $(1 - s) \frac1n \sum_k r_k^2 + s \left(\frac1n \sum_k r_k\right)^2$.
* `mixupCoeff_le`: $s \le 1/2$, and $s \ge 0$ when every $\lambda_j$ lies in $[0, 1]$.
* `isMin_mixupLoss_iff`: for a class of affine predictors closed under adding constants, a
  predictor of the class has the least mixup loss in the class exactly when it has the least mean
  squared residual.

**Reading.** Through the origin, with the inputs $1$ and $2$, the labels $1$ and $1$, and
$\lambda = 1/2$ with weight $2/3$ and $\lambda \in \{0, 1\}$ with weight $1/6$ each, so that
$s = 1/3$, least squares chooses the slope $3/5$ and mixup the slope $18/29$ (tests).

## References

* H. Zhang, M. Cisse, Y. N. Dauphin and D. Lopez-Paz, *mixup: Beyond empirical risk minimization*,
  ICLR 2018.
* L. Carratino, M. Cissé, R. Jenatton and J.-P. Vert, *On mixup regularization*, Journal of Machine
  Learning Research 23 (2022).
-/

@[expose] public section

namespace Cslib.MachineLearning.Mixup

open Finset
open scoped BigOperators

variable {E ι Λ : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Fintype Λ]

/-- **The mixup loss.** For examples $(x_k, y_k)$ indexed by a finite set, with inputs in a real
vector space and real labels, a law of the mixing weight $\lambda$ with finitely many values
$\lambda_j$ of weights $w_j$, and a real predictor $f$, the value

$$
\sum_j w_j \frac1{n^2} \sum_{k, l} \left(f(\lambda_j x_k + (1 - \lambda_j) x_l) -
(\lambda_j y_k + (1 - \lambda_j) y_l)\right)^2,
$$

the mean squared loss on a mixed example when the indices $k$ and $l$ are uniform and independent
and $\lambda$ is independent of them; $n$ is the number of examples.

Source: in substance, the mixup objective of H. Zhang, M. Cisse, Y. N. Dauphin and D. Lopez-Paz,
*mixup: Beyond empirical risk minimization*, ICLR 2018, for the squared loss; written here as
notation. -/
noncomputable def mixupLoss (w lam : Λ → ℝ) (x : ι → E) (y : ι → ℝ) (f : E → ℝ) : ℝ :=
  ∑ j, w j * 𝔼 k, 𝔼 l,
    (f (lam j • x k + (1 - lam j) • x l) - (lam j * y k + (1 - lam j) * y l)) ^ 2

-- the mean over pairs of a squared mixed residual
private lemma expect_mix_sq [Nonempty ι] (r : ι → ℝ) (t : ℝ) :
    𝔼 k, 𝔼 l, (t * r k + (1 - t) * r l) ^ 2 =
      (1 - 2 * (t * (1 - t))) * 𝔼 k, r k ^ 2 + 2 * (t * (1 - t)) * (𝔼 k, r k) ^ 2 := by
  have h : ∀ k l, (t * r k + (1 - t) * r l) ^ 2 =
      t ^ 2 * r k ^ 2 + 2 * t * (1 - t) * r k * r l + (1 - t) ^ 2 * r l ^ 2 := fun k l => by ring
  simp only [h, Finset.expect_add_distrib, Fintype.expect_const]
  rw [← Finset.mul_expect, ← Finset.mul_expect]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]
  ring

/-- **For an affine predictor, the mixup loss is $(1 - s)$ times the mean squared residual plus $s$
times the squared mean residual, where $s = 2 \sum_j w_j \lambda_j (1 - \lambda_j)$.** Let
$n \ge 1$ examples $(x_k, y_k)$ have inputs in a real vector space and real labels, let the mixing
weight take finitely many values $\lambda_j$ with weights $w_j$ of total $1$, and let $f$ be an
affine predictor: $f(t a + (1 - t) b) = t f(a) + (1 - t) f(b)$ for all inputs and every real $t$.
With the residuals $r_k = f(x_k) - y_k$, the mixup loss of $f$ is
$(1 - s) \frac1n \sum_k r_k^2 + s \left(\frac1n \sum_k r_k\right)^2$.

Source: in substance, L. Carratino, M. Cissé, R. Jenatton and J.-P. Vert, *On mixup
regularization*, Journal of Machine Learning Research 23 (2022); derived here. -/
theorem mixupLoss_eq [Nonempty ι] {w : Λ → ℝ} (hw1 : ∑ j, w j = 1) (lam : Λ → ℝ) (x : ι → E)
    (y : ι → ℝ) {f : E → ℝ}
    (hf : ∀ a b : E, ∀ t : ℝ, f (t • a + (1 - t) • b) = t * f a + (1 - t) * f b) :
    mixupLoss w lam x y f =
      (1 - 2 * ∑ j, w j * (lam j * (1 - lam j))) * 𝔼 k, (f (x k) - y k) ^ 2 +
        2 * (∑ j, w j * (lam j * (1 - lam j))) * (𝔼 k, (f (x k) - y k)) ^ 2 := by
  -- the residual of a mixed example is the mixture of the residuals
  have hres : ∀ t k l, f (t • x k + (1 - t) • x l) - (t * y k + (1 - t) * y l) =
      t * (f (x k) - y k) + (1 - t) * (f (x l) - y l) := fun t k l => by
    rw [hf]
    ring
  simp only [mixupLoss, hres, expect_mix_sq]
  have h : ∀ j, w j * ((1 - 2 * (lam j * (1 - lam j))) * 𝔼 k, (f (x k) - y k) ^ 2 +
      2 * (lam j * (1 - lam j)) * (𝔼 k, (f (x k) - y k)) ^ 2) =
      w j * 𝔼 k, (f (x k) - y k) ^ 2 + (w j * (lam j * (1 - lam j))) *
        (2 * (𝔼 k, (f (x k) - y k)) ^ 2 - 2 * 𝔼 k, (f (x k) - y k) ^ 2) := fun j => by ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hw1]
  ring

/-- **The coefficient $s = 2 \sum_j w_j \lambda_j (1 - \lambda_j)$ of mixup is at most $1/2$, and
nonnegative when every $\lambda_j$ lies in $[0, 1]$.** Let the mixing weight take finitely many
real values $\lambda_j$ with weights $w_j \ge 0$ of total $1$. Then
$2 \sum_j w_j \lambda_j (1 - \lambda_j) \le 1/2$, since $\lambda (1 - \lambda) \le 1/4$ for every
real $\lambda$; if moreover $0 \le \lambda_j \le 1$ for every $j$, this coefficient is at least $0$.

Source: derived here. -/
theorem mixupCoeff_le {w : Λ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (lam : Λ → ℝ) :
    2 * ∑ j, w j * (lam j * (1 - lam j)) ≤ 1 / 2 ∧
      ((∀ j, 0 ≤ lam j ∧ lam j ≤ 1) → 0 ≤ 2 * ∑ j, w j * (lam j * (1 - lam j))) := by
  refine ⟨?_, fun hlam => ?_⟩
  · have h : ∑ j, w j * (lam j * (1 - lam j)) ≤ ∑ j, w j * (1 / 4) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (lam j - 1 / 2)]) (hw0 j)
    rw [← Finset.sum_mul, hw1] at h
    linarith
  · have h : 0 ≤ ∑ j, w j * (lam j * (1 - lam j)) := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw0 j) (mul_nonneg (hlam j).1 (by linarith [(hlam j).2]))
    linarith

omit [AddCommGroup E] [Module ℝ E] in
-- the minimizers of `a V + m²` over a class closed under adding constants, where `V` does not
-- change and `m` moves by the added constant
private lemma min_iff {F : Set (E → ℝ)} (hc : ∀ g ∈ F, ∀ c : ℝ, (fun z => g z + c) ∈ F)
    {L V m : (E → ℝ) → ℝ} {a : ℝ} (ha : 0 < a) (hL : ∀ g ∈ F, L g = a * V g + m g ^ 2)
    (hV : ∀ g c, V (fun z => g z + c) = V g) (hm : ∀ g c, m (fun z => g z + c) = m g + c)
    {f : E → ℝ} (hf : f ∈ F) :
    (∀ g ∈ F, L f ≤ L g) ↔ (m f = 0 ∧ ∀ g ∈ F, V f ≤ V g) := by
  constructor
  · intro h
    have hf' := h _ (hc f hf (-m f))
    rw [hL f hf, hL _ (hc f hf _), hV, hm, add_neg_cancel] at hf'
    have hm0 : m f = 0 := by nlinarith [sq_nonneg (m f)]
    refine ⟨hm0, fun g hg => ?_⟩
    have hg' := h _ (hc g hg (-m g))
    rw [hL f hf, hL _ (hc g hg _), hV, hm, add_neg_cancel, hm0] at hg'
    nlinarith
  · rintro ⟨hm0, hV'⟩ g hg
    rw [hL f hf, hL g hg, hm0]
    nlinarith [hV' g hg, sq_nonneg (m g)]

/-- **For a class of affine predictors closed under adding constants, a predictor of the class has
the least mixup loss in the class exactly when it has the least mean squared residual.** Let
$n \ge 1$ examples $(x_k, y_k)$ have inputs in a real vector space and real labels, let the mixing
weight take finitely many values $\lambda_j$ with weights $w_j \ge 0$ of total $1$, and let $F$ be a
set of affine predictors, $f(t a + (1 - t) b) = t f(a) + (1 - t) f(b)$ for all inputs and every
real $t$, such that $f + c$ lies in $F$ for every $f \in F$ and every real constant $c$. Then for
every $f \in F$, the mixup loss of $f$ is at most that of every predictor of $F$ if and only if
the mean squared residual of $f$ is at most that of every predictor of $F$; both say that the
residuals of $f$ have mean $0$ and the least spread in the class. The coefficient $s \le 1/2 < 1$
makes this true for every law of $\lambda$ with finitely many values.

Source: in substance, L. Carratino, M. Cissé, R. Jenatton and J.-P. Vert, *On mixup
regularization*, Journal of Machine Learning Research 23 (2022); derived here. -/
theorem isMin_mixupLoss_iff [Nonempty ι] {w : Λ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (lam : Λ → ℝ) (x : ι → E) (y : ι → ℝ) {F : Set (E → ℝ)}
    (hF : ∀ g ∈ F, ∀ a b : E, ∀ t : ℝ, g (t • a + (1 - t) • b) = t * g a + (1 - t) * g b)
    (hc : ∀ g ∈ F, ∀ c : ℝ, (fun z => g z + c) ∈ F) {f : E → ℝ} (hf : f ∈ F) :
    (∀ g ∈ F, mixupLoss w lam x y f ≤ mixupLoss w lam x y g) ↔
      ∀ g ∈ F, 𝔼 k, (f (x k) - y k) ^ 2 ≤ 𝔼 k, (g (x k) - y k) ^ 2 := by
  set s := 2 * ∑ j, w j * (lam j * (1 - lam j)) with hs
  have hs1 : 0 < 1 - s := by linarith [(mixupCoeff_le hw0 hw1 lam).1]
  -- the spread and the mean of the residuals
  set V : (E → ℝ) → ℝ := fun g => 𝔼 k, (g (x k) - y k) ^ 2 - (𝔼 k, (g (x k) - y k)) ^ 2 with hVdef
  set m : (E → ℝ) → ℝ := fun g => 𝔼 k, (g (x k) - y k) with hmdef
  have hm : ∀ g c, m (fun z => g z + c) = m g + c := fun g c => by
    simp only [hmdef, show ∀ k, g (x k) + c - y k = (g (x k) - y k) + c from fun k => by ring,
      Finset.expect_add_distrib, Fintype.expect_const]
  have hV : ∀ g c, V (fun z => g z + c) = V g := fun g c => by
    have h1 : 𝔼 k, (g (x k) + c - y k) ^ 2 =
        𝔼 k, (g (x k) - y k) ^ 2 + 2 * c * m g + c ^ 2 := by
      simp only [show ∀ k, (g (x k) + c - y k) ^ 2 =
          (g (x k) - y k) ^ 2 + 2 * c * (g (x k) - y k) + c ^ 2 from fun k => by ring,
        Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, hmdef]
    have h3 : 𝔼 k, (g (x k) + c - y k) = m g + c := hm g c
    change 𝔼 k, (g (x k) + c - y k) ^ 2 - (𝔼 k, (g (x k) + c - y k)) ^ 2 = V g
    rw [h1, h3]
    simp only [hVdef, hmdef]
    ring
  have hL1 : ∀ g ∈ F, mixupLoss w lam x y g = (1 - s) * V g + m g ^ 2 := fun g hg => by
    rw [mixupLoss_eq hw1 lam x y (hF g hg)]
    simp only [hVdef, hmdef, hs]
    ring
  have hL2 : ∀ g ∈ F, 𝔼 k, (g (x k) - y k) ^ 2 = 1 * V g + m g ^ 2 := fun g _ => by
    simp only [hVdef, hmdef]
    ring
  rw [min_iff hc hs1 hL1 hV hm hf, min_iff (L := fun g => 𝔼 k, (g (x k) - y k) ^ 2) hc one_pos hL2
    hV hm hf]

end Cslib.MachineLearning.Mixup
