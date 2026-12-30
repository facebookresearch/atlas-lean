/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
import MathlibExt.Analysis.ODE.TimeStepping.ThetaRule
import MathlibExt.Probability.Concentration.Bernstein

/-!
# Self-bounding functions

How much do the number of different answers in a batch, or the best total score of finitely many
models on a test set, change from one draw of the questions to the next? Changing one question moves
such a count by at most one, so bounded differences give fluctuations of order $\sqrt n$ for $n$
questions. Can one do better when the mean of the count is small against $n$?

Let $\alpha$ be a finite set and $p_1, \dots, p_n$ probability laws on $\alpha$, so that
$p_i(a) \ge 0$ and $\sum_a p_i(a) = 1$. The coordinates $x_1, \dots, x_n$ of a point
$x \in \alpha^n$ are drawn independently, $x_i$ with the law $p_i$; the mean of a function $h$ of
$x$ is the finite sum $\mathbb E h = \sum_x \prod_i p_i(x_i)\, h(x)$, and the mean of the indicator
of an event is its probability. The entropy of a function $g \ge 0$ is
$\mathrm{Ent}(g) = \mathbb E[g \log g] - \mathbb E g \log \mathbb E g$, and $\mathrm{Ent}_i(g)$ is
the entropy of $g$ in the coordinate $i$, the other coordinates being fixed. For
$f : \alpha^n \to \mathbb R$ let $f_i(x)$ be the least value of $f$ when the coordinate $i$ of $x$
is changed, the minimum running over all values in $\alpha$, also those of probability $0$; $f$ is
self-bounding if $f(x) - f_i(x) \le 1$ for every $x$ and $i$ and $\sum_i (f(x) - f_i(x)) \le f(x)$
for every $x$. Let $Z = f(x)$ and $\varphi(u) = e^u - u - 1$. Since $f - f_i \ge 0$, the second
condition gives $f \ge \sum_i (f - f_i) \ge 0$.

* `prodMean`, `entropy`, `entropyCoord`, `minCoord`, `IsSelfBounding`: the mean, the entropy, the
  entropy in one coordinate, $f_i$ and self-bounding functions.
* `entropy_le_sum_entropyCoord`: for $g \ge 0$,
  $\mathrm{Ent}(g) \le \sum_i \mathbb E[\mathrm{Ent}_i(g)]$.
* `prodMean_exp_le`: for a self-bounding $f$ and every real $\lambda$,
  $\mathbb E\, e^{\lambda (Z - \mathbb E Z)} \le e^{\varphi(\lambda) \mathbb E Z}$, the value for a
  Poisson variable with the mean $\mathbb E Z$.
* `tails_and_variance`: for a self-bounding $f$ with $\mathbb E Z > 0$ and $t \ge 0$,
  $P(Z \ge \mathbb E Z + t) \le \exp(-t^2/(2 \mathbb E Z + 2t/3))$ and
  $P(Z \le \mathbb E Z - t) \le \exp(-t^2/(2 \mathbb E Z))$; and
  $\operatorname{Var} Z \le \mathbb E Z$ for every self-bounding $f$.
* `isSelfBounding_card_image`: the number of different values among the $n$ coordinates is
  self-bounding.
* `isSelfBounding_sup_sum`: for a nonempty finite set of models with scores $s_h(i, x_i) \in [0, 1]$
  on the question $i$, the best total score $\max_h \sum_i s_h(i, x_i)$ is self-bounding.

**Reading.** Let $m$ be the mean of the count. For independent draws, possibly with different laws,
the number of different answers has a variance at most $m$, and when $m > 0$, for every $t \ge 0$,
it is at least $m + t$ with probability at most $\exp(-t^2/(2m + 2t/3))$ and at most $m - t$ with
probability at most $\exp(-t^2/(2m))$. For a fixed nonempty finite set of models with scores in $[0,
1]$ and independent questions, the same holds for the best total score, whatever the number of
models. This bounds how far the best total score is from its own mean; in general it does not bound
the gap between the total score of the chosen model on these questions and its mean total score on
an independent fresh draw of questions.

**Not claimed:** dependent draws, functions that satisfy the conditions only almost surely or only
nearly, better constants, and how much the total score of the chosen model on the questions exceeds
its mean total score on fresh questions.

## References

* S. Boucheron, G. Lugosi and P. Massart, *A sharp concentration inequality with applications*,
  Random Structures & Algorithms 16 (2000), 277–292 (not read; unverified), for self-bounding
  functions and their concentration.
-/

@[expose] public section

namespace MathlibExt.Probability.Concentration.SelfBoundingFunctions

open Finset Real Function Filter Topology

variable {α : Type*} [Fintype α] {n : ℕ}

/-- **Mean over independent coordinates.** For real weights $p_i(a)$ on a finite set $\alpha$,
$i = 1, \dots, n$, and a real function $h$ on $\alpha^n$,

$$\mathbb E h = \sum_{x \in \alpha^n} \prod_i p_i(x_i)\, h(x).$$

When the $p_i$ are probability laws, it is the mean of $h$ when the coordinates are drawn
independently, $x_i$ with the law $p_i$, and for the indicator of an event it is the probability of
the event.

Source: introduced here. -/
noncomputable def prodMean (p : Fin n → α → ℝ) (f : (Fin n → α) → ℝ) : ℝ :=
  ∑ x : Fin n → α, (∏ i, p i (x i)) * f x

/-- **Entropy.** For real weights $p_i(a)$ on a finite set $\alpha$ and a real function $g$ on
$\alpha^n$,

$$\mathrm{Ent}(g) = \mathbb E[g \log g] - \mathbb E g \cdot \log \mathbb E g,$$

where $\mathbb E$ is the mean over independent coordinates with the weights $p_i$, and with the
conventions $\log 0 = 0$, so that $0 \log 0 = 0$, and $\log y = \log |y|$ for $y < 0$. It is the
entropy of $g$ when the $p_i$ are probability laws and $g \ge 0$.

Source: introduced here. -/
noncomputable def entropy (p : Fin n → α → ℝ) (g : (Fin n → α) → ℝ) : ℝ :=
  prodMean p (fun x ↦ g x * log (g x)) - prodMean p g * log (prodMean p g)

/-- **Entropy in one coordinate.** For real weights $p_i(a)$ on a finite set $\alpha$, a real
function $g$ on $\alpha^n$, a coordinate $i$ and a point $x$, the entropy of $g$ in the coordinate
$i$ with the other coordinates of $x$ fixed:

$$\mathrm{Ent}_i(g)(x) = \sum_a p_i(a)\, \Phi(g(x^{(i \to a)}))
  {} - \Phi\Bigl(\sum_a p_i(a)\, g(x^{(i \to a)})\Bigr),$$

where $\Phi(y) = y \log y$, with $\log 0 = 0$ and $\log y = \log |y|$ for $y < 0$, and $x^{(i \to
a)}$ is $x$ with its coordinate $i$ replaced by $a$. It does not depend on $x_i$.

Source: introduced here. -/
noncomputable def entropyCoord (p : Fin n → α → ℝ) (g : (Fin n → α) → ℝ) (i : Fin n)
    (x : Fin n → α) : ℝ :=
  ∑ a, p i a * (g (update x i a) * log (g (update x i a))) -
    (∑ a, p i a * g (update x i a)) * log (∑ a, p i a * g (update x i a))

/-- **Least value when one coordinate changes.** For a finite nonempty set $\alpha$, a real function
$f$ on $\alpha^n$, a coordinate $i$ and a point $x$,
$f_i(x) = \min_{a \in \alpha} f(x^{(i \to a)})$, the minimum running over all values in $\alpha$,
the value $x_i$ included. It does not depend on $x_i$, and $f_i \le f$.

Source: introduced here. -/
noncomputable def minCoord [Nonempty α] (f : (Fin n → α) → ℝ) (i : Fin n) (x : Fin n → α) : ℝ :=
  univ.inf' univ_nonempty fun a ↦ f (update x i a)

/-- **Self-bounding function.** For a finite nonempty set $\alpha$, a real function $f$ on
$\alpha^n$ is self-bounding if $f(x) - f_i(x) \le 1$ for every point $x$ and coordinate $i$, and
$\sum_i (f(x) - f_i(x)) \le f(x)$ for every $x$, where $f_i(x)$ is the least value of $f$ when the
coordinate $i$ of $x$ is changed, the minimum running over all values in $\alpha$. Then $f \ge 0$,
since $f - f_i \ge 0$.

Source: the self-bounding functions of S. Boucheron, G. Lugosi and P. Massart, *A sharp
concentration inequality with applications*, Random Structures & Algorithms 16 (2000), 277–292 (not
read; unverified), with $f_i$ taken as the least value when the coordinate $i$ changes, which gives
an equivalent definition. -/
def IsSelfBounding [Nonempty α] (f : (Fin n → α) → ℝ) : Prop :=
  (∀ x i, f x - minCoord f i x ≤ 1) ∧ ∀ x, ∑ i, (f x - minCoord f i x) ≤ f x

variable {p : Fin n → α → ℝ}

/-! ### Means over the product law -/

/-- The weights of the sequences sum to one. -/
private theorem prodMean_one (hp1 : ∀ i, ∑ a, p i a = 1) : prodMean p (fun _ ↦ 1) = 1 := by
  simp only [prodMean, mul_one]
  rw [← Fintype.prod_sum]
  simp [hp1]

-- The mean of a sum of two functions.
private theorem prodMean_add (f g : (Fin n → α) → ℝ) :
    prodMean p (fun x ↦ f x + g x) = prodMean p f + prodMean p g := by
  simp [prodMean, mul_add, sum_add_distrib]

-- The mean of a difference.
private theorem prodMean_sub (f g : (Fin n → α) → ℝ) :
    prodMean p (fun x ↦ f x - g x) = prodMean p f - prodMean p g := by
  simp [prodMean, mul_sub, sum_sub_distrib]

-- A constant factor leaves the mean.
private theorem prodMean_const_mul (c : ℝ) (f : (Fin n → α) → ℝ) :
    prodMean p (fun x ↦ c * f x) = c * prodMean p f := by
  simp only [prodMean, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

-- The mean of a constant.
private theorem prodMean_const (hp1 : ∀ i, ∑ a, p i a = 1) (c : ℝ) :
    prodMean p (fun _ ↦ c) = c := by
  have h := prodMean_const_mul (p := p) c (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, prodMean_one hp1, mul_one]

-- The mean of a finite sum of functions.
private theorem prodMean_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → α) → ℝ) :
    prodMean p (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, prodMean p (f i) := by
  simp only [prodMean, mul_sum]
  exact sum_comm

omit [Fintype α] in
-- The weight of a sequence is nonnegative.
private theorem weight_nonneg (hp0 : ∀ i a, 0 ≤ p i a) (x : Fin n → α) :
    0 ≤ ∏ i, p i (x i) := prod_nonneg fun i _ ↦ hp0 i _

-- The mean is monotone.
private theorem prodMean_mono (hp0 : ∀ i a, 0 ≤ p i a) {f g : (Fin n → α) → ℝ}
    (h : ∀ x, f x ≤ g x) : prodMean p f ≤ prodMean p g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (weight_nonneg hp0 x)

-- The mean of a nonnegative function is nonnegative.
private theorem prodMean_nonneg (hp0 : ∀ i a, 0 ≤ p i a) {f : (Fin n → α) → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ prodMean p f :=
  sum_nonneg fun x _ ↦ mul_nonneg (weight_nonneg hp0 x) (h x)

/-- The mean over `n + 1` draws is the mean over the first draw of the mean over the others. -/
private theorem prodMean_succ (p : Fin (n + 1) → α → ℝ) (h : (Fin (n + 1) → α) → ℝ) :
    prodMean p h = ∑ a, p 0 a * prodMean (fun j ↦ p j.succ) (fun y ↦ h (Fin.cons a y)) := by
  unfold prodMean
  rw [← (Fin.consEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- Resampling one coordinate keeps the product law. -/
private theorem prodMean_resample (hp1 : ∀ i, ∑ a, p i a = 1) (i : Fin n)
    (h : (Fin n → α) → ℝ) : prodMean p (fun x ↦ ∑ a, p i a * h (update x i a)) = prodMean p h := by
  have hw : ∀ (z : Fin n → α) (b : α),
      (∏ j, p j (update z i b j)) * p i (z i) = (∏ j, p j (z j)) * p i b := by
    intro z b
    have h1 : (fun j ↦ p j (update z i b j)) = update (fun j ↦ p j (z j)) i (p i b) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    rw [h1, prod_update_of_mem (mem_univ i), ← mul_prod_erase univ (fun j ↦ p j (z j))
      (mem_univ i), sdiff_singleton_eq_erase]
    ring
  set e : (Fin n → α) × α ≃ (Fin n → α) × α :=
    (Function.Involutive.toPerm (fun q : (Fin n → α) × α ↦ (update q.1 i q.2, q.1 i)) (by
      intro q
      simp)) with he
  unfold prodMean
  have step1 : ∑ x : Fin n → α, (∏ j, p j (x j)) * ∑ a, p i a * h (update x i a) =
      ∑ q : (Fin n → α) × α, (∏ j, p j (q.1 j)) * p i q.2 * h (update q.1 i q.2) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [step1, ← e.sum_comp]
  have step2 : ∀ q : (Fin n → α) × α, (∏ j, p j ((e q).1 j)) * p i (e q).2 *
      h (update (e q).1 i (e q).2) = (∏ j, p j (q.1 j)) * h q.1 * p i q.2 := by
    rintro ⟨z, b⟩
    change (∏ j, p j (update z i b j)) * p i (z i) * h (update (update z i b) i (z i)) = _
    rw [update_idem, update_eq_self, hw]
    ring
  simp only [step2]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only
  rw [← mul_sum, hp1, mul_one]

/-! ### Entropy of a product -/

/-- The termwise inequality behind the data-processing step: `u log (u / v) ≥ u - v`. -/
private theorem term_le_mul_log {q w g G H T : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hG : w * g ≤ G) (hH : q * g ≤ H) (hT : q * G ≤ T) :
    q * w * g - q * w * (G * H / T) ≤ q * w * g * (log g + log T - log G - log H) := by
  have hG0 : 0 ≤ G := (mul_nonneg hw hg).trans hG
  have hH0 : 0 ≤ H := (mul_nonneg hq hg).trans hH
  have hT0 : 0 ≤ T := (mul_nonneg hq hG0).trans hT
  rcases (mul_nonneg (mul_nonneg hq hw) hg).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_sub, neg_nonpos]
    exact mul_nonneg (mul_nonneg hq hw) (div_nonneg (mul_nonneg hG0 hH0) hT0)
  have hq' : 0 < q := lt_of_le_of_ne hq fun h ↦ by simp [← h] at hpos
  have hw' : 0 < w := lt_of_le_of_ne hw fun h ↦ by simp [← h] at hpos
  have hg' : 0 < g := lt_of_le_of_ne hg fun h ↦ by simp [← h] at hpos
  have hGp : 0 < G := (mul_pos hw' hg').trans_le hG
  have hHp : 0 < H := (mul_pos hq' hg').trans_le hH
  have hTp : 0 < T := (mul_pos hq' hGp).trans_le hT
  have hr : 0 < g * T / (G * H) := by positivity
  have hlog : log g + log T - log G - log H = log (g * T / (G * H)) := by
    rw [log_div (by positivity) (by positivity), log_mul hg'.ne' hTp.ne',
      log_mul hGp.ne' hHp.ne']
    ring
  rw [hlog]
  have h1 := one_sub_inv_le_log_of_pos hr
  calc q * w * g - q * w * (G * H / T) = q * w * g * (1 - (g * T / (G * H))⁻¹) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpos.le

/-- The data-processing step: the entropy of a mixture of means is at most the mean of the
entropies of the mixtures. -/
private theorem mixture_entropy_le {A Y : Type*} [Fintype A] [Fintype Y] (q : A → ℝ) (w : Y → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hw : ∀ y, 0 ≤ w y) (g : A → Y → ℝ) (hg : ∀ a y, 0 ≤ g a y) :
    ∑ a, q a * ((∑ y, w y * g a y) * log (∑ y, w y * g a y)) -
        (∑ a, q a * ∑ y, w y * g a y) * log (∑ a, q a * ∑ y, w y * g a y) ≤
      ∑ y, w y * (∑ a, q a * (g a y * log (g a y)) -
        (∑ a, q a * g a y) * log (∑ a, q a * g a y)) := by
  set G : A → ℝ := fun a ↦ ∑ y, w y * g a y with hGd
  set H : Y → ℝ := fun y ↦ ∑ a, q a * g a y with hHd
  set T : ℝ := ∑ a, q a * G a with hTd
  have hTH : ∑ y, w y * H y = T := by
    simp only [hHd, hTd, hGd, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun y _ ↦ by ring
  have hterm : ∀ a y, q a * w y * g a y - q a * w y * (G a * H y / T) ≤
      q a * w y * g a y * (log (g a y) + log T - log (G a) - log (H y)) := fun a y ↦
    term_le_mul_log (hq a) (hw y) (hg a y)
      (single_le_sum (f := fun y ↦ w y * g a y) (fun y _ ↦ mul_nonneg (hw y) (hg a y))
        (mem_univ y))
      (single_le_sum (f := fun a ↦ q a * g a y) (fun a _ ↦ mul_nonneg (hq a) (hg a y))
        (mem_univ a))
      (single_le_sum (f := fun a ↦ q a * G a)
        (fun a _ ↦ mul_nonneg (hq a) (sum_nonneg fun y _ ↦ mul_nonneg (hw y) (hg a y)))
        (mem_univ a))
  have hsum := sum_le_sum fun a (_ : a ∈ univ) ↦ sum_le_sum fun y (_ : y ∈ univ) ↦ hterm a y
  have hL : ∑ a, ∑ y, (q a * w y * g a y - q a * w y * (G a * H y / T)) = 0 := by
    simp only [sum_sub_distrib]
    have e1 : ∑ a, ∑ y, q a * w y * g a y = T := by
      simp only [hTd, hGd, mul_sum]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun y _ ↦ by ring
    have e2 : ∑ a, ∑ y, q a * w y * (G a * H y / T) = T * T / T := by
      have : ∀ a y, q a * w y * (G a * H y / T) = (q a * G a) * (w y * H y) / T := fun a y ↦ by
        ring
      simp only [this, ← Finset.sum_div]
      rw [← sum_mul_sum, hTH]
    rw [e1, e2]
    rcases eq_or_ne T 0 with h | h
    · simp [h]
    · field_simp
      ring
  have hR : ∑ a, ∑ y, q a * w y * g a y * (log (g a y) + log T - log (G a) - log (H y)) =
      ∑ y, w y * ∑ a, q a * (g a y * log (g a y)) + T * log T - ∑ a, q a * (G a * log (G a)) -
        ∑ y, w y * (H y * log (H y)) := by
    have : ∀ a y, q a * w y * g a y * (log (g a y) + log T - log (G a) - log (H y)) =
        w y * (q a * (g a y * log (g a y))) + (q a * (w y * g a y)) * log T -
          q a * (w y * g a y) * log (G a) - w y * (q a * g a y) * log (H y) := fun a y ↦ by
      ring
    have E1 : ∑ a, ∑ y, w y * (q a * (g a y * log (g a y))) =
        ∑ y, w y * ∑ a, q a * (g a y * log (g a y)) := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ by rw [mul_sum]
    have E2 : ∑ a, ∑ y, q a * (w y * g a y) * log T = T * log T := by
      simp only [← sum_mul, ← mul_sum, hTd, hGd]
    have E3 : ∑ a, ∑ y, q a * (w y * g a y) * log (G a) = ∑ a, q a * (G a * log (G a)) := by
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_mul, ← mul_sum, mul_assoc]
    have E4 : ∑ a, ∑ y, w y * (q a * g a y) * log (H y) = ∑ y, w y * (H y * log (H y)) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [← sum_mul, ← mul_sum, mul_assoc]
    simp only [this, sum_add_distrib, sum_sub_distrib]
    rw [E1, E2, E3, E4]
  rw [hL, hR] at hsum
  change ∑ a, q a * (G a * log (G a)) - T * log T ≤
    ∑ y, w y * (∑ a, q a * (g a y * log (g a y)) - H y * log (H y))
  simp only [mul_sub, sum_sub_distrib]
  linarith

/-- **For independent coordinates with laws on a finite set and a function $g \ge 0$, the entropy of
$g$ is at most the sum over the coordinates of the means of the entropies in one coordinate.** Let
$\alpha$ be a finite set and $p_1, \dots, p_n$ probability laws on $\alpha$, so that $p_i(a) \ge 0$
and $\sum_a p_i(a) = 1$. The coordinates $x_1, \dots, x_n$ of a point $x \in \alpha^n$ are drawn
independently, $x_i$ with the law $p_i$; the mean of a function $h$ of $x$ is the finite sum
$\mathbb E h = \sum_x \prod_i p_i(x_i)\, h(x)$, and the mean of the indicator of an event is its
probability. Let $g \ge 0$ on $\alpha^n$. Then

$$\mathrm{Ent}(g) \le \sum_i \mathbb E[\mathrm{Ent}_i(g)].$$

Source: the subadditivity of the entropy for independent random variables: S. Boucheron, G. Lugosi
and P. Massart, *Concentration Inequalities*, 2013, Theorem 4.10 (not read; unverified); for
$\alpha$ with two elements and the same law for every coordinate it is the subadditivity of entropy
for the Bernoulli product measure. Derived here: this form for laws on a finite set, with its
proof. -/
theorem entropy_le_sum_entropyCoord (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (g : (Fin n → α) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    entropy p g ≤ ∑ i, prodMean p (entropyCoord p g i) := by
  induction n with
  | zero => simp [entropy, prodMean]
  | succ n ih =>
    have hchain : entropy p g =
        ∑ a, p 0 a * entropy (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y)) +
        (∑ a, p 0 a * (prodMean (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y)) *
            log (prodMean (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y)))) -
          (∑ a, p 0 a * prodMean (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y))) *
            log (∑ a, p 0 a * prodMean (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y)))) := by
      unfold entropy
      rw [prodMean_succ p (fun x ↦ g x * log (g x)), prodMean_succ p g]
      simp only [mul_sub, sum_sub_distrib]
      ring
    have hih : ∀ a, entropy (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y)) ≤
        ∑ j, prodMean (fun j : Fin n ↦ p j.succ)
          (entropyCoord (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y)) j) := fun a ↦
      ih (fun j b ↦ hp0 j.succ b) (fun j ↦ hp1 j.succ) _ fun y ↦ hg _
    have hsucc : ∑ a, p 0 a * ∑ j, prodMean (fun j : Fin n ↦ p j.succ)
          (entropyCoord (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y)) j) =
        ∑ j : Fin n, prodMean p (entropyCoord p g j.succ) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [prodMean_succ p]
      refine sum_congr rfl fun a _ ↦ ?_
      congr 2
      funext y
      simp only [entropyCoord, ← Fin.cons_update]
    have hzero : ∑ a, p 0 a * (prodMean (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y)) *
            log (prodMean (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y)))) -
          (∑ a, p 0 a * prodMean (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y))) *
            log (∑ a, p 0 a * prodMean (fun j : Fin n ↦ p j.succ) (fun y ↦ g (Fin.cons a y))) ≤
        prodMean p (entropyCoord p g 0) := by
      rw [prodMean_succ p]
      have hc : ∀ a, prodMean (fun j : Fin n ↦ p j.succ)
          (fun y ↦ entropyCoord p g 0 (Fin.cons a y)) =
          ∑ y : Fin n → α, (∏ j, p j.succ (y j)) * (∑ b, p 0 b * (g (Fin.cons b y) *
            log (g (Fin.cons b y))) - (∑ b, p 0 b * g (Fin.cons b y)) *
              log (∑ b, p 0 b * g (Fin.cons b y))) := fun a ↦ by
        simp only [prodMean, entropyCoord, Fin.update_cons_zero]
      simp only [hc]
      rw [← sum_mul, hp1 0, one_mul]
      have h := mixture_entropy_le (p 0) (fun y ↦ ∏ j, p j.succ (y j)) (hp0 0)
        (fun y ↦ prod_nonneg fun j _ ↦ hp0 j.succ _) (fun b y ↦ g (Fin.cons b y))
        fun b y ↦ hg _
      beta_reduce at h
      unfold prodMean
      exact h
    rw [hchain, Fin.sum_univ_succ, ← hsucc, add_comm (prodMean p _)]
    refine add_le_add ?_ hzero
    exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hih a) (hp0 0 a)

variable [Nonempty α] {f : (Fin n → α) → ℝ}

/-! ### Self-bounding functions: the entropy of `exp (λ f)` -/

/-- `f_i` does not depend on the coordinate `i`. -/
private theorem minCoord_update (i : Fin n) (x : Fin n → α) (a : α) :
    minCoord f i (update x i a) = minCoord f i x := by
  simp only [minCoord, update_idem]

/-- `f_i ≤ f`. -/
private theorem minCoord_le (i : Fin n) (x : Fin n → α) : minCoord f i x ≤ f x := by
  have h := inf'_le (s := univ) (fun a ↦ f (update x i a)) (mem_univ (x i))
  rw [update_eq_self] at h
  exact h

omit [Nonempty α] in
/-- The entropy in one coordinate is at most `E_i[y log (y/u) - y + u]` for every `u > 0`. -/
private theorem coord_entropy_le (q : α → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (y : α → ℝ) (hy : ∀ a, 0 < y a) {u : ℝ} (hu : 0 < u) :
    ∑ a, q a * (y a * log (y a)) - (∑ a, q a * y a) * log (∑ a, q a * y a) ≤
      ∑ a, q a * (y a * log (y a / u) - y a + u) := by
  have hM : 0 < ∑ a, q a * y a := by
    obtain ⟨a, ha⟩ : ∃ a, 0 < q a := by
      by_contra h
      push Not at h
      have : ∑ a, q a ≤ 0 := sum_nonpos fun a _ ↦ h a
      linarith
    exact sum_pos' (fun b _ ↦ mul_nonneg (hq0 b) (hy b).le) ⟨a, mem_univ a, mul_pos ha (hy a)⟩
  have hR : ∑ a, q a * (y a * log (y a / u) - y a + u) =
      ∑ a, q a * (y a * log (y a)) - (∑ a, q a * y a) * log u - ∑ a, q a * y a + u := by
    have : ∀ a, q a * (y a * log (y a / u) - y a + u) =
        q a * (y a * log (y a)) - q a * y a * log u - q a * y a + q a * u := fun a ↦ by
      rw [log_div (hy a).ne' hu.ne']
      ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← sum_mul, hq1, one_mul]
  rw [hR]
  set M := ∑ a, q a * y a
  have h1 := one_sub_inv_le_log_of_pos (div_pos hM hu)
  rw [log_div hM.ne' hu.ne', inv_div] at h1
  have h2 : M - u ≤ M * (log M - log u) := by
    have := mul_le_mul_of_nonneg_left h1 hM.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hM.ne'] at this
  linarith

omit [Fintype α] [Nonempty α] in
/-- `φ(-λd) ≤ d φ(-λ)` for `0 ≤ d ≤ 1`, with `φ(v) = e^v - v - 1`. -/
private theorem exp_neg_mul_add_le {l d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    exp (-(l * d)) + l * d - 1 ≤ d * (exp (-l) + l - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ (-l)) (Set.mem_univ 0) hd0 (sub_nonneg.2 hd1)
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  have : -(l * d) = d * -l := by ring
  rw [this]
  linarith

/-- For a self-bounding `f` and every real `λ`,
`Ent(e^{λf}) ≤ φ(-λ) E[f e^{λf}]` with `φ(v) = e^v - v - 1`. -/
private theorem entropy_exp_le (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hf : IsSelfBounding f) (l : ℝ) :
    entropy p (fun x ↦ exp (l * f x)) ≤
      (exp (-l) + l - 1) * prodMean p (fun x ↦ f x * exp (l * f x)) := by
  have hc : 0 ≤ exp (-l) + l - 1 := by linarith [add_one_le_exp (-l)]
  have hd : ∀ i z, 0 ≤ f z - minCoord f i z ∧ f z - minCoord f i z ≤ 1 := fun i z ↦
    ⟨sub_nonneg.2 (minCoord_le i z), hf.1 z i⟩
  set h : Fin n → (Fin n → α) → ℝ := fun i z ↦
    exp (l * f z) * (exp (-l) + l - 1) * (f z - minCoord f i z) with hh
  have hcoord : ∀ i x, entropyCoord p (fun x ↦ exp (l * f x)) i x ≤
      ∑ a, p i a * h i (update x i a) := by
    intro i x
    refine (coord_entropy_le (p i) (hp0 i) (hp1 i) (fun a ↦ exp (l * f (update x i a)))
      (fun a ↦ exp_pos _) (exp_pos (l * minCoord f i x))).trans ?_
    refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hp0 i a)
    simp only [hh, minCoord_update]
    obtain ⟨h0, h1⟩ := hd i (update x i a)
    rw [minCoord_update] at h0 h1
    set d := f (update x i a) - minCoord f i x
    have he : exp (l * minCoord f i x) = exp (l * f (update x i a)) * exp (-(l * d)) := by
      rw [← exp_add]
      congr 1
      simp only [d]
      ring
    rw [log_div (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp, he]
    have key := exp_neg_mul_add_le (l := l) h0 h1
    have hy := exp_pos (l * f (update x i a))
    calc exp (l * f (update x i a)) * (l * f (update x i a) - l * minCoord f i x) -
          exp (l * f (update x i a)) + exp (l * f (update x i a)) * exp (-(l * d)) =
        exp (l * f (update x i a)) * (exp (-(l * d)) + l * d - 1) := by
          simp only [d]
          ring
      _ ≤ exp (l * f (update x i a)) * (d * (exp (-l) + l - 1)) :=
          mul_le_mul_of_nonneg_left key hy.le
      _ = _ := by ring
  calc entropy p (fun x ↦ exp (l * f x))
      ≤ ∑ i, prodMean p (entropyCoord p (fun x ↦ exp (l * f x)) i) :=
        entropy_le_sum_entropyCoord hp0 hp1 _ fun x ↦ (exp_pos _).le
    _ ≤ ∑ i, prodMean p (h i) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [← prodMean_resample hp1 i (h i)]
        exact prodMean_mono hp0 (hcoord i)
    _ = prodMean p (fun z ↦ exp (l * f z) * (exp (-l) + l - 1) * ∑ i, (f z - minCoord f i z)) := by
        rw [← prodMean_sum]
        congr 1
        funext z
        rw [mul_sum]
    _ ≤ prodMean p (fun z ↦ exp (l * f z) * (exp (-l) + l - 1) * f z) :=
        prodMean_mono hp0 fun z ↦ mul_le_mul_of_nonneg_left (hf.2 z)
          (mul_nonneg (exp_pos _).le hc)
    _ = _ := by
        rw [← prodMean_const_mul]
        congr 1
        funext z
        ring

/-! ### The differential inequality -/

omit [Fintype α] [Nonempty α] in
/-- The differential inequality `(1 - e^{-λ}) F' ≤ F log F` with `F(0) = 1` and `F'(0) = m` gives
`log F(λ) - λ m ≤ φ(λ) m` for every real `λ`, with `φ(λ) = e^λ - λ - 1`. -/
private theorem log_le_of_ode {F F' : ℝ → ℝ} {m : ℝ} (hF : ∀ l, HasDerivAt F (F' l) l)
    (hpos : ∀ l, 0 < F l) (h0 : F 0 = 1) (h0' : F' 0 = m)
    (hode : ∀ l, (1 - exp (-l)) * F' l ≤ F l * log (F l)) (l : ℝ) :
    log (F l) - l * m ≤ (exp l - l - 1) * m := by
  set D : ℝ → ℝ := fun l ↦ log (F l) - l * m - (exp l - l - 1) * m with hD
  have hDd : ∀ l, HasDerivAt D (F' l / F l - m - (exp l - 1) * m) l := by
    intro l
    have h1 := (hF l).log (hpos l).ne'
    have h2 := hasDerivAt_mul_const (x := l) m
    have h3 := (((Real.hasDerivAt_exp l).sub (hasDerivAt_id' l)).sub_const 1).mul_const m
    exact (h1.sub h2).sub h3
  have hD0 : D 0 = 0 := by simp [hD, h0]
  have hD'0 : F' 0 / F 0 - m - (exp 0 - 1) * m = 0 := by rw [h0, h0']; simp
  have hne : ∀ l : ℝ, l ≠ 0 → exp l - 1 ≠ 0 := fun l hl h ↦
    hl (Real.exp_eq_one_iff l |>.1 (sub_eq_zero.1 h))
  set K : ℝ → ℝ := fun l ↦ D l / (exp l - 1) with hK
  have hK' : ∀ l, l ≠ 0 → HasDerivAt K (((F' l / F l - m - (exp l - 1) * m) * (exp l - 1) -
      D l * exp l) / (exp l - 1) ^ 2) l := fun l hl ↦
    (hDd l).div ((Real.hasDerivAt_exp l).sub_const 1) (hne l hl)
  have hKneg : ∀ l, l ≠ 0 → ((F' l / F l - m - (exp l - 1) * m) * (exp l - 1) - D l * exp l) /
      (exp l - 1) ^ 2 ≤ 0 := by
    intro l hl
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hnum : (F' l / F l - m - (exp l - 1) * m) * (exp l - 1) - D l * exp l =
        exp l * ((1 - exp (-l)) * F' l - F l * log (F l)) / F l := by
      simp only [hD]
      rw [exp_neg]
      field_simp [(hpos l).ne', (exp_pos l).ne']
      ring
    rw [hnum]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (hpos l).le
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos l).le (by linarith [hode l])
  have hlim : Tendsto K (𝓝[≠] 0) (𝓝 0) := by
    have hs1 : Tendsto (slope D 0) (𝓝[≠] 0) (𝓝 0) := by
      have := hasDerivAt_iff_tendsto_slope.1 (hDd 0)
      rwa [hD'0] at this
    have hs2 : Tendsto (slope exp 0) (𝓝[≠] 0) (𝓝 1) := by
      have := hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_exp 0)
      rwa [exp_zero] at this
    have := hs1.div hs2 one_ne_zero
    rw [zero_div] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    simp only [Pi.div_apply, slope_def_field, hD0, exp_zero, sub_zero, hK]
    exact div_div_div_cancel_right₀ hμ _ _
  have hanti_pos : AntitoneOn K (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact fun x hx ↦ (hK' x (ne_of_gt hx)).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun x hx ↦ (hK' x (ne_of_gt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hK' x (ne_of_gt hx)).deriv]
      exact hKneg x (ne_of_gt hx)
  have hanti_neg : AntitoneOn K (Set.Iio 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iio 0) ?_ ?_ ?_
    · exact fun x hx ↦ (hK' x (ne_of_lt hx)).continuousAt.continuousWithinAt
    · rw [interior_Iio]
      exact fun x hx ↦ (hK' x (ne_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Iio]
      intro x hx
      rw [(hK' x (ne_of_lt hx)).deriv]
      exact hKneg x (ne_of_lt hx)
  have hDle : D l ≤ 0 := by
    rcases lt_trichotomy l 0 with hl | rfl | hl
    · have hlim' : Tendsto K (𝓝[<] 0) (𝓝 0) :=
        hlim.mono_left (nhdsWithin_mono _ fun x hx ↦ ne_of_lt hx)
      have hKl : 0 ≤ K l := by
        refine le_of_tendsto hlim' ?_
        filter_upwards [Ioo_mem_nhdsLT hl] with μ hμ
        exact hanti_neg (Set.mem_Iio.2 hl) (Set.mem_Iio.2 hμ.2) hμ.1.le
      have hDK : D l = K l * (exp l - 1) := by
        simp only [hK]
        rw [div_mul_cancel₀ _ (hne l hl.ne)]
      rw [hDK]
      exact mul_nonpos_of_nonneg_of_nonpos hKl (by linarith [exp_lt_one_iff.2 hl])
    · rw [hD0]
    · have hlim' : Tendsto K (𝓝[>] 0) (𝓝 0) :=
        hlim.mono_left (nhdsWithin_mono _ fun x hx ↦ ne_of_gt hx)
      have hKl : K l ≤ 0 := by
        refine ge_of_tendsto hlim' ?_
        filter_upwards [Ioo_mem_nhdsGT hl] with μ hμ
        exact hanti_pos (Set.mem_Ioi.2 hμ.1) (Set.mem_Ioi.2 hl) hμ.2.le
      have hDK : D l = K l * (exp l - 1) := by
        simp only [hK]
        rw [div_mul_cancel₀ _ (hne l hl.ne')]
      rw [hDK]
      exact mul_nonpos_of_nonpos_of_nonneg hKl (by linarith [one_lt_exp_iff.2 hl])
  simp only [hD] at hDle
  linarith

/-- **For independent coordinates with laws on a finite set, a self-bounding function $f$ and every
real $\lambda$, the mean of $e^{\lambda (Z - \mathbb E Z)}$ is at most
$e^{\varphi(\lambda) \mathbb E Z}$, the value for a Poisson variable with the mean $\mathbb E Z$.**
Let $\alpha$ be a finite set and $p_1, \dots, p_n$ probability laws on $\alpha$, so that
$p_i(a) \ge 0$ and $\sum_a p_i(a) = 1$. The coordinates $x_1, \dots, x_n$ of a point
$x \in \alpha^n$ are drawn independently, $x_i$ with the law $p_i$; the mean of a function $h$ of
$x$ is the finite sum $\mathbb E h = \sum_x \prod_i p_i(x_i)\, h(x)$, and the mean of the indicator
of an event is its probability. For $f : \alpha^n \to \mathbb R$ let $f_i(x)$ be the least value of
$f$ when the coordinate $i$ of $x$ is changed, the minimum running over all values in $\alpha$, also
those of probability $0$; $f$ is self-bounding if $f(x) - f_i(x) \le 1$ for every $x$ and $i$ and
$\sum_i (f(x) - f_i(x)) \le f(x)$ for every $x$. Let $Z = f(x)$ and $\varphi(u) = e^u - u - 1$. Then
for every real $\lambda$,

$$\mathbb E\, e^{\lambda (Z - \mathbb E Z)} \le e^{\varphi(\lambda)\, \mathbb E Z}.$$

Source: the bound $\log \mathbb E\, e^{\lambda (Z - \mathbb E Z)} \le \varphi(\lambda)\, \mathbb E
Z$ for self-bounding functions of independent variables is from S. Boucheron, G. Lugosi and P.
Massart, *A sharp concentration inequality with applications*, Random Structures & Algorithms 16
(2000), 277–292 (not read; unverified). Derived here: this form for laws on a finite set, with its
proof. -/
theorem prodMean_exp_le (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hf : IsSelfBounding f) (l : ℝ) :
    prodMean p (fun x ↦ exp (l * (f x - prodMean p f))) ≤
      exp ((exp l - l - 1) * prodMean p f) := by
  set F : ℝ → ℝ := fun l ↦ prodMean p (fun x ↦ exp (l * f x)) with hFd
  set F' : ℝ → ℝ := fun l ↦ prodMean p (fun x ↦ f x * exp (l * f x)) with hF'd
  have hF : ∀ l, HasDerivAt F (F' l) l := by
    intro l
    have : ∀ x : Fin n → α, HasDerivAt (fun l ↦ (∏ i, p i (x i)) * exp (l * f x))
        ((∏ i, p i (x i)) * (f x * exp (l * f x))) l := fun x ↦ by
      have h := (hasDerivAt_mul_const (x := l) (f x)).exp.const_mul (∏ i, p i (x i))
      convert h using 1
      ring
    exact HasDerivAt.fun_sum fun x _ ↦ this x
  have hpos : ∀ l, 0 < F l := by
    intro l
    obtain ⟨x, hx⟩ : ∃ x : Fin n → α, 0 < ∏ i, p i (x i) := by
      by_contra h
      push Not at h
      have h1 := prodMean_one (p := p) hp1
      have : prodMean p (fun _ ↦ (1 : ℝ)) ≤ 0 := sum_nonpos fun x _ ↦ by
        rw [mul_one]
        exact h x
      linarith
    exact sum_pos' (fun y _ ↦ mul_nonneg (weight_nonneg hp0 y) (exp_pos _).le)
      ⟨x, mem_univ x, mul_pos hx (exp_pos _)⟩
  have h0 : F 0 = 1 := by simp only [hFd, zero_mul, exp_zero]; exact prodMean_one hp1
  have h0' : F' 0 = prodMean p f := by simp [hF'd]
  have hode : ∀ l, (1 - exp (-l)) * F' l ≤ F l * log (F l) := by
    intro l
    have h := entropy_exp_le hp0 hp1 hf l
    have he : entropy p (fun x ↦ exp (l * f x)) = l * F' l - F l * log (F l) := by
      simp only [entropy, hFd, hF'd, log_exp]
      rw [← prodMean_const_mul]
      congr 2
      funext x
      ring
    rw [he] at h
    simp only [hF'd] at h ⊢
    linarith
  have key := log_le_of_ode hF hpos h0 h0' hode l
  have hmean : prodMean p (fun x ↦ exp (l * (f x - prodMean p f))) =
      exp (-(l * prodMean p f)) * F l := by
    rw [hFd, ← prodMean_const_mul]
    congr 1
    funext x
    rw [← exp_add]
    ring_nf
  rw [hmean, ← exp_log (hpos l), ← exp_add]
  exact exp_le_exp.2 (by linarith)

/-! ### Tails and variance -/

/-- The Chernoff step: for `λ ≥ 0`, `P(Z ≥ EZ + t) ≤ exp(-λ t + φ(λ) EZ)`. -/
private theorem upper_chernoff (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hf : IsSelfBounding f) {l t : ℝ} (hl : 0 ≤ l) :
    prodMean p (fun x ↦ if prodMean p f + t ≤ f x then 1 else 0) ≤
      exp (-(l * t) + (exp l - l - 1) * prodMean p f) := by
  calc prodMean p (fun x ↦ if prodMean p f + t ≤ f x then 1 else 0)
      ≤ prodMean p (fun x ↦ exp (-(l * t)) * exp (l * (f x - prodMean p f))) := by
        refine prodMean_mono hp0 fun x ↦ ?_
        rw [← exp_add]
        split_ifs with h
        · exact one_le_exp (by nlinarith)
        · exact (exp_pos _).le
    _ = exp (-(l * t)) * prodMean p (fun x ↦ exp (l * (f x - prodMean p f))) :=
        prodMean_const_mul _ _
    _ ≤ exp (-(l * t)) * exp ((exp l - l - 1) * prodMean p f) :=
        mul_le_mul_of_nonneg_left (prodMean_exp_le hp0 hp1 hf l) (exp_pos _).le
    _ = _ := by rw [← exp_add]

/-- The Chernoff step for the lower tail: for `λ ≥ 0`,
`P(Z ≤ EZ - t) ≤ exp(-λ t + φ(-λ) EZ)`. -/
private theorem lower_chernoff (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hf : IsSelfBounding f) {l t : ℝ} (hl : 0 ≤ l) :
    prodMean p (fun x ↦ if f x ≤ prodMean p f - t then 1 else 0) ≤
      exp (-(l * t) + (exp (-l) + l - 1) * prodMean p f) := by
  calc prodMean p (fun x ↦ if f x ≤ prodMean p f - t then 1 else 0)
      ≤ prodMean p (fun x ↦ exp (-(l * t)) * exp (-l * (f x - prodMean p f))) := by
        refine prodMean_mono hp0 fun x ↦ ?_
        rw [← exp_add]
        split_ifs with h
        · exact one_le_exp (by nlinarith)
        · exact (exp_pos _).le
    _ = exp (-(l * t)) * prodMean p (fun x ↦ exp (-l * (f x - prodMean p f))) :=
        prodMean_const_mul _ _
    _ ≤ exp (-(l * t)) * exp ((exp (-l) - -l - 1) * prodMean p f) :=
        mul_le_mul_of_nonneg_left (prodMean_exp_le hp0 hp1 hf (-l)) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

omit [Fintype α] [Nonempty α] in
/-- `e^u + e^{-u} ≥ 2 + u²`. -/
private theorem two_add_sq_le_exp_add_exp_neg (u : ℝ) : 2 + u ^ 2 ≤ exp u + exp (-u) := by
  have h : ∑ k ∈ range 2, u ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ cosh u :=
    sum_le_hasSum (range 2) (fun k _ ↦ by
      rw [pow_mul]
      positivity) (Real.hasSum_cosh u)
  have e : ∑ k ∈ range 2, u ^ (2 * k) / ((2 * k).factorial : ℝ) = 1 + u ^ 2 / 2 := by
    simp [sum_range_succ, Nat.factorial]
  rw [e, cosh_eq] at h
  linarith

/-- For a self-bounding `f`, `Var Z ≤ EZ + δ (EZ/2 + 2 (EZ)²)` for `0 < δ ≤ 1` and `δ EZ ≤ 1`. -/
private theorem variance_le_add (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hf : IsSelfBounding f) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδm : δ * prodMean p f ≤ 1) :
    prodMean p (fun x ↦ (f x - prodMean p f) ^ 2) ≤
      prodMean p f + δ * (prodMean p f / 2 + 2 * prodMean p f ^ 2) := by
  set m := prodMean p f with hmd
  set V := prodMean p (fun x ↦ (f x - m) ^ 2)
  have hm0 : 0 ≤ m := prodMean_nonneg hp0 fun x ↦ by
    have h := hf.2 x
    have : 0 ≤ ∑ i, (f x - minCoord f i x) :=
      sum_nonneg fun i _ ↦ sub_nonneg.2 (minCoord_le i x)
    linarith
  set l := √δ with hl
  have hl2 : l ^ 2 = δ := Real.sq_sqrt hδ0.le
  have hl0 : 0 < l := Real.sqrt_pos.2 hδ0
  have hl1 : |l| ≤ 1 := by
    rw [abs_of_pos hl0]
    exact Real.sqrt_le_one.2 hδ1
  have hl1' : |-l| ≤ 1 := by rwa [abs_neg]
  have hup := prodMean_exp_le hp0 hp1 hf l
  have hdn := prodMean_exp_le hp0 hp1 hf (-l)
  have hlow : 2 + δ * V ≤ prodMean p (fun x ↦ exp (l * (f x - m))) +
      prodMean p (fun x ↦ exp (-l * (f x - m))) := by
    rw [← prodMean_add, ← prodMean_const hp1 2, ← prodMean_const_mul, ← prodMean_add]
    refine prodMean_mono hp0 fun x ↦ ?_
    have h := two_add_sq_le_exp_add_exp_neg (l * (f x - m))
    rw [show -l * (f x - m) = -(l * (f x - m)) by ring, ← hl2]
    nlinarith
  have ha : |exp l - 1 - l| ≤ l ^ 2 := abs_exp_sub_one_sub_id_le hl1
  have hb : |exp (-l) - 1 - -l| ≤ (-l) ^ 2 := abs_exp_sub_one_sub_id_le hl1'
  set a := (exp l - l - 1) * m
  set b := (exp (-l) - -l - 1) * m
  have ha0 : 0 ≤ a := mul_nonneg (by linarith [add_one_le_exp l]) hm0
  have hb0 : 0 ≤ b := mul_nonneg (by linarith [add_one_le_exp (-l)]) hm0
  have ha1 : a ≤ δ * m := by
    rw [← hl2]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 ha).2]) hm0
  have hb1 : b ≤ δ * m := by
    rw [← hl2]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(abs_le.1 hb).2]) hm0
  have hea : exp a ≤ 1 + a + a ^ 2 := by
    have := abs_exp_sub_one_sub_id_le (x := a) (by rw [abs_of_nonneg ha0]; linarith)
    linarith [(abs_le.1 this).2]
  have heb : exp b ≤ 1 + b + b ^ 2 := by
    have := abs_exp_sub_one_sub_id_le (x := b) (by rw [abs_of_nonneg hb0]; linarith)
    linarith [(abs_le.1 this).2]
  have hcosh : exp l + exp (-l) ≤ 2 + δ + δ ^ 2 / 2 := by
    have h1 := cosh_le_exp_half_sq l
    have h2 := abs_exp_sub_one_sub_id_le (x := l ^ 2 / 2)
      (by rw [abs_of_nonneg (by positivity)]; nlinarith)
    rw [cosh_eq] at h1
    rw [hl2] at h2
    have := (abs_le.1 h2).2
    rw [hl2] at h1
    nlinarith
  have hab : a + b ≤ m * (δ + δ ^ 2 / 2) := by
    have : a + b = m * (exp l + exp (-l) - 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hm0
  have hsq : a ^ 2 + b ^ 2 ≤ 2 * (δ * m) ^ 2 := by nlinarith
  have hsum : 2 + δ * V ≤ 2 + m * (δ + δ ^ 2 / 2) + 2 * (δ * m) ^ 2 := by
    have := hlow.trans (add_le_add hup hdn)
    nlinarith
  have hdiv : δ * V ≤ δ * (m + δ * (m / 2 + 2 * m ^ 2)) := by nlinarith
  exact le_of_mul_le_mul_left hdiv hδ0

/-- **For independent coordinates with laws on a finite set and a self-bounding function $f$ with
$\mathbb E Z > 0$, $Z$ exceeds its mean by $t \ge 0$ with probability at most
$\exp(-t^2/(2 \mathbb E Z + 2t/3))$ and falls below it by $t$ with probability at most
$\exp(-t^2/(2 \mathbb E Z))$; for every self-bounding $f$, the variance of $Z$ is at most
$\mathbb E Z$.** Let $\alpha$ be a finite set and $p_1, \dots, p_n$ probability laws on $\alpha$, so
that $p_i(a) \ge 0$ and $\sum_a p_i(a) = 1$. The coordinates $x_1, \dots, x_n$ of a point
$x \in \alpha^n$ are drawn independently, $x_i$ with the law $p_i$; the mean of a function $h$ of
$x$ is the finite sum $\mathbb E h = \sum_x \prod_i p_i(x_i)\, h(x)$, and the mean of the indicator
of an event is its probability. For $f : \alpha^n \to \mathbb R$ let $f_i(x)$ be the least value of
$f$ when the coordinate $i$ of $x$ is changed, the minimum running over all values in $\alpha$, also
those of probability $0$; $f$ is self-bounding if $f(x) - f_i(x) \le 1$ for every $x$ and $i$ and
$\sum_i (f(x) - f_i(x)) \le f(x)$ for every $x$. Let $Z = f(x)$ and $\varphi(u) = e^u - u - 1$. Then

1. if $\mathbb E Z > 0$ and $t \ge 0$,
   $P(Z \ge \mathbb E Z + t) \le \exp(-t^2/(2 \mathbb E Z + 2t/3))$;
2. if $\mathbb E Z > 0$ and $t \ge 0$, $P(Z \le \mathbb E Z - t) \le \exp(-t^2/(2 \mathbb E Z))$;
3. $\mathbb E (Z - \mathbb E Z)^2 \le \mathbb E Z$.

Source: the two tails, for self-bounding functions of independent variables, are from S. Boucheron,
G. Lugosi and P. Massart, *A sharp concentration inequality with applications*, Random Structures &
Algorithms 16 (2000), 277–292 (not read; unverified). Item 3, for self-bounding functions of
independent variables, is also in S. Boucheron, G. Lugosi and P. Massart, *Concentration
Inequalities*, 2013, Chapter 3 (not read; unverified), as a consequence of the Efron–Stein
inequality, since a change of the coordinate $i$ leaves $f_i$ as it is, so that the mean square of
the change of $f$ when $x_i$ is drawn afresh is at most $2\,\mathbb E (f - f_i)^2 \le 2\,\mathbb E
(f - f_i)$; that inequality is proved for symmetric functions of coordinates with the same law by B.
Efron and C. Stein, "The Jackknife Estimate of Variance", Annals of Statistics 9 (1981), DOI
10.1214/aos/1176345462 (not read; unverified), and for any function of independent coordinates by J.
M. Steele, *An Efron–Stein inequality for nonsymmetric statistics*, Annals of Statistics 14 (1986)
(not read; unverified). Derived here: this form for laws on a finite set, with the proofs. With $m =
\mathbb E Z$, the following cases also follow from other results. For $n \ge 1$, item 1 when $4m +
4t/3 \ge n$ and item 2 when $4m \ge n$ also follow from the bounded differences inequality, which
bounds each tail by $\exp(-2t^2/n)$, since $f$ changes by at most $1$ when one coordinate changes:
C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989, London
Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989, 148–188 (not read;
unverified); M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
University Press, 2019, §2.2 (the bounded differences inequality) (not read; unverified); for one
model, that is for a sum $Z$ of $n$ independent scores with values in $[0, 1]$, this is Hoeffding's
inequality for averages: for the upper tail, F. Bach, *Learning Theory from First Principles*, MIT
Press (2024), Section 1.2.1, Proposition 1.2 (stated for $Z_i \in [0, 1]$) and the first bullet
after Corollary 1.1 (the range $[a, b]$) (not read; unverified); W. Hoeffding, J. Amer. Statist.
Assoc. 58 (1963), Theorem 2 (not read; unverified); for the lower tail, W. Hoeffding, J. Amer.
Statist. Assoc. 58 (1963), Theorem 2, applied to $-Z_i$ (not read; unverified); F. Bach, *Learning
Theory from First Principles*, MIT Press (2024), Section 1.2.1, proof of Corollary 1.1 (not read;
unverified). For one model and $t > 0$, item 1 is the one-sided tail bound for sums of independent
centred variables bounded by $M$ with total variance at most $V$, taken with $M = 1$ and $V = m$: S.
Bernstein (1924) (not read; unverified); see Boucheron, Lugosi and Massart, *Concentration
Inequalities* (2013), Section 2.7 (not read; unverified); for scores $0$ or $1$ it also follows from
the Chernoff bound for the Poisson-binomial upper tail at the cutoff $\lceil m + t \rceil$, with the
relative deviation $u = t/m$ and $(1 + u) \log(1 + u) - u \ge u^2/(2 + 2u/3)$: E. Birmelé,
*Detecting local network motifs*, Electron. J. Statist. 6 (2012), 908–933, eq. (2.3) (not read;
unverified). -/
theorem tails_and_variance (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hf : IsSelfBounding f) :
    (∀ t, 0 ≤ t → 0 < prodMean p f →
      prodMean p (fun x ↦ if prodMean p f + t ≤ f x then 1 else 0) ≤
        exp (-(t ^ 2 / (2 * prodMean p f + 2 * t / 3)))) ∧
    (∀ t, 0 ≤ t → 0 < prodMean p f →
      prodMean p (fun x ↦ if f x ≤ prodMean p f - t then 1 else 0) ≤
        exp (-(t ^ 2 / (2 * prodMean p f)))) ∧
    prodMean p (fun x ↦ (f x - prodMean p f) ^ 2) ≤ prodMean p f := by
  have hm0 : 0 ≤ prodMean p f := prodMean_nonneg hp0 fun x ↦ by
    have h := hf.2 x
    have : 0 ≤ ∑ i, (f x - minCoord f i x) :=
      sum_nonneg fun i _ ↦ sub_nonneg.2 (minCoord_le i x)
    linarith
  refine ⟨fun t ht hm ↦ ?_, fun t ht hm ↦ ?_, ?_⟩
  · set m := prodMean p f
    have hD : 0 < m + t / 3 := by positivity
    have hl0 : 0 ≤ t / (m + t / 3) := div_nonneg ht hD.le
    have hl3 : t / (m + t / 3) < 3 := by
      rw [div_lt_iff₀ hD]
      nlinarith
    refine (upper_chernoff hp0 hp1 hf hl0).trans (exp_le_exp.2 ?_)
    have hb : exp (t / (m + t / 3)) - 1 - t / (m + t / 3) ≤
        (t / (m + t / 3)) ^ 2 / (2 * (1 - t / (m + t / 3) / 3)) := by
      rw [← div_div]
      exact _root_.exp_sub_one_sub_le hl0 hl3
    have h1 : 1 - t / (m + t / 3) / 3 = m / (m + t / 3) := by
      field_simp
      ring
    calc -(t / (m + t / 3) * t) + (exp (t / (m + t / 3)) - t / (m + t / 3) - 1) * m
        ≤ -(t / (m + t / 3) * t) +
          (t / (m + t / 3)) ^ 2 / (2 * (1 - t / (m + t / 3) / 3)) * m := by
          gcongr
          linarith
      _ = -(t ^ 2 / (2 * m + 2 * t / 3)) := by
          rw [h1]
          field_simp
          ring
  · set m := prodMean p f
    have hl0 : 0 ≤ t / m := div_nonneg ht hm.le
    refine (lower_chernoff hp0 hp1 hf hl0).trans (exp_le_exp.2 ?_)
    have hb := MathlibExt.Analysis.ODE.TimeStepping.ThetaRule.exp_neg_le_quadratic hl0
    calc -(t / m * t) + (exp (-(t / m)) + t / m - 1) * m ≤
        -(t / m * t) + ((t / m) ^ 2 / 2) * m := by
          gcongr
          linarith
      _ = -(t ^ 2 / (2 * m)) := by
          field_simp
          ring
  · set m := prodMean p f
    set C := m / 2 + 2 * m ^ 2
    have hlim : Tendsto (fun δ : ℝ ↦ m + δ * C) (𝓝[>] 0) (𝓝 m) := by
      have : Tendsto (fun δ : ℝ ↦ m + δ * C) (𝓝 0) (𝓝 (m + 0 * C)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      rw [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    have hpos : (0 : ℝ) < min 1 (1 / (m + 1)) := lt_min one_pos (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    have hδ1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
    have hδm : δ * m ≤ 1 := by
      have h := hδ.2.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [hδ.1]
    exact variance_le_add hp0 hp1 hf hδ.1 hδ1 hδm

/-- **For a finite nonempty set of values, the number of different values among the coordinates is a
self-bounding function.** Let $\alpha$ be a finite nonempty set and $n \ge 0$, and for
$x \in \alpha^n$ let $f(x) = |\{x_1, \dots, x_n\}|$. For a coordinate $i$ let $f_i(x)$ be the least
value of $f$ when $x_i$ is changed, the minimum running over all values in $\alpha$. Then for every
$x$:

1. $f(x) - f_i(x) \le 1$ for every $i$;
2. $\sum_i (f(x) - f_i(x)) \le f(x)$.

Source: derived here. -/
theorem isSelfBounding_card_image [DecidableEq α] :
    IsSelfBounding (fun x : Fin n → α ↦ ((univ.image x).card : ℝ)) := by
  have hsub : ∀ (x : Fin n → α) (i : Fin n) (a : α),
      (univ.erase i).image x ⊆ univ.image (update x i a) := by
    intro x i a b hb
    rw [mem_image] at hb ⊢
    obtain ⟨j, hj, rfl⟩ := hb
    exact ⟨j, mem_univ j, update_of_ne (ne_of_mem_erase hj) _ _⟩
  have hins : ∀ (x : Fin n → α) (i : Fin n),
      univ.image x = insert (x i) ((univ.erase i).image x) := by
    intro x i
    rw [← image_insert, insert_erase (mem_univ i)]
  have hdiff : ∀ x i, ((univ.image x).card : ℝ) -
      minCoord (fun x : Fin n → α ↦ ((univ.image x).card : ℝ)) i x ≤
        if x i ∈ (univ.erase i).image x then 0 else 1 := by
    intro x i
    rw [sub_le_comm, minCoord]
    refine le_inf' _ _ fun a _ ↦ ?_
    have hc := card_le_card (hsub x i a)
    split_ifs with h
    · rw [hins x i, insert_eq_of_mem h, sub_zero]
      exact_mod_cast hc
    · rw [hins x i, card_insert_of_notMem h]
      push_cast
      linarith [(Nat.cast_le (α := ℝ)).2 hc]
  refine ⟨fun x i ↦ (hdiff x i).trans (by split_ifs <;> norm_num), fun x ↦ ?_⟩
  refine (sum_le_sum fun i _ ↦ hdiff x i).trans ?_
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
  dsimp only
  exact_mod_cast card_le_card_of_injOn x (fun i _ ↦ mem_image_of_mem x (mem_univ i)) (by
    intro i hi j hj hij
    by_contra hne
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi
    exact hi (mem_image.2 ⟨j, mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩, hij.symm⟩))

/-- **For a nonempty finite set of models with scores in $[0, 1]$, the best total score is a
self-bounding function.** Let $\alpha$ be a finite nonempty set, $H$ a finite nonempty set of
models, $n \ge 0$, and $s_h(i, a) \in [0, 1]$ the score of the model $h$ on the question $i$ when
the coordinate $i$ is $a$. For $x \in \alpha^n$ let $f(x) = \max_h \sum_i s_h(i, x_i)$, and for a
coordinate $i$ let $f_i(x)$ be the least value of $f$ when $x_i$ is changed, the minimum running
over all values in $\alpha$. Then for every $x$:

1. $f(x) - f_i(x) \le 1$ for every $i$;
2. $\sum_i (f(x) - f_i(x)) \le f(x)$.

Source: derived here. -/
theorem isSelfBounding_sup_sum {H : Type*} [Fintype H] [Nonempty H] (s : H → Fin n → α → ℝ)
    (hs0 : ∀ h i a, 0 ≤ s h i a) (hs1 : ∀ h i a, s h i a ≤ 1) :
    IsSelfBounding (fun x : Fin n → α ↦ univ.sup' univ_nonempty fun h ↦ ∑ i, s h i (x i)) := by
  have hupd : ∀ (h : H) (x : Fin n → α) (i : Fin n) (a : α),
      ∑ j, s h j (update x i a j) = ∑ j, s h j (x j) - s h i (x i) + s h i a := by
    intro h x i a
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j ↦ s h j (x j)) (mem_univ i)]
    simp only [update_self]
    rw [sum_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]]
    ring
  have hdiff : ∀ x : Fin n → α, ∃ h, (univ.sup' univ_nonempty fun h ↦ ∑ j, s h j (x j)) =
      ∑ j, s h j (x j) ∧ ∀ i', (univ.sup' univ_nonempty fun h ↦ ∑ j, s h j (x j)) -
        minCoord (fun x : Fin n → α ↦ univ.sup' univ_nonempty fun h ↦ ∑ j, s h j (x j)) i' x ≤
          s h i' (x i') := by
    intro x
    obtain ⟨h, -, hh⟩ := exists_mem_eq_sup' univ_nonempty fun h ↦ ∑ j, s h j (x j)
    refine ⟨h, hh, fun i' ↦ ?_⟩
    rw [sub_le_comm, minCoord]
    refine le_inf' _ _ fun a _ ↦ ?_
    refine le_trans ?_ (le_sup' (fun h ↦ ∑ j, s h j (update x i' a j)) (mem_univ h))
    rw [hupd, hh]
    linarith [hs0 h i' a]
  refine ⟨fun x i ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨h, -, hle⟩ := hdiff x
    exact (hle i).trans (hs1 h i (x i))
  · obtain ⟨h, hh, hle⟩ := hdiff x
    exact (sum_le_sum fun i' _ ↦ hle i').trans hh.symm.le

end MathlibExt.Probability.Concentration.SelfBoundingFunctions
