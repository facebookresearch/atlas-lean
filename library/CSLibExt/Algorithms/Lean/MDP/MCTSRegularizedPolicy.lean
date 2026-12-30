/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monte Carlo tree search as regularized policy optimization

At a node of a search tree, with a finite set $A$ of actions, prior weights $\pi(a) > 0$, action
values $q(a)$ and a regularization strength $\lambda > 0$, consider the policy
$\bar\pi(a) = \lambda\pi(a)/(\alpha - q(a))$, where the normalizer $\alpha > \max_a q(a)$ makes
$\bar\pi$ sum to one. It maximizes the expected value $\sum_a q(a) y(a)$ minus $\lambda$ times
$\sum_a \pi(a)\log(\pi(a)/y(a))$, over positive probability vectors $y$; when $\pi$ is also a
probability vector, this sum is the Kullback–Leibler divergence $\mathrm{KL}(\pi \,\|\, y)$.

## Main results

* For a positive probability vector $\pi$, the normalizer exists and is unique, and
  $\max_b (q(b) + \lambda\pi(b)) \le \alpha \le \max_b q(b) + \lambda$.
* The policy $\bar\pi$ is a positive probability vector and the unique maximizer of the
  regularized objective.

The divergence here has the prior in its first argument. The KL-regularized optimum of
`CSLibExt.MachineLearning.KLRegularizedOptimalPolicy` penalizes the divergence in the other order,
and its maximizer is the exponentially tilted prior, not this rational form.

## References

* J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko, I. Antonoglou and R. Munos,
  *Monte-Carlo Tree Search as Regularized Policy Optimization*, ICML 2020 (not read; unverified),
  as background.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.MCTSRegularizedPolicy

open Finset Real

variable {A : Type*} [Fintype A]

-- The regularized objective `∑ q y - λ ∑ π log (π / y)` of a vector `y`.
@[nolint docBlame]
noncomputable def objective (lam : ℝ) (p q y : A → ℝ) : ℝ :=
  ∑ a, q a * y a - lam * ∑ a, p a * Real.log (p a / y a)

-- The regularized policy `λ π(a) / (α - q(a))`.
@[nolint docBlame]
noncomputable def regularizedPolicy (lam : ℝ) (p q : A → ℝ) (α : ℝ) (a : A) : ℝ :=
  lam * p a / (α - q a)

/-- **Normalizer of the regularized policy.** Let $A$ be a finite nonempty set of actions, $\pi$ a
probability vector on $A$ with $\pi(a) > 0$ for every $a$, $q : A \to \mathbb{R}$ and $\lambda > 0$.
There is exactly one real number $\alpha$ with $\alpha > q(a)$ for every $a$ and

$$\sum_{a \in A} \frac{\lambda\,\pi(a)}{\alpha - q(a)} = 1.$$

Every such $\alpha$ satisfies $q(b) + \lambda\pi(b) \le \alpha$ for every $b$, and
$\alpha \le q(b) + \lambda$ for some $b$, that is,
$\max_b (q(b) + \lambda\pi(b)) \le \alpha \le \max_b q(b) + \lambda$.

Source: derived here. Background: J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko,
I. Antonoglou and R. Munos, *Monte-Carlo Tree Search as Regularized Policy Optimization*, ICML
2020 (not read; unverified). -/
theorem exists_unique_normalizer [Nonempty A] {lam : ℝ} (hlam : 0 < lam) {p : A → ℝ}
    (hp : ∀ a, 0 < p a) (hsum : ∑ a, p a = 1) (q : A → ℝ) :
    (∃! α : ℝ, (∀ a, q a < α) ∧ ∑ a, lam * p a / (α - q a) = 1) ∧
    ∀ α : ℝ, (∀ a, q a < α) → ∑ a, lam * p a / (α - q a) = 1 →
      (∀ b, q b + lam * p b ≤ α) ∧ ∃ b, α ≤ q b + lam := by
  -- the bounds, for every normalizer
  have hbounds : ∀ α : ℝ, (∀ a, q a < α) → ∑ a, lam * p a / (α - q a) = 1 →
      (∀ b, q b + lam * p b ≤ α) ∧ ∃ b, α ≤ q b + lam := by
    intro α hα hf
    have hpos : ∀ a, 0 < lam * p a / (α - q a) := fun a =>
      div_pos (mul_pos hlam (hp a)) (sub_pos.2 (hα a))
    refine ⟨fun b => ?_, ?_⟩
    · have hle : lam * p b / (α - q b) ≤ 1 := by
        rw [← hf]
        exact single_le_sum (fun a _ => (hpos a).le) (mem_univ b)
      rw [div_le_one (sub_pos.2 (hα b))] at hle
      linarith
    · by_contra hcon
      simp only [not_exists, not_le] at hcon
      have hlt : ∑ a, lam * p a / (α - q a) < ∑ a, p a := by
        refine sum_lt_sum_of_nonempty univ_nonempty fun a _ => ?_
        have h1 : lam < α - q a := by linarith [hcon a]
        rw [div_lt_iff₀ (sub_pos.2 (hα a))]
        nlinarith [hp a]
      linarith
  refine ⟨?_, hbounds⟩
  -- existence, by the intermediate value theorem
  obtain ⟨b0, -, hb0⟩ := exists_max_image univ (fun b => q b + lam * p b) univ_nonempty
  obtain ⟨b1, -, hb1⟩ := exists_max_image univ q univ_nonempty
  have hp1 : ∀ a, p a ≤ 1 := fun a =>
    hsum ▸ single_le_sum (fun b _ => (hp b).le) (mem_univ a)
  have hlo : ∀ a, q a < q b0 + lam * p b0 := fun a => by
    have h1 : q a + lam * p a ≤ q b0 + lam * p b0 := hb0 a (mem_univ a)
    have h2 := mul_pos hlam (hp a)
    linarith
  have hlohi : q b0 + lam * p b0 ≤ q b1 + lam := by
    have := hb1 b0 (mem_univ _)
    nlinarith [hp1 b0]
  have hcont : ContinuousOn (fun α : ℝ => ∑ a, lam * p a / (α - q a))
      (Set.Icc (q b0 + lam * p b0) (q b1 + lam)) := by
    refine continuousOn_finsetSum _ fun a _ => ?_
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx =>
      (sub_pos.2 ((hlo a).trans_le hx.1)).ne'
  have hflo : 1 ≤ ∑ a, lam * p a / (q b0 + lam * p b0 - q a) := by
    have hterm : lam * p b0 / (q b0 + lam * p b0 - q b0) = 1 := by
      rw [add_sub_cancel_left, div_self (mul_pos hlam (hp b0)).ne']
    rw [← hterm]
    exact single_le_sum (fun a _ =>
      (div_pos (mul_pos hlam (hp a)) (sub_pos.2 (hlo a))).le) (mem_univ b0)
  have hfhi : ∑ a, lam * p a / (q b1 + lam - q a) ≤ 1 := by
    rw [← hsum]
    refine sum_le_sum fun a _ => ?_
    have hq : q a ≤ q b1 := hb1 a (mem_univ a)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hp a]
  obtain ⟨α, hαI, hfα⟩ := intermediate_value_Icc' hlohi hcont ⟨hfhi, hflo⟩
  have hαq : ∀ a, q a < α := fun a => (hlo a).trans_le hαI.1
  refine ⟨α, ⟨hαq, hfα⟩, ?_⟩
  -- uniqueness: the sum is strictly decreasing in the normalizer
  rintro β ⟨hβq, hfβ⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : ∑ a, lam * p a / (α - q a) < ∑ a, lam * p a / (β - q a) :=
      sum_lt_sum_of_nonempty univ_nonempty fun a _ =>
        div_lt_div_of_pos_left (mul_pos hlam (hp a)) (sub_pos.2 (hβq a)) (by linarith)
    simp only at hfα
    linarith
  · have : ∑ a, lam * p a / (β - q a) < ∑ a, lam * p a / (α - q a) :=
      sum_lt_sum_of_nonempty univ_nonempty fun a _ =>
        div_lt_div_of_pos_left (mul_pos hlam (hp a)) (sub_pos.2 (hαq a)) (by linarith)
    simp only at hfα
    linarith

-- The objective of a positive vector, with the logarithm of the ratio split.
private theorem objective_eq (lam : ℝ) {p : A → ℝ} (hp : ∀ a, 0 < p a) (q : A → ℝ) {z : A → ℝ}
    (hz : ∀ a, 0 < z a) :
    objective lam p q z =
      ∑ a, (q a * z a + lam * p a * Real.log (z a)) - lam * ∑ a, p a * Real.log (p a) := by
  rw [objective, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by rw [Real.log_div (hp a).ne' (hz a).ne']; ring

/-- **The regularized policy maximizes the regularized objective.** Let $A$ be a finite set of
actions, $\pi : A \to \mathbb{R}$ with $\pi(a) > 0$ for every $a$, $q : A \to \mathbb{R}$,
$\lambda > 0$, and $\alpha$ a real number with $\alpha > q(a)$ for every $a$ and
$\sum_a \lambda\pi(a)/(\alpha - q(a)) = 1$. Let $\bar\pi(a) = \lambda\pi(a)/(\alpha - q(a))$ and,
for $y : A \to \mathbb{R}$,

$$J(y) = \sum_{a \in A} q(a)\, y(a) - \lambda \sum_{a \in A} \pi(a) \log\frac{\pi(a)}{y(a)},$$

where $\log$ is the natural logarithm; when $\pi$ and $y$ are positive probability vectors, the last
sum is the Kullback–Leibler divergence $\mathrm{KL}(\pi \,\|\, y)$. Then $\bar\pi(a) > 0$ for every
$a$, $\sum_a \bar\pi(a) = 1$, and for every $y$ with $y(a) > 0$ for every $a$ and $\sum_a y(a) = 1$,
$J(y) \le J(\bar\pi)$, with $J(y) < J(\bar\pi)$ when $y \ne \bar\pi$.

Source: derived here. Background: J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko,
I. Antonoglou and R. Munos, *Monte-Carlo Tree Search as Regularized Policy Optimization*, ICML
2020 (not read; unverified). -/
theorem regularizedPolicy_isMax {lam : ℝ} (hlam : 0 < lam) {p : A → ℝ} (hp : ∀ a, 0 < p a)
    (q : A → ℝ) {α : ℝ} (hα : ∀ a, q a < α) (hf : ∑ a, lam * p a / (α - q a) = 1) :
    (∀ a, 0 < regularizedPolicy lam p q α a) ∧ ∑ a, regularizedPolicy lam p q α a = 1 ∧
    ∀ y : A → ℝ, (∀ a, 0 < y a) → ∑ a, y a = 1 →
      objective lam p q y ≤ objective lam p q (regularizedPolicy lam p q α) ∧
      (y ≠ regularizedPolicy lam p q α →
        objective lam p q y < objective lam p q (regularizedPolicy lam p q α)) := by
  set π := regularizedPolicy lam p q α with hπdef
  have hπ : ∀ a, 0 < π a := fun a => div_pos (mul_pos hlam (hp a)) (sub_pos.2 (hα a))
  have hπsum : ∑ a, π a = 1 := hf
  refine ⟨hπ, hπsum, fun y hy hysum => ?_⟩
  -- the termwise inequality `log (y / π) ≤ y / π - 1`, weighted by `λ π(a) = (α - q(a)) π̄(a)`
  have hweight : ∀ a, lam * p a = (α - q a) * π a := fun a => by
    rw [hπdef, regularizedPolicy]
    field_simp [(sub_pos.2 (hα a)).ne']
  have key : ∀ a, (Real.log (y a / π a) ≤ y a / π a - 1) →
      q a * y a + lam * p a * Real.log (y a) ≤
        q a * π a + lam * p a * Real.log (π a) + α * (y a - π a) := by
    intro a h
    rw [Real.log_div (hy a).ne' (hπ a).ne'] at h
    have hc : 0 ≤ (α - q a) * π a := (mul_pos (sub_pos.2 (hα a)) (hπ a)).le
    have h2 := mul_le_mul_of_nonneg_left h hc
    have h3 : (α - q a) * π a * (y a / π a - 1) = (α - q a) * (y a - π a) := by
      field_simp [(hπ a).ne']
    rw [hweight a]
    nlinarith
  have keylt : ∀ a, (Real.log (y a / π a) < y a / π a - 1) →
      q a * y a + lam * p a * Real.log (y a) <
        q a * π a + lam * p a * Real.log (π a) + α * (y a - π a) := by
    intro a h
    rw [Real.log_div (hy a).ne' (hπ a).ne'] at h
    have hc : 0 < (α - q a) * π a := mul_pos (sub_pos.2 (hα a)) (hπ a)
    have h2 := mul_lt_mul_of_pos_left h hc
    have h3 : (α - q a) * π a * (y a / π a - 1) = (α - q a) * (y a - π a) := by
      field_simp [(hπ a).ne']
    rw [hweight a]
    nlinarith
  have hrhs : ∑ a, (q a * π a + lam * p a * Real.log (π a) + α * (y a - π a)) =
      ∑ a, (q a * π a + lam * p a * Real.log (π a)) := by
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hysum, hπsum, sub_self, mul_zero, add_zero]
  rw [objective_eq lam hp q hy, objective_eq lam hp q hπ]
  refine ⟨?_, fun hne => ?_⟩
  · have hsum := sum_le_sum fun a (_ : a ∈ univ) =>
      key a (Real.log_le_sub_one_of_pos (div_pos (hy a) (hπ a)))
    rw [hrhs] at hsum
    linarith
  · obtain ⟨a0, ha0⟩ := Function.ne_iff.1 hne
    have hne1 : y a0 / π a0 ≠ 1 := fun h => ha0 ((div_eq_one_iff_eq (hπ a0).ne').1 h)
    have hsum := sum_lt_sum
      (fun a (_ : a ∈ univ) => key a (Real.log_le_sub_one_of_pos (div_pos (hy a) (hπ a))))
      ⟨a0, mem_univ a0, keylt a0 (Real.log_lt_sub_one_of_pos (div_pos (hy a0) (hπ a0)) hne1)⟩
    rw [hrhs] at hsum
    linarith

end Cslib.Algorithms.Lean.MarkovDecision.MCTSRegularizedPolicy
