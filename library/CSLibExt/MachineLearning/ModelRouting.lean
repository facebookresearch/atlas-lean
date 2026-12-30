/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sending a prompt to the large model for the gain, not for the doubt

A small model answers every prompt, and some of the prompts may be sent to a large, expensive
model, within a budget. Which ones? Here a router that sends the prompts of positive gain by
decreasing gain, the difference of the success probabilities of the two models, is shown to be
optimal within the budget. Another rule sends first the prompts on which the small model is least
sure, with its success probability as confidence, and none of negative gain. It is optimal when the
gain does not increase with this confidence; otherwise it can gain nothing.

The prompts form a finite set `X` with weights `m x ≥ 0`; `q x` and `Q x` are the success
probabilities of the small and of the large model, and `g x = Q x - q x` is the gain. A router
sends `x` to the large model with probability `φ x ∈ [0, 1]`; its cost is `∑ m φ` and its
accuracy is `∑ m (q + φ g)`. The budget is `ρ`.

* For `ρ ≥ 0` there are a router of cost at most `ρ`, a threshold `t ≥ 0` and a number
  `c ∈ [0, 1]` such that the router sends every prompt with `g > t`, none with `g < t`, those with
  `g = t` with probability `c` and none with `g ≤ 0`, spends the whole budget if `t > 0`, and has
  the largest accuracy among the routers of cost at most `ρ`.
* If `g x ≥ g y` whenever `q x ≤ q y`, a router that sends the prompts of least `q` first, never a
  prompt of negative gain, and either has cost `ρ` or sends every prompt of positive gain, is at
  least as accurate as every router of cost at most `ρ`.
* With hard prompts, on which both models are right with probability `h`, and easy prompts, on
  which the small model is right with probability `e` and the large one always, of weight `1/2`
  each, `h ≤ e ≤ 1` and `0 ≤ ρ ≤ 1/2`: sending the prompts of least `q` gains nothing, sending
  prompts at random gains `ρ (1 - e) / 2`, and sending easy prompts gains `ρ (1 - e)`, the most
  possible.
* On a nonempty set of prompts, if an estimate `ĝ` of the gain is within `ε` of `g` everywhere,
  a router with nonnegative values and cost at most `ρ` that sends every prompt with `ĝ > t`,
  none with `ĝ < t`, for a threshold `t ≥ 0`, and spends the whole budget if `t > 0`, loses at
  most `2 ρ ε` of accuracy against every router of cost at most `ρ`.

## Statements

* `exists_threshold_router`: the threshold rule on the gain.
* `doubt_router_optimal`: when sending the least sure prompts is enough.
* `hard_easy_routing`: when it is not.
* `estimated_gain_router_le`: with an estimate of the gain.

## References

* L. Chen, M. Zaharia and J. Zou, *FrugalGPT: How to Use Large Language Models While Reducing
  Cost and Improving Performance*, 2023 (not read; unverified).
* J. Neyman and E. S. Pearson, *On the problem of the most efficient tests of statistical
  hypotheses*, Phil. Trans. R. Soc. Lond. A 231 (1933), 289–337, DOI `10.1098/rsta.1933.0009` (not
  read; unverified).
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Theorem 3.2.1 (i)–(ii)
  (not read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.ModelRouting

variable {X : Type*} [Fintype X]

-- The cost of a router `φ`: the weight `∑ m φ` of the prompts that it sends to the large model.
@[nolint docBlame]
def routingCost (m φ : X → ℝ) : ℝ := ∑ x, m x * φ x

-- The accuracy of a router `φ`: `∑ m (q + φ (Q - q))`, where `q` and `Q` are the success
-- probabilities of the small and of the large model.
@[nolint docBlame]
def routingAccuracy (m q Q φ : X → ℝ) : ℝ := ∑ x, m x * (q x + φ x * (Q x - q x))

-- The accuracy is the accuracy of the small model plus the weighted gain of the prompts sent.
private theorem routingAccuracy_eq (m q Q φ : X → ℝ) :
    routingAccuracy m q Q φ = ∑ x, m x * q x + ∑ x, m x * φ x * (Q x - q x) := by
  simp only [routingAccuracy, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

-- A router that sends every prompt of gain above `t ≥ 0`, none of gain below `t`, and spends the
-- whole budget when `t > 0`, has the largest weighted gain among the routers within the budget.
private theorem sum_le_of_threshold {m g φ ψ : X → ℝ} (hm : ∀ x, 0 ≤ m x) {ρ t : ℝ}
    (ht : 0 ≤ t) (hpos : ∀ x, 0 < φ x → t ≤ g x)
    (hlt : ∀ x, φ x < 1 → g x ≤ t) (hfull : t = 0 ∨ routingCost m φ = ρ)
    (hψ : ∀ x, ψ x ∈ Set.Icc 0 1) (hψc : routingCost m ψ ≤ ρ) :
    ∑ x, m x * ψ x * g x ≤ ∑ x, m x * φ x * g x := by
  -- Every term `(φ - ψ) (g - t)` is nonnegative.
  have hterm : ∀ x, 0 ≤ m x * ((φ x - ψ x) * (g x - t)) := fun x ↦ by
    refine mul_nonneg (hm x) ?_
    rcases lt_trichotomy (φ x) (ψ x) with h | h | h
    · have := hlt x (h.trans_le (hψ x).2)
      nlinarith
    · rw [h, sub_self, zero_mul]
    · have := hpos x (lt_of_le_of_lt (hψ x).1 h)
      nlinarith
  have hsplit : ∑ x, m x * φ x * g x - ∑ x, m x * ψ x * g x =
      ∑ x, m x * ((φ x - ψ x) * (g x - t)) + t * (routingCost m φ - routingCost m ψ) := by
    simp only [routingCost, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h1 : 0 ≤ ∑ x, m x * ((φ x - ψ x) * (g x - t)) := Finset.sum_nonneg fun x _ ↦ hterm x
  have h2 : 0 ≤ t * (routingCost m φ - routingCost m ψ) := by
    rcases hfull with h | h
    · rw [h, zero_mul]
    · rw [h]; exact mul_nonneg ht (by linarith)
  linarith

/-- **For every budget there is a router that sends the prompts of gain above a threshold, and none
below, with the largest accuracy among the routers within the budget.** Let $X$ be a finite set of
prompts with weights $m(x) \ge 0$, and let $q(x)$ and $Q(x)$ be the success probabilities of a
small and of a large model on the prompt $x$, with gain $g(x) = Q(x) - q(x)$. A router sends each
prompt $x$ to the large model with a probability $\varphi(x) \in [0, 1]$; its cost is
$\sum_x m(x) \varphi(x)$ and its accuracy is $\sum_x m(x) (q(x) + \varphi(x) g(x))$. Let
$\rho \ge 0$. Then there are a router $\varphi$, a threshold $t \ge 0$ and a number $c \in [0, 1]$
such that:

1. the cost of $\varphi$ is at most $\rho$;
2. $\varphi(x) = 1$ if $g(x) > t$, $\varphi(x) = 0$ if $g(x) < t$, and $\varphi(x) = c$ if
   $g(x) = t$;
3. $\varphi(x) = 0$ if $g(x) \le 0$;
4. if $t > 0$, the cost of $\varphi$ is $\rho$;
5. every router of cost at most $\rho$ has accuracy at most that of $\varphi$.

Source: derived here, except when the weights are positive with sum $1$, the gains are positive
with $\sum_x m(x) g(x) = 1$ and $0 < \rho < 1$, where it is the Neyman–Pearson lemma with an exact
size: J. Neyman and E. S. Pearson (1933), DOI `10.1098/rsta.1933.0009`; E. L. Lehmann and J. P.
Romano, *Testing Statistical Hypotheses*, 3rd ed., Theorem 3.2.1 (i)–(ii) (not read; unverified).
Background: L. Chen, M. Zaharia and J. Zou, *FrugalGPT: How to Use Large Language Models While
Reducing Cost and Improving Performance*, 2023 (not read; unverified). -/
theorem exists_threshold_router {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (q Q : X → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ∃ φ : X → ℝ, ∃ t c : ℝ, (∀ x, φ x ∈ Set.Icc 0 1) ∧ 0 ≤ t ∧ c ∈ Set.Icc 0 1 ∧
      routingCost m φ ≤ ρ ∧ (∀ x, t < Q x - q x → φ x = 1) ∧
      (∀ x, Q x - q x < t → φ x = 0) ∧ (∀ x, Q x - q x = t → φ x = c) ∧
      (∀ x, Q x - q x ≤ 0 → φ x = 0) ∧ (0 < t → routingCost m φ = ρ) ∧
      ∀ ψ : X → ℝ, (∀ x, ψ x ∈ Set.Icc 0 1) → routingCost m ψ ≤ ρ →
        routingAccuracy m q Q ψ ≤ routingAccuracy m q Q φ := by
  set g : X → ℝ := fun x ↦ Q x - q x with hg
  have hopt : ∀ (φ : X → ℝ) (t : ℝ), 0 ≤ t → (∀ x, 0 < φ x → t ≤ g x) →
      (∀ x, φ x < 1 → g x ≤ t) → (t = 0 ∨ routingCost m φ = ρ) →
      ∀ ψ : X → ℝ, (∀ x, ψ x ∈ Set.Icc 0 1) → routingCost m ψ ≤ ρ →
        routingAccuracy m q Q ψ ≤ routingAccuracy m q Q φ := by
    intro φ t ht hpos hlt hfull ψ hψ hψc
    rw [routingAccuracy_eq, routingAccuracy_eq]
    have := sum_le_of_threshold (g := g) hm ht hpos hlt hfull hψ hψc
    linarith
  by_cases hA : ∑ x, (if 0 < g x then m x else 0) ≤ ρ
  · -- The budget covers every prompt of positive gain: send exactly those.
    refine ⟨fun x ↦ if 0 < g x then 1 else 0, 0, 0, fun x ↦ ?_, le_rfl, ⟨le_rfl, zero_le_one⟩,
      ?_, fun x hx ↦ ite_eq_left hx, fun x hx ↦ ite_eq_right (by simp only [hg] at hx ⊢; linarith),
      fun x hx ↦ ite_eq_right (by simp only [hg] at hx ⊢; linarith),
      fun x hx ↦ ite_eq_right (by simp only [hg] at hx ⊢; linarith), fun h ↦ absurd h (lt_irrefl 0),
      hopt _ 0 le_rfl (fun x hx ↦ ?_) (fun x hx ↦ ?_) (Or.inl rfl)⟩
    · simp only
      split_ifs <;> norm_num
    · simpa only [routingCost, mul_ite, mul_one, mul_zero] using hA
    · by_contra h
      push Not at h
      simp only [ite_eq_right (not_lt.2 h.le)] at hx
      exact lt_irrefl 0 hx
    · by_contra h
      push Not at h
      simp only [ite_eq_left h] at hx
      exact lt_irrefl 1 hx
  · push Not at hA
    -- The prompts of positive gain whose gain is reached by more than the budget.
    set T := univ.filter fun x ↦ 0 < g x ∧ ρ < ∑ y, if g x ≤ g y then m y else 0 with hT
    have hP : (univ.filter fun x ↦ 0 < g x).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have : ∑ x, (if 0 < g x then m x else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ ite_eq_right (h (Finset.mem_univ x))
      linarith
    obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image _ g hP
    have hx₀T : x₀ ∈ T := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx₀).2, hA.trans_le ?_⟩
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : 0 < g y
      · rw [ite_eq_left hy, ite_eq_left (hmin y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩))]
      · rw [ite_eq_right hy]; split_ifs <;> linarith [hm y]
    obtain ⟨xs, hxsT, hmax⟩ := Finset.exists_max_image T g ⟨x₀, hx₀T⟩
    set t := g xs with ht
    have htpos : 0 < t := (Finset.mem_filter.1 hxsT).2.1
    have hge : ρ < ∑ y, if t ≤ g y then m y else 0 := (Finset.mem_filter.1 hxsT).2.2
    -- Above the threshold the weight fits in the budget.
    have hgt : ∑ y, (if t < g y then m y else 0) ≤ ρ := by
      by_contra h
      push Not at h
      have hU : (univ.filter fun y ↦ t < g y).Nonempty := by
        by_contra hU
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hU
        have : ∑ y, (if t < g y then m y else 0) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ ite_eq_right (hU (Finset.mem_univ y))
        linarith
      obtain ⟨y₀, hy₀, hmin'⟩ := Finset.exists_min_image _ g hU
      have hy₀t : t < g y₀ := (Finset.mem_filter.1 hy₀).2
      have hy₀T : y₀ ∈ T := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, htpos.trans hy₀t, h.trans_le ?_⟩
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hy : t < g y
        · rw [ite_eq_left hy, ite_eq_left (hmin' y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩))]
        · rw [ite_eq_right hy]; split_ifs <;> linarith [hm y]
      linarith [hmax y₀ hy₀T]
    set A := ∑ y, (if t < g y then m y else 0) with hAdef
    set B := ∑ y, (if g y = t then m y else 0) with hBdef
    have hAB : (∑ y, if t ≤ g y then m y else 0) = A + B := by
      rw [hAdef, hBdef, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases lt_trichotomy t (g y) with h | h | h
      · rw [ite_eq_left h.le, ite_eq_left h, ite_eq_right h.ne']; ring
      · rw [ite_eq_left h.le, ite_eq_right (lt_irrefl _ ∘ (h ▸ ·)), ite_eq_left h.symm]; ring
      · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne]; ring
    have hB : 0 < B := by linarith [show 0 ≤ ρ - A by linarith]
    set c := (ρ - A) / B with hc
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hB.le
    have hc1 : c ≤ 1 := (div_le_one hB).2 (by linarith)
    have hcost : routingCost m (fun x ↦ if t < g x then 1 else if g x = t then c else 0) = ρ := by
      have e : ∀ x, m x * (if t < g x then 1 else if g x = t then c else 0) =
          (if t < g x then m x else 0) + c * (if g x = t then m x else 0) := fun x ↦ by
        by_cases h1 : t < g x
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h1.ne']; ring
        · by_cases h2 : g x = t
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
      rw [routingCost, Finset.sum_congr rfl fun x _ ↦ e x, Finset.sum_add_distrib,
        ← Finset.mul_sum, hc]
      field_simp
      ring
    refine ⟨fun x ↦ if t < g x then 1 else if g x = t then c else 0, t, c, fun x ↦ ?_,
      htpos.le, ⟨hc0, hc1⟩, hcost.le, fun x hx ↦ ite_eq_left hx, fun x hx ↦ ?_, fun x hx ↦ ?_,
      fun x hx ↦ ?_, fun _ ↦ hcost, hopt _ t htpos.le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        (Or.inr hcost)⟩
    · simp only
      split_ifs <;> constructor <;> linarith
    · have hx' : g x < t := hx
      change (if t < g x then (1 : ℝ) else if g x = t then c else 0) = 0
      rw [ite_eq_right (not_lt.2 hx'.le), ite_eq_right hx'.ne]
    · have hx' : g x = t := hx
      change (if t < g x then (1 : ℝ) else if g x = t then c else 0) = c
      rw [ite_eq_right (not_lt.2 hx'.le), ite_eq_left hx']
    · have hx' : g x < t := lt_of_le_of_lt hx htpos
      change (if t < g x then (1 : ℝ) else if g x = t then c else 0) = 0
      rw [ite_eq_right (not_lt.2 hx'.le), ite_eq_right hx'.ne]
    · by_contra h
      push Not at h
      simp only [ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne] at hx
      exact lt_irrefl 0 hx
    · by_contra h
      push Not at h
      simp only [ite_eq_left h] at hx
      exact lt_irrefl 1 hx

/-- **When the gain does not increase with the success probability of the small model, no router
within the budget is more accurate than sending the prompts of least success probability first, up
to the budget or to the last positive gain.** Let $X$ be a finite set of prompts with weights
$m(x) \ge 0$, and let $q(x)$ and $Q(x)$ be the success probabilities of a small and of a large
model on the prompt $x$, with gain $g(x) = Q(x) - q(x)$. A router sends each prompt $x$ to the
large model with a probability $\varphi(x) \in [0, 1]$; its cost is $\sum_x m(x) \varphi(x)$ and
its accuracy is $\sum_x m(x) (q(x) + \varphi(x) g(x))$. Assume that $g(x) \ge g(y)$ whenever
$q(x) \le q(y)$. Let $\rho$ be a real number and let $\varphi$ assign a real number $\varphi(x)$ to
each prompt, such that:

1. if $q(x) < q(y)$ and $\varphi(y) > 0$, then $\varphi(x) = 1$;
2. if $\varphi(x) > 0$, then $g(x) \ge 0$;
3. either $\sum_x m(x) \varphi(x) = \rho$, or $\varphi(x) = 1$ for every prompt with $g(x) > 0$.

Then every router of cost at most $\rho$ has accuracy at most
$\sum_x m(x) (q(x) + \varphi(x) g(x))$.

Source: derived here. Background: L. Chen, M. Zaharia and J. Zou, *FrugalGPT: How to Use Large
Language Models While Reducing Cost and Improving Performance*, 2023 (not read; unverified). -/
theorem doubt_router_optimal {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) {q Q : X → ℝ}
    (hmono : ∀ x y, q x ≤ q y → Q y - q y ≤ Q x - q x) {ρ : ℝ} {φ : X → ℝ}
    (hfirst : ∀ x y, q x < q y → 0 < φ y → φ x = 1)
    (hgain : ∀ x, 0 < φ x → 0 ≤ Q x - q x)
    (hstop : routingCost m φ = ρ ∨ ∀ x, 0 < Q x - q x → φ x = 1) :
    ∀ ψ : X → ℝ, (∀ x, ψ x ∈ Set.Icc 0 1) → routingCost m ψ ≤ ρ →
      routingAccuracy m q Q ψ ≤ routingAccuracy m q Q φ := by
  intro ψ hψ hψc
  rw [routingAccuracy_eq, routingAccuracy_eq]
  -- A prompt that is sent has at least the gain of every prompt that is not sent in full.
  have hpair : ∀ x y, 0 < φ x → φ y < 1 → Q y - q y ≤ Q x - q x := fun x y hx hy ↦ by
    by_cases hq : q x ≤ q y
    · exact hmono x y hq
    · exact absurd (hfirst y x (not_le.1 hq) hx) hy.ne
  -- A threshold `t ≥ 0` between the gains of the prompts not sent in full and of those sent.
  obtain ⟨t, ht, hpos, hlt, hfull⟩ : ∃ t : ℝ, 0 ≤ t ∧ (∀ x, 0 < φ x → t ≤ Q x - q x) ∧
      (∀ x, φ x < 1 → Q x - q x ≤ t) ∧ (t = 0 ∨ routingCost m φ = ρ) := by
    rcases hstop with hρeq | hall
    · by_cases hS : (univ.filter fun y ↦ φ y < 1).Nonempty
      · refine ⟨max 0 ((univ.filter fun y ↦ φ y < 1).sup' hS fun y ↦ Q y - q y),
          le_max_left _ _, fun x hx ↦ max_le (hgain x hx) (Finset.sup'_le _ _ fun y hy ↦
            hpair x y hx (Finset.mem_filter.1 hy).2), fun x hx ↦ le_max_of_le_right
              (Finset.le_sup' (fun y ↦ Q y - q y) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)),
          Or.inr hρeq⟩
      · refine ⟨0, le_rfl, hgain, fun x hx ↦ absurd ⟨x, Finset.mem_filter.2
          ⟨Finset.mem_univ _, hx⟩⟩ hS, Or.inl rfl⟩
    · refine ⟨0, le_rfl, hgain, fun x hx ↦ ?_, Or.inl rfl⟩
      by_contra h
      exact hx.ne (hall x (not_le.1 h))
  have := sum_le_of_threshold (g := fun x ↦ Q x - q x) hm ht hpos hlt hfull hψ hψc
  linarith

/-- **With a hard prompt that both models answer right with the same probability and an easy prompt
that the large model always answers right, sending the hard prompt gains nothing, sending both
prompts at random gains $\rho (1 - e)/2$ and sending the easy prompt gains $\rho (1 - e)$, the most
possible within the budget.** Consider two prompts of weight $1/2$ each: a hard one, on which both
models are right with probability $h$, and an easy one, on which the small model is right with
probability $e$ and the large one always, with $h \le e \le 1$. A router sends each prompt to the
large model with a probability in $[0, 1]$; its cost is the weighted sum of these probabilities,
and its accuracy is the weighted sum of the success probabilities. Let $0 \le \rho \le 1/2$, and
consider the router that sends the hard prompt with probability $2\rho$, the router that sends both
prompts with probability $\rho$, and the router that sends the easy prompt with probability
$2\rho$. Then:

1. the three are routers of cost $\rho$;
2. the first one sends the prompts of least success probability of the small model first: if
   that probability is smaller on a prompt $x$ than on a prompt $y$ that the router sends with
   positive probability, it sends $x$ with probability $1$;
3. the accuracy of the first one equals the accuracy of the router that sends nothing;
4. the accuracy of the second one is that accuracy plus $\rho (1 - e) / 2$;
5. the accuracy of the third one is that accuracy plus $\rho (1 - e)$;
6. every router of cost at most $\rho$ has accuracy at most that of the third one.

Source: derived here. Background: L. Chen, M. Zaharia and J. Zou, *FrugalGPT: How to Use Large
Language Models While Reducing Cost and Improving Performance*, 2023 (not read; unverified). -/
theorem hard_easy_routing {h e ρ : ℝ} (hhe : h ≤ e) (he1 : e ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 2) :
    let m : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let q : Fin 2 → ℝ := ![h, e]
    let Q : Fin 2 → ℝ := ![h, 1]
    let doubt : Fin 2 → ℝ := ![2 * ρ, 0]
    let coin : Fin 2 → ℝ := fun _ ↦ ρ
    let rule : Fin 2 → ℝ := ![0, 2 * ρ]
    (∀ x, doubt x ∈ Set.Icc 0 1) ∧ (∀ x, coin x ∈ Set.Icc 0 1) ∧ (∀ x, rule x ∈ Set.Icc 0 1) ∧
    routingCost m doubt = ρ ∧ routingCost m coin = ρ ∧ routingCost m rule = ρ ∧
    (∀ x y, q x < q y → 0 < doubt y → doubt x = 1) ∧
    routingAccuracy m q Q doubt = routingAccuracy m q Q 0 ∧
    routingAccuracy m q Q coin = routingAccuracy m q Q 0 + ρ * (1 - e) / 2 ∧
    routingAccuracy m q Q rule = routingAccuracy m q Q 0 + ρ * (1 - e) ∧
    ∀ ψ : Fin 2 → ℝ, (∀ x, ψ x ∈ Set.Icc 0 1) → routingCost m ψ ≤ ρ →
      routingAccuracy m q Q ψ ≤ routingAccuracy m q Q rule := by
  intro m q Q doubt coin rule
  have h1e : 0 ≤ 1 - e := by linarith
  refine ⟨fun x ↦ ?_, fun x ↦ ⟨hρ0, by linarith⟩, fun x ↦ ?_, ?_, ?_, ?_, fun x y hxy hy ↦ ?_,
    ?_, ?_, ?_, fun ψ hψ hψc ↦ ?_⟩
  · fin_cases x <;> simp [doubt]
    constructor <;> linarith
  · fin_cases x <;> simp [rule]
    constructor <;> linarith
  · simp [routingCost, doubt, m]
  · simp [routingCost, coin, m]
  · simp [routingCost, rule, m]
  · fin_cases x <;> fin_cases y <;> simp_all [q, doubt]
    linarith
  · simp [routingAccuracy, doubt, m, q, Q]
  · simp [routingAccuracy, coin, m, q, Q]; ring
  · simp [routingAccuracy, rule, m, q, Q]; ring
  · -- The rule sends only easy prompts, whose gain `1 - e` is the largest, and spends the budget.
    rw [routingAccuracy_eq, routingAccuracy_eq]
    have hcost : routingCost m rule = ρ := by simp [routingCost, rule, m]
    have := sum_le_of_threshold (g := fun x ↦ Q x - q x) (t := 1 - e) (φ := rule)
      (fun _ ↦ by norm_num [m]) h1e (fun x hx ↦ ?_) (fun x hx ↦ ?_) (Or.inr hcost) hψ hψc
    · linarith
    · fin_cases x
      · simp [rule] at hx
      · simp [Q, q]
    · fin_cases x
      · simpa [Q, q] using he1
      · simp [Q, q]

/-- **With an estimate of the gain within $\varepsilon$, a router that sends the prompts of
estimated gain above a threshold loses at most $2 \rho \varepsilon$ of accuracy against every
router within the budget.** Let $X$ be a nonempty finite set of prompts with weights $m(x) \ge 0$,
and let $q(x)$ and $Q(x)$ be the success probabilities of a small and of a large model on the
prompt $x$, with gain $g(x) = Q(x) - q(x)$. A router sends each prompt $x$ to the large model with
a probability $\varphi(x) \in [0, 1]$; its cost is $\sum_x m(x) \varphi(x)$ and its accuracy is
$\sum_x m(x) (q(x) + \varphi(x) g(x))$. Let $\hat g(x)$ be estimates with
$|\hat g(x) - g(x)| \le \varepsilon$ for every $x$, and let $\varphi$ assign a number
$\varphi(x) \ge 0$ to each prompt, with $\sum_x m(x) \varphi(x) \le \rho$. Assume that for a
threshold $t \ge 0$, $\varphi(x) = 1$ if $\hat g(x) > t$, $\varphi(x) = 0$ if $\hat g(x) < t$, and
$\sum_x m(x) \varphi(x) = \rho$ if $t > 0$. Then every router of cost at most $\rho$ has accuracy
at most $\sum_x m(x) (q(x) + \varphi(x) g(x)) + 2 \rho \varepsilon$.

Source: derived here, except when $\varepsilon = 0$, $g \ge 0$ and the values of $\varphi$ lie in
$[0, 1]$, where it is the Neyman–Pearson lemma on a finite set: J. Neyman and E. S. Pearson, "On
the problem of the most efficient tests of statistical hypotheses", Phil. Trans. R. Soc. Lond. A
231 (1933), 289–337, DOI `10.1098/rsta.1933.0009` (not read; unverified). Background: L. Chen, M.
Zaharia and J. Zou, *FrugalGPT: How to Use Large Language Models While Reducing Cost and Improving
Performance*, 2023 (not read; unverified). -/
theorem estimated_gain_router_le [Nonempty X] {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) {q Q ĝ : X → ℝ}
    {ε ρ t : ℝ} (hε : ∀ x, |ĝ x - (Q x - q x)| ≤ ε) {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hcost : routingCost m φ ≤ ρ) (ht : 0 ≤ t) (hup : ∀ x, t < ĝ x → φ x = 1)
    (hdown : ∀ x, ĝ x < t → φ x = 0) (hfull : 0 < t → routingCost m φ = ρ) :
    ∀ ψ : X → ℝ, (∀ x, ψ x ∈ Set.Icc 0 1) → routingCost m ψ ≤ ρ →
      routingAccuracy m q Q ψ ≤ routingAccuracy m q Q φ + 2 * ρ * ε := by
  intro ψ hψ hψc
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε (Classical.arbitrary X))
  -- The router is optimal for the estimated gain.
  have hcore := sum_le_of_threshold (g := ĝ) hm ht (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (by rcases ht.eq_or_lt with h | h; exacts [Or.inl h.symm, Or.inr (hfull h)]) hψ hψc
  · -- The error of the estimate costs at most `ε` per unit of weight sent by either router.
    have herr : ∑ x, m x * (ψ x - φ x) * ((Q x - q x) - ĝ x) ≤
        ε * (routingCost m ψ + routingCost m φ) := by
      rw [routingCost, routingCost, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have h1 : |(Q x - q x) - ĝ x| ≤ ε := by rw [abs_sub_comm]; exact hε x
      have h2 : |ψ x - φ x| ≤ ψ x + φ x := by
        rw [abs_le]; constructor <;> linarith [(hψ x).1, hφ x]
      calc m x * (ψ x - φ x) * ((Q x - q x) - ĝ x)
          ≤ |m x * (ψ x - φ x) * ((Q x - q x) - ĝ x)| := le_abs_self _
        _ = m x * (|ψ x - φ x| * |(Q x - q x) - ĝ x|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hm x), mul_assoc]
        _ ≤ m x * ((ψ x + φ x) * ε) := mul_le_mul_of_nonneg_left
            (mul_le_mul h2 h1 (abs_nonneg _) (by linarith [(hψ x).1, hφ x])) (hm x)
        _ = ε * (m x * ψ x + m x * φ x) := by ring
    have hsplit : ∑ x, m x * ψ x * (Q x - q x) - ∑ x, m x * φ x * (Q x - q x) =
        (∑ x, m x * ψ x * ĝ x - ∑ x, m x * φ x * ĝ x) +
          ∑ x, m x * (ψ x - φ x) * ((Q x - q x) - ĝ x) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hb : ε * (routingCost m ψ + routingCost m φ) ≤ 2 * ρ * ε := by nlinarith
    rw [routingAccuracy_eq, routingAccuracy_eq]
    linarith
  · by_contra h
    push Not at h
    exact hx.ne' (hdown x h)
  · by_contra h
    push Not at h
    exact hx.ne (hup x h)

end Cslib.MachineLearning.ModelRouting
