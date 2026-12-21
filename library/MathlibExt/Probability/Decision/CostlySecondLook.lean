/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.ValueOfInformation
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# A second look after a finite signal

An observer faces a state `s` of a finite set `S` and sees first a sign `y` of a finite set `Y`;
`w s y ≥ 0` is the weight of the pair and `L s a` the real loss of an action `a` of a finite
nonempty set `D`. After seeing `y` the observer either stops and takes an action, or pays a real
price `d` to observe `s` itself and then takes an action that may depend on `s`. A policy chooses
one of these continuations for every sign. With `t y = ∑ s, w s y`, the posterior
`p y s = w s y / t y`, the stopping risk `m y = min_a ∑ s, p y s * L s a` and the
perfect-information risk `v y = ∑ s, p y s * min_a L s a`, the least loss over all policies,
where a policy's loss is the `w`-weighted sum of the losses of the continuations it takes, is
`∑ y with 0 < t y, t y * min (m y) (d + v y)`; when `w` is a joint probability mass, this is the
least expected loss.

## Main results

* `costly_second_look`: `v y` is minus the informed value (`informedValue`), for the utility
  `-L`, of the observation that reveals the state under `p y`; and the least loss over all
  policies is the sum above, attained by some policy.

## Implementation notes

A policy is a map `Y → D ⊕ (S → D)`: `Sum.inl a` stops with the action `a`, and `Sum.inr f`
buys the observation and then takes `f s`. The proof prices each sign separately: stopping with a
minimizer of the posterior risk costs `t y * m y`, buying and then taking a minimizer of the loss
in each state costs `t y * (d + v y)`, and no continuation costs less than the smaller of the
two. A sign of weight zero carries weight zero in every state, so it costs nothing whatever the
policy does there. Neither total weight one nor `d ≥ 0` is needed.

## References

* D. L. Poole and A. K. Mackworth, *Artificial Intelligence: Foundations of Computational Agents*,
  2nd ed., Cambridge University Press (2017), numbering of the authors' online edition: §9.3.2,
  §9.3.3 and §9.4.
-/

@[expose] public section

open Finset

namespace MathlibExt.Probability.Decision.CostlySecondLook

open MathlibExt.Probability.Decision.ValueOfInformation

variable {S Y D : Type*} [Fintype S] [Fintype Y] [Fintype D] [Nonempty D] [DecidableEq S]

-- On the observation that reveals the state, the informed value for the utility `-L` is minus
-- the `q`-weighted sum of the least losses.
private theorem informedValue_reveal (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (L : S → D → ℝ) :
    informedValue univ univ_nonempty (fun s e => if s = e then q s else 0)
        (fun a s => -L s a) = -∑ s, q s * univ.inf' univ_nonempty (L s) := by
  simp only [informedValue]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  have hcol (a : D) : ∑ s, (if s = e then q s else 0) * -L s a = -(q e * L e a) := by
    simp only [ite_mul, zero_mul]
    rw [Fintype.sum_ite_eq', mul_neg]
  simp only [hcol]
  obtain ⟨a₀, -, ha₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := D)) (L e)
  rw [ha₀]
  apply le_antisymm
  · exact sup'_le _ _ fun a _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (ha₀ ▸ inf'_le (L e) (mem_univ a)) (hq e))
  · exact le_sup' (fun a => -(q e * L e a)) (mem_univ a₀)

-- The loss of continuation `o` after sign `y`: stop with an action, or pay `d` and act on `s`.
omit [Fintype Y] [DecidableEq S] in
private theorem cost_ge {w : S → Y → ℝ} (hw : ∀ s y, 0 ≤ w s y) (L : S → D → ℝ) (d : ℝ) (y : Y)
    (ht : 0 < ∑ s, w s y) (o : D ⊕ (S → D)) :
    (∑ s, w s y) * min (univ.inf' univ_nonempty fun a => ∑ s, w s y / (∑ s, w s y) * L s a)
        (d + ∑ s, w s y / (∑ s, w s y) * univ.inf' univ_nonempty (L s)) ≤
      ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => d + L s (f s)) o := by
  set t := ∑ s, w s y with htdef
  have htne : t ≠ 0 := ht.ne'
  have hw' (s : S) : w s y = t * (w s y / t) := by field_simp
  rcases o with a | f
  · simp only [Sum.elim_inl]
    calc t * min _ _ ≤ t * ∑ s, w s y / t * L s a :=
          mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (inf'_le _ (mem_univ a))) ht.le
      _ = ∑ s, w s y * L s a := by
          rw [mul_sum]
          exact sum_congr rfl fun s _ => by rw [← mul_assoc, ← hw' s]
  · simp only [Sum.elim_inr]
    calc t * min _ _ ≤ t * (d + ∑ s, w s y / t * L s (f s)) := by
          refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) ht.le
          refine add_le_add le_rfl (sum_le_sum fun s _ => ?_)
          exact mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ _)) (div_nonneg (hw s y) ht.le)
      _ = ∑ s, w s y * (d + L s (f s)) := by
          rw [mul_add, mul_sum]
          simp only [mul_add, sum_add_distrib]
          rw [← sum_mul, ← htdef]
          congr 1
          exact sum_congr rfl fun s _ => by rw [← mul_assoc, ← hw' s]

-- Some continuation after sign `y` attains the bound of `cost_ge`.
omit [Fintype Y] [DecidableEq S] in
private theorem exists_cost_eq {w : S → Y → ℝ} (L : S → D → ℝ) (d : ℝ) (y : Y)
    (ht : 0 < ∑ s, w s y) :
    ∃ o : D ⊕ (S → D),
      ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => d + L s (f s)) o =
        (∑ s, w s y) * min (univ.inf' univ_nonempty fun a => ∑ s, w s y / (∑ s, w s y) * L s a)
          (d + ∑ s, w s y / (∑ s, w s y) * univ.inf' univ_nonempty (L s)) := by
  set t := ∑ s, w s y with htdef
  have htne : t ≠ 0 := ht.ne'
  have hw' (s : S) : w s y = t * (w s y / t) := by field_simp
  obtain ⟨a₀, -, ha₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := D))
    fun a => ∑ s, w s y / t * L s a
  choose f hf using fun s => exists_mem_eq_inf' (univ_nonempty (α := D)) (L s)
  have hstop : ∑ s, w s y * L s a₀ = t * ∑ s, w s y / t * L s a₀ := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by rw [← mul_assoc, ← hw' s]
  have hbuy : ∑ s, w s y * (d + L s (f s)) =
      t * (d + ∑ s, w s y / t * univ.inf' univ_nonempty (L s)) := by
    rw [mul_add, mul_sum]
    simp only [mul_add, sum_add_distrib]
    rw [← sum_mul, ← htdef]
    congr 1
    exact sum_congr rfl fun s _ => by rw [(hf s).2, ← mul_assoc, ← hw' s]
  rcases le_total (∑ s, w s y / t * L s a₀) (d + ∑ s, w s y / t * univ.inf' univ_nonempty (L s))
    with h | h
  · refine ⟨Sum.inl a₀, ?_⟩
    simp only [Sum.elim_inl]
    rw [hstop, ha₀, min_eq_left h]
  · refine ⟨Sum.inr f, ?_⟩
    simp only [Sum.elim_inr]
    rw [hbuy, ha₀, min_eq_right h]

/-- **Least loss with an optional perfect second look.** Let $S$, $Y$ and $D$ be finite
sets of states, first signs and actions, $D$ nonempty; let $w_{sy} \ge 0$ be weights of the pairs
of a state and a sign (for instance a joint probability mass), $L(s, a)$ a real loss and $d$ a
real price. Put $t_y = \sum_s w_{sy}$, $p_y(s) = w_{sy} / t_y$ (taken to be $0$ when $t_y = 0$),
$m_y = \min_{a \in D} \sum_s p_y(s) L(s, a)$ and $v_y = \sum_s p_y(s) \min_{a \in D} L(s, a)$.
A policy $\pi$ assigns to each sign $y$ either an action $a$, taken at once, or a map
$f : S \to D$: pay $d$, observe the state $s$, which the observation leaves unchanged, and take
$f(s)$. Its loss is $\sum_y \sum_s w_{sy} \ell_s(\pi(y))$, where $\ell_s(a) = L(s, a)$ and
$\ell_s(f) = d + L(s, f(s))$ (its expected loss when $w$ is a joint probability mass). Then:

1. $v_y$ is minus the informed value, for the utility $-L$, of the observation that reveals the
   state when the state has the weights $p_y(s)$;
2. the least loss over all policies is
   $\sum_{y : t_y > 0} t_y \min\{m_y, d + v_y\}$, and some policy attains it.

Source: D. L. Poole and A. K. Mackworth, *Artificial Intelligence: Foundations of Computational
Agents*, 2nd ed., Cambridge University Press (2017), numbering of the authors' online edition
(the version read): §9.3.2 for policies, which choose each decision as a function of what has been
observed before it, and their expected utility; §9.3.3 (Figure 9.13) for finding an optimal policy
by choosing the last decision optimally for each value of what it observes and recursing; and
§9.4, Example 9.22, a costly information-seeking action that an optimal policy takes when an
earlier report is present. Both items are derived here; the second specializes that recursion to
one optional perfect observation at a fixed price. -/
theorem costly_second_look (w : S → Y → ℝ) (hw : ∀ s y, 0 ≤ w s y) (L : S → D → ℝ) (d : ℝ) :
    let t : Y → ℝ := fun y => ∑ s, w s y
    let p : Y → S → ℝ := fun y s => w s y / t y
    let m : Y → ℝ := fun y => univ.inf' univ_nonempty fun a => ∑ s, p y s * L s a
    let v : Y → ℝ := fun y => ∑ s, p y s * univ.inf' univ_nonempty (L s)
    let loss : (Y → D ⊕ (S → D)) → ℝ := fun π =>
      ∑ y, ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => d + L s (f s)) (π y)
    (∀ y, v y = -informedValue univ univ_nonempty (fun s e => if s = e then p y s else 0)
        (fun a s => -L s a)) ∧
      IsLeast (Set.range loss)
        (∑ y ∈ univ.filter (fun y => 0 < t y), t y * min (m y) (d + v y)) := by
  intro t p m v loss
  have hp (y : Y) (s : S) : 0 ≤ p y s := div_nonneg (hw s y) (sum_nonneg fun s _ => hw s y)
  refine ⟨fun y => by rw [informedValue_reveal (p y) (hp y) L, neg_neg], ?_⟩
  -- A sign of weight zero has weight zero in every state.
  have hnull (y : Y) (hy : ¬ 0 < t y) (s : S) : w s y = 0 :=
    (sum_eq_zero_iff_of_nonneg fun s _ => hw s y).1
      (le_antisymm (not_lt.1 hy) (sum_nonneg fun s _ => hw s y)) s (mem_univ s)
  let bound : Y → ℝ := fun y => if 0 < t y then t y * min (m y) (d + v y) else 0
  have hsum : ∑ y ∈ univ.filter (fun y => 0 < t y), t y * min (m y) (d + v y) = ∑ y, bound y :=
    sum_filter _ _
  rw [hsum]
  have hcost (y : Y) (o : D ⊕ (S → D)) :
      bound y ≤ ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => d + L s (f s)) o := by
    by_cases hy : 0 < t y
    · simp only [bound, hy, ite_true]
      exact cost_ge hw L d y hy o
    · simp only [bound, hy, ite_false, hnull y hy, zero_mul, sum_const_zero, le_refl]
  have hbest (y : Y) : ∃ o : D ⊕ (S → D),
      ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => d + L s (f s)) o = bound y := by
    by_cases hy : 0 < t y
    · simp only [bound, hy, ite_true]
      exact exists_cost_eq L d y hy
    · refine ⟨Sum.inl (Classical.arbitrary D), ?_⟩
      simp only [bound, hy, ite_false, hnull y hy, zero_mul, sum_const_zero]
  choose π hπ using hbest
  exact ⟨⟨π, sum_congr rfl fun y _ => hπ y⟩, by
    rintro _ ⟨π', rfl⟩
    exact sum_le_sum fun y _ => hcost y (π' y)⟩

end MathlibExt.Probability.Decision.CostlySecondLook
