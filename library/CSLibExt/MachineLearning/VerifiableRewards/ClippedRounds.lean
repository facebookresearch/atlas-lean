/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.PPOClippedSurrogate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import MathlibExt.InformationTheory.LogSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# How far the clipped objective of PPO raises rare right answers

PPO keeps the ratio of the new to the old probability of each answer near $1$ by clipping it to
$[1 - \epsilon, 1 + \epsilon]$. One might expect that a round changes every probability by at most
the factor $1 + \epsilon$. With rewards $1$ on a set $R$ of right answers and $0$ elsewhere, this is
false for right answers that are rare.

The old policy is $p$ on a finite set of answers, $p(R)$ is the probability of the right answers,
the advantages are exact, $A(a) = 1 - p(R)$ on $R$ and $-p(R)$ elsewhere, and the clipped objective
of a new policy $q$ is

$$L_p(q) = \sum_a p(a) \min\bigl(\rho_a A(a), \mathrm{clip}(\rho_a, 1 - \epsilon, 1 + \epsilon)
  A(a)\bigr), \qquad \rho_a = q(a)/p(a).$$

* `clippedObjective_maximizers`: for $\epsilon \ge 0$,

  $$L_p(q) = (1 - p(R)) \sum_{a \in R} \min(q(a), (1 + \epsilon)p(a)) -
    p(R) \sum_{a \notin R} \max(q(a), (1 - \epsilon)p(a)),$$

  the objective is at most $2\epsilon\, p(R)(1 - p(R))$, and, for $0 < p(R) < 1$, this value is
  attained exactly by the policies with $q(a) \ge (1 + \epsilon)p(a)$ on $R$ and
  $q(a) \le (1 - \epsilon)p(a)$ elsewhere, which exist when $\epsilon \le 1$ and
  $(1 + \epsilon)p(R) \le 1$; when $(1 + \epsilon)p(R) > 1$ the maximizers give the wrong answers
  nothing.
* `clipped_rounds`: for $0 \le \epsilon \le 1$ and $p(R) > 0$, a maximizer exists, every maximizer
  has $q(R) \ge p(R) + \epsilon(1 - p(R))$ and divergence at least
  $\epsilon \log(1/p(R)) - \log 2$ from $p$, and after $k$ rounds, each maximizing the clipped
  objective of the last policy, $1 - p_k(R) \le (1 - \epsilon)^k (1 - p_0(R))$.

## Implementation notes

Policies are real vectors. The terms of the objective are the terms of the clipped surrogate of
proximal policy optimization, in their piecewise form. The maximizers are compared with explicit
policies that meet the conditions: on $R$ a multiple of $p$ at least $(1 + \epsilon)p$ and
elsewhere a multiple at most $(1 - \epsilon)p$, or $p$ restricted to $R$ and normalized.

## References

* J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov, *Proximal Policy Optimization
  Algorithms*, preprint, arXiv:1707.06347v2, 2017 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.ClippedRounds

open Finset

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The clipped objective of a round with rewards $0$ and $1$.** Let $Y$ be a finite set of
answers with decidable equality, $R \subseteq Y$ the set of right answers, with reward $1$ on $R$
and $0$ elsewhere, $\epsilon$ a real number, and $p$ and $q$ an old and a new policy, given by real
numbers $p(a)$ and $q(a)$. Write $p(R) = \sum_{b \in R} p(b)$. The advantage of an answer $a$ is its
reward minus the expected reward under $p$, $A(a) = 1 - p(R)$ if $a \in R$ and $A(a) = -p(R)$
otherwise, and its ratio is $\rho_a = q(a)/p(a)$, a quotient by $0$ being $0$. The clipped objective
is

$$L_p(q) = \sum_{a \in Y} p(a) \min\bigl(\rho_a A(a),\
  \mathrm{clip}(\rho_a, 1 - \epsilon, 1 + \epsilon)\, A(a)\bigr),$$

where $\mathrm{clip}(u, l, h) = \min(\max(u, l), h)$.

Source: the clipped surrogate objective of J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O.
Klimov, *Proximal Policy Optimization Algorithms*, preprint, arXiv:1707.06347v2, 2017, Sections 2.1
and 3, equations (6) and (7) (not read; unverified), here with the exact advantages and the exact
expectation over all answers in place of estimates on a batch. -/
noncomputable def clippedObjective (R : Finset Y) (ε : ℝ) (p q : Y → ℝ) : ℝ :=
  ∑ a, p a * PPO.clipTerm ε (q a / p a) ((if a ∈ R then 1 else 0) - ∑ b ∈ R, p b)

omit [DecidableEq Y] in
-- The policies that give probability only to answers to which `p` gives probability: real
-- vectors `q ≥ 0` with sum `1` and `q a = 0` wherever `p a = 0`.
@[nolint docBlame]
def updates (p : Y → ℝ) : Set (Y → ℝ) :=
  {q | (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1 ∧ ∀ a, p a = 0 → q a = 0}

/-! ### One answer -/

-- For a nonnegative advantage `A`, the term of an answer is `A min(q, (1 + ε) p)`.
private lemma term_of_nonneg {ε p q A : ℝ} (hε : 0 ≤ ε) (hp : 0 ≤ p) (hq : p = 0 → q = 0)
    (hA : 0 ≤ A) : p * PPO.clipTerm ε (q / p) A = A * min q ((1 + ε) * p) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h] at hq ⊢
    simp [hq rfl]
  · rw [PPO.clipTerm_eq_ite hε]
    split_ifs with h1 h2
    · linarith [h1.2]
    · have hq' : (1 + ε) * p ≤ q := (le_div_iff₀ h).1 h2.1
      rw [min_eq_right hq']
      ring
    · rcases hA.eq_or_lt with hA0 | hA0
      · rw [← hA0]
        simp
      · have hlt : q / p < 1 + ε := by
          by_contra hc
          exact h2 ⟨not_lt.1 hc, hA0⟩
        rw [min_eq_left ((div_lt_iff₀ h).1 hlt).le]
        field_simp

-- For a nonpositive advantage `A`, the term of an answer is `A max(q, (1 - ε) p)`.
private lemma term_of_nonpos {ε p q A : ℝ} (hε : 0 ≤ ε) (hp : 0 ≤ p) (hq : p = 0 → q = 0)
    (hA : A ≤ 0) : p * PPO.clipTerm ε (q / p) A = A * max q ((1 - ε) * p) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h] at hq ⊢
    simp [hq rfl]
  · rw [PPO.clipTerm_eq_ite hε]
    split_ifs with h1 h2
    · have hq' : q ≤ (1 - ε) * p := (div_le_iff₀ h).1 h1.1
      rw [max_eq_right hq']
      ring
    · linarith [h2.2]
    · rcases hA.eq_or_lt with hA0 | hA0
      · rw [hA0]
        simp
      · have hlt : 1 - ε < q / p := by
          by_contra hc
          exact h1 ⟨not_lt.1 hc, hA0⟩
        rw [max_eq_left ((lt_div_iff₀ h).1 hlt).le]
        field_simp

/-! ### The objective -/

-- The objective as a sum over the right answers and a sum over the wrong ones.
private lemma clippedObjective_eq (R : Finset Y) {ε : ℝ} (hε : 0 ≤ ε) {p q : Y → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hR : ∑ b ∈ R, p b ≤ 1) (hq : ∀ a, p a = 0 → q a = 0) :
    clippedObjective R ε p q = (1 - ∑ b ∈ R, p b) * ∑ a ∈ R, min (q a) ((1 + ε) * p a) -
      (∑ b ∈ R, p b) * ∑ a ∈ Rᶜ, max (q a) ((1 - ε) * p a) := by
  have hs0 : 0 ≤ ∑ b ∈ R, p b := sum_nonneg fun b _ => hp b
  rw [clippedObjective, ← sum_add_sum_compl R, mul_sum, mul_sum, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun a ha => ?_
    simp only [ha, ↓reduceIte]
    exact term_of_nonneg hε (hp a) (hq a) (by linarith)
  · refine sum_congr rfl fun a ha => ?_
    have ha' : a ∉ R := mem_compl.1 ha
    simp only [ha', ↓reduceIte]
    rw [term_of_nonpos hε (hp a) (hq a) (by linarith)]
    ring

-- The mass of the right answers is at most `1`, and the wrong answers carry the rest.
private lemma mass_le_one (R : Finset Y) {p : Y → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) : ∑ b ∈ R, p b ≤ 1 ∧ ∑ a ∈ Rᶜ, p a = 1 - ∑ b ∈ R, p b := by
  have h := sum_add_sum_compl R p
  have h0 : 0 ≤ ∑ a ∈ Rᶜ, p a := sum_nonneg fun a _ => hp a
  constructor <;> linarith

omit [DecidableEq Y] in
-- When `(1 + ε) p(R) ≤ 1`, a policy meets the two conditions of the maximizers.
private lemma exists_attaining (R : Finset Y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {p : Y → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hs0 : 0 < ∑ b ∈ R, p b)
    (hs1 : ∑ b ∈ R, p b < 1) (hc : (1 + ε) * ∑ b ∈ R, p b ≤ 1) :
    ∃ q ∈ updates p, (∀ a ∈ R, (1 + ε) * p a ≤ q a) ∧ ∀ a ∉ R, q a ≤ (1 - ε) * p a := by
  classical
  obtain ⟨-, hcomp⟩ := mass_le_one R hp hp1
  set s := ∑ b ∈ R, p b with hs
  set β := min (1 - ε) ((1 - (1 + ε) * s) / (1 - s)) with hβ
  set α := (1 - β * (1 - s)) / s with hα
  have h1s : 0 < 1 - s := by linarith
  have hβ0 : 0 ≤ β := le_min (by linarith) (div_nonneg (by linarith) h1s.le)
  have hβ1 : β ≤ 1 - ε := min_le_left _ _
  have hβ2 : β * (1 - s) ≤ 1 - (1 + ε) * s := by
    calc β * (1 - s) ≤ (1 - (1 + ε) * s) / (1 - s) * (1 - s) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h1s.le
      _ = 1 - (1 + ε) * s := div_mul_cancel₀ _ h1s.ne'
  have hα1 : 1 + ε ≤ α := by
    rw [hα, le_div_iff₀ hs0]
    linarith
  refine ⟨fun a => if a ∈ R then α * p a else β * p a, ⟨fun a => ?_, ?_, fun a ha => ?_⟩,
    fun a ha => ?_, fun a ha => ?_⟩
  · dsimp only
    split_ifs
    · exact mul_nonneg (by linarith) (hp a)
    · exact mul_nonneg hβ0 (hp a)
  · rw [← sum_add_sum_compl R]
    have e1 : ∑ a ∈ R, (if a ∈ R then α * p a else β * p a) = α * s := by
      rw [hs, mul_sum]
      exact sum_congr rfl fun a ha => by simp only [ha, ↓reduceIte]
    have e2 : ∑ a ∈ Rᶜ, (if a ∈ R then α * p a else β * p a) = β * (1 - s) := by
      rw [← hcomp, mul_sum]
      exact sum_congr rfl fun a ha => by simp only [mem_compl.1 ha, ↓reduceIte]
    rw [e1, e2, hα]
    field_simp
    ring
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right hα1 (hp a)
  · simp only [ha, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right hβ1 (hp a)

omit [DecidableEq Y] in
-- When `1 ≤ (1 + ε) p(R)`, the old policy restricted to the right answers and normalized gives
-- them at most `(1 + ε) p` and the wrong answers nothing.
private lemma exists_restricted (R : Finset Y) {ε : ℝ} {p : Y → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hs0 : 0 < ∑ b ∈ R, p b) (hc : 1 ≤ (1 + ε) * ∑ b ∈ R, p b) :
    ∃ q ∈ updates p, (∀ a ∈ R, q a ≤ (1 + ε) * p a) ∧ ∀ a ∉ R, q a = 0 := by
  classical
  set s := ∑ b ∈ R, p b with hs
  refine ⟨fun a => if a ∈ R then p a / s else 0, ⟨fun a => ?_, ?_, fun a ha => ?_⟩,
    fun a ha => ?_, fun a ha => ?_⟩
  · dsimp only
    split_ifs
    · exact div_nonneg (hp a) hs0.le
    · exact le_rfl
  · rw [← sum_add_sum_compl R]
    have e1 : ∑ a ∈ R, (if a ∈ R then p a / s else 0) = 1 := by
      rw [show ∑ a ∈ R, (if a ∈ R then p a / s else 0) = ∑ a ∈ R, p a / s from
        sum_congr rfl fun a ha => by simp only [ha, ↓reduceIte], ← sum_div, ← hs,
        div_self hs0.ne']
    have e2 : ∑ a ∈ Rᶜ, (if a ∈ R then p a / s else 0) = 0 :=
      sum_eq_zero fun a ha => by simp only [mem_compl.1 ha, ↓reduceIte]
    rw [e1, e2, add_zero]
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    rw [div_le_iff₀ hs0]
    nlinarith [hp a]
  · simp only [ha, ↓reduceIte]

/-- **With rewards $1$ on a set $R$ of right answers and $0$ elsewhere, $\epsilon \ge 0$ and an old
policy $p$, nonnegative with sum $1$, the clipped objective of a new policy is at most
$2\epsilon\, p(R)(1 - p(R))$; for $0 < p(R) < 1$ equality holds exactly when
$q(a) \ge (1 + \epsilon)p(a)$ on $R$ and $q(a) \le (1 - \epsilon)p(a)$ elsewhere, these are the
maximizers when $\epsilon \le 1$ and $(1 + \epsilon)p(R) \le 1$, and when $(1 + \epsilon)p(R) > 1$
the maximizers give the wrong answers nothing and each right answer $a$ at most
$(1 + \epsilon)p(a)$.** Let $Y$ be a finite set of answers with decidable equality, $R \subseteq Y$
the set of right answers, with reward $1$ on $R$ and $0$ elsewhere, $\epsilon$ a real number, and
$p : Y \to \mathbb{R}$ an old policy with $p(a) \ge 0$ for every $a$; write
$p(R) = \sum_{b \in R} p(b)$. For a real function $q$ on $Y$, the clipped objective is
$L_p(q) = \sum_{a \in Y} p(a) \min(\rho_a A(a), c_a A(a))$, where $\rho_a = q(a)/p(a)$, a quotient
by $0$ being $0$, $c_a = \min(\max(\rho_a, 1 - \epsilon), 1 + \epsilon)$, and $A(a) = 1 - p(R)$ if
$a \in R$ and $A(a) = -p(R)$ otherwise. A new policy is a function $q$ with $q(a) \ge 0$ for every
$a$, $\sum_{a} q(a) = 1$ and $q(a) = 0$ wherever $p(a) = 0$, and a maximizer is a new policy at
which $L_p$ is largest among the new policies. Suppose $\epsilon \ge 0$ and write

$$F(q) = (1 - p(R)) \sum_{a \in R} \min(q(a), (1 + \epsilon)p(a)) -
  p(R) \sum_{a \notin R} \max(q(a), (1 - \epsilon)p(a)).$$

Then:

1. if $p(R) \le 1$, then $L_p(q) = F(q)$ for every real function $q$ with $q(a) = 0$ wherever
   $p(a) = 0$;
2. if $\sum_a p(a) = 1$, then $L_p(q) \le 2\epsilon\, p(R)(1 - p(R))$ for every such $q$;
3. if $\sum_a p(a) = 1$ and $0 < p(R) < 1$, then for every such $q$,
   $L_p(q) = 2\epsilon\, p(R)(1 - p(R))$ exactly when $q(a) \ge (1 + \epsilon)p(a)$ for every
   $a \in R$ and $q(a) \le (1 - \epsilon)p(a)$ for every $a \notin R$;
4. if $\sum_a p(a) = 1$, $0 < p(R) < 1$, $\epsilon \le 1$ and $(1 + \epsilon)p(R) \le 1$, then a new
   policy $q$ is a maximizer exactly when $q(a) \ge (1 + \epsilon)p(a)$ for every $a \in R$ and
   $q(a) \le (1 - \epsilon)p(a)$ for every $a \notin R$;
5. if $\sum_a p(a) = 1$, $0 < p(R) < 1$ and $(1 + \epsilon)p(R) > 1$, then a new policy $q$ is a
   maximizer exactly when $q(a) \le (1 + \epsilon)p(a)$ for every $a \in R$ and $q(a) = 0$ for every
   $a \notin R$.

Source: derived here. Background: J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov,
*Proximal Policy Optimization Algorithms*, preprint, arXiv:1707.06347v2, 2017 (not read;
unverified). -/
theorem clippedObjective_maximizers (R : Finset Y) {ε : ℝ} (hε : 0 ≤ ε) {p : Y → ℝ}
    (hp : ∀ a, 0 ≤ p a) :
    (∑ b ∈ R, p b ≤ 1 → ∀ q : Y → ℝ, (∀ a, p a = 0 → q a = 0) →
      clippedObjective R ε p q =
        (1 - ∑ b ∈ R, p b) * ∑ a ∈ R, min (q a) ((1 + ε) * p a) -
          (∑ b ∈ R, p b) * ∑ a ∈ Rᶜ, max (q a) ((1 - ε) * p a)) ∧
    (∑ a, p a = 1 → ∀ q : Y → ℝ, (∀ a, p a = 0 → q a = 0) →
      clippedObjective R ε p q ≤ 2 * ε * (∑ b ∈ R, p b) * (1 - ∑ b ∈ R, p b)) ∧
    (∑ a, p a = 1 → 0 < ∑ b ∈ R, p b → ∑ b ∈ R, p b < 1 →
      ∀ q : Y → ℝ, (∀ a, p a = 0 → q a = 0) →
      (clippedObjective R ε p q = 2 * ε * (∑ b ∈ R, p b) * (1 - ∑ b ∈ R, p b) ↔
        (∀ a ∈ R, (1 + ε) * p a ≤ q a) ∧ ∀ a ∉ R, q a ≤ (1 - ε) * p a)) ∧
    (∑ a, p a = 1 → 0 < ∑ b ∈ R, p b → ∑ b ∈ R, p b < 1 → ε ≤ 1 →
      (1 + ε) * ∑ b ∈ R, p b ≤ 1 → ∀ q ∈ updates p,
      (IsMaxOn (clippedObjective R ε p) (updates p) q ↔
        (∀ a ∈ R, (1 + ε) * p a ≤ q a) ∧ ∀ a ∉ R, q a ≤ (1 - ε) * p a)) ∧
    (∑ a, p a = 1 → 0 < ∑ b ∈ R, p b → ∑ b ∈ R, p b < 1 →
      1 < (1 + ε) * ∑ b ∈ R, p b → ∀ q ∈ updates p,
      (IsMaxOn (clippedObjective R ε p) (updates p) q ↔
        (∀ a ∈ R, q a ≤ (1 + ε) * p a) ∧ ∀ a ∉ R, q a = 0)) := by
  -- the upper bound
  have hbound : ∑ a, p a = 1 → ∀ q : Y → ℝ, (∀ a, p a = 0 → q a = 0) →
      clippedObjective R ε p q ≤ 2 * ε * (∑ b ∈ R, p b) * (1 - ∑ b ∈ R, p b) := by
    intro hp1 q hq
    obtain ⟨hs1, hcomp⟩ := mass_le_one R hp hp1
    have hs0 : 0 ≤ ∑ b ∈ R, p b := sum_nonneg fun b _ => hp b
    rw [clippedObjective_eq R hε hp hs1 hq]
    have h1 : ∑ a ∈ R, min (q a) ((1 + ε) * p a) ≤ (1 + ε) * ∑ b ∈ R, p b := by
      rw [mul_sum]
      exact sum_le_sum fun a _ => min_le_right _ _
    have h2 : (1 - ε) * (1 - ∑ b ∈ R, p b) ≤ ∑ a ∈ Rᶜ, max (q a) ((1 - ε) * p a) := by
      rw [← hcomp, mul_sum]
      exact sum_le_sum fun a _ => le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - ∑ b ∈ R, p b),
      mul_le_mul_of_nonneg_left h2 hs0]
  -- equality in the upper bound
  have hiff : ∑ a, p a = 1 → 0 < ∑ b ∈ R, p b → ∑ b ∈ R, p b < 1 →
      ∀ q : Y → ℝ, (∀ a, p a = 0 → q a = 0) →
      (clippedObjective R ε p q = 2 * ε * (∑ b ∈ R, p b) * (1 - ∑ b ∈ R, p b) ↔
        (∀ a ∈ R, (1 + ε) * p a ≤ q a) ∧ ∀ a ∉ R, q a ≤ (1 - ε) * p a) := by
    intro hp1 hs0 hs1 q hq
    obtain ⟨-, hcomp⟩ := mass_le_one R hp hp1
    rw [clippedObjective_eq R hε hp hs1.le hq]
    set s := ∑ b ∈ R, p b with hs
    set M := ∑ a ∈ R, min (q a) ((1 + ε) * p a) with hM
    set X := ∑ a ∈ Rᶜ, max (q a) ((1 - ε) * p a) with hX
    have hD1 : M ≤ ∑ a ∈ R, (1 + ε) * p a := sum_le_sum fun a _ => min_le_right _ _
    have hD2 : ∑ a ∈ Rᶜ, (1 - ε) * p a ≤ X := sum_le_sum fun a _ => le_max_right _ _
    have e1 : ∑ a ∈ R, (1 + ε) * p a = (1 + ε) * s := by rw [hs, mul_sum]
    have e2 : ∑ a ∈ Rᶜ, (1 - ε) * p a = (1 - ε) * (1 - s) := by rw [← hcomp, mul_sum]
    constructor
    · intro h
      have t1 : 0 ≤ (1 - s) * ((1 + ε) * s - M) := mul_nonneg (by linarith) (by linarith)
      have t2 : 0 ≤ s * (X - (1 - ε) * (1 - s)) := mul_nonneg hs0.le (by linarith)
      have hsum : (1 - s) * ((1 + ε) * s - M) + s * (X - (1 - ε) * (1 - s)) = 0 := by
        linear_combination -h
      have z1 : (1 - s) * ((1 + ε) * s - M) = 0 := by linarith
      have z2 : s * (X - (1 - ε) * (1 - s)) = 0 := by linarith
      have k1 : M = ∑ a ∈ R, (1 + ε) * p a := by
        rcases mul_eq_zero.1 z1 with h' | h'
        · linarith
        · linarith
      have k2 : X = ∑ a ∈ Rᶜ, (1 - ε) * p a := by
        rcases mul_eq_zero.1 z2 with h' | h'
        · linarith
        · linarith
      rw [hM, sum_eq_sum_iff_of_le fun a _ => min_le_right _ _] at k1
      rw [hX, eq_comm, sum_eq_sum_iff_of_le fun a _ => le_max_right _ _] at k2
      exact ⟨fun a ha => min_eq_right_iff.1 (k1 a ha),
        fun a ha => max_eq_right_iff.1 (k2 a (mem_compl.2 ha)).symm⟩
    · rintro ⟨h1, h2⟩
      have k1 : M = ∑ a ∈ R, (1 + ε) * p a :=
        sum_congr rfl fun a ha => min_eq_right (h1 a ha)
      have k2 : X = ∑ a ∈ Rᶜ, (1 - ε) * p a :=
        sum_congr rfl fun a ha => max_eq_right (h2 a (mem_compl.1 ha))
      rw [k1, k2, e1, e2]
      ring
  refine ⟨fun hs1 q hq => clippedObjective_eq R hε hp hs1 hq, hbound, hiff, ?_, ?_⟩
  · -- the maximizers when `(1 + ε) p(R) ≤ 1`
    intro hp1 hs0 hs1 hε1 hc q hq
    obtain ⟨q', hq', hc'⟩ := exists_attaining R hε hε1 hp hp1 hs0 hs1 hc
    constructor
    · intro hmax
      have hge := isMaxOn_iff.1 hmax q' hq'
      rw [(hiff hp1 hs0 hs1 q' hq'.2.2).2 hc'] at hge
      exact (hiff hp1 hs0 hs1 q hq.2.2).1 (le_antisymm (hbound hp1 q hq.2.2) hge)
    · intro hcq
      refine isMaxOn_iff.2 fun x hx => ?_
      rw [(hiff hp1 hs0 hs1 q hq.2.2).2 hcq]
      exact hbound hp1 x hx.2.2
  · -- the maximizers when `1 < (1 + ε) p(R)`
    intro hp1 hs0 hs1 hc q hq
    obtain ⟨hs1', hcomp⟩ := mass_le_one R hp hp1
    set s := ∑ b ∈ R, p b with hs
    set C := ∑ a ∈ Rᶜ, max 0 ((1 - ε) * p a) with hC
    have upper : ∀ x ∈ updates p, clippedObjective R ε p x ≤
        (1 - s) * ∑ a ∈ R, min (x a) ((1 + ε) * p a) - s * C := by
      rintro x ⟨h0, -, h2⟩
      rw [clippedObjective_eq R hε hp hs1' h2]
      have : C ≤ ∑ a ∈ Rᶜ, max (x a) ((1 - ε) * p a) :=
        sum_le_sum fun a _ => max_le_max (h0 a) le_rfl
      nlinarith
    have value : ∀ x ∈ updates p, (∀ a ∈ R, x a ≤ (1 + ε) * p a) → (∀ a ∉ R, x a = 0) →
        clippedObjective R ε p x = (1 - s) - s * C := by
      rintro x ⟨-, h1, h2⟩ hR hW
      rw [clippedObjective_eq R hε hp hs1' h2]
      have hWz : ∑ a ∈ Rᶜ, x a = 0 := sum_eq_zero fun a ha => hW a (mem_compl.1 ha)
      have e1 : ∑ a ∈ R, min (x a) ((1 + ε) * p a) = 1 := by
        rw [sum_congr rfl fun a ha => min_eq_left (hR a ha)]
        have := sum_add_sum_compl R x
        linarith
      have e2 : ∑ a ∈ Rᶜ, max (x a) ((1 - ε) * p a) = C :=
        sum_congr rfl fun a ha => by rw [hW a (mem_compl.1 ha)]
      rw [e1, e2]
      ring
    have hRle : ∀ x ∈ updates p, ∑ a ∈ R, min (x a) ((1 + ε) * p a) ≤ 1 := by
      rintro x ⟨h0, h1, -⟩
      calc ∑ a ∈ R, min (x a) ((1 + ε) * p a) ≤ ∑ a ∈ R, x a :=
            sum_le_sum fun a _ => min_le_left _ _
        _ ≤ ∑ a, x a := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => h0 a
        _ = 1 := h1
    constructor
    · intro hmax
      obtain ⟨q', hq', hR', hW'⟩ := exists_restricted R hp hs0 hc.le
      have hge := isMaxOn_iff.1 hmax q' hq'
      rw [value q' hq' hR' hW'] at hge
      have hup := upper q hq
      have h1s : 0 < 1 - s := by linarith
      have hmin1 : 1 ≤ ∑ a ∈ R, min (q a) ((1 + ε) * p a) :=
        le_of_mul_le_mul_left (by linarith : (1 - s) * 1 ≤ (1 - s) * _) h1s
      have hle : ∑ a ∈ R, min (q a) ((1 + ε) * p a) ≤ ∑ a ∈ R, q a :=
        sum_le_sum fun a _ => min_le_left _ _
      obtain ⟨hq0, hq1, -⟩ := hq
      have hW : ∑ a ∈ Rᶜ, q a = 0 := by
        have h := sum_add_sum_compl R q
        have h0 : 0 ≤ ∑ a ∈ Rᶜ, q a := sum_nonneg fun a _ => hq0 a
        linarith
      rw [sum_eq_zero_iff_of_nonneg fun a _ => hq0 a] at hW
      have heq : ∑ a ∈ R, min (q a) ((1 + ε) * p a) = ∑ a ∈ R, q a := by
        have h := sum_add_sum_compl R q
        have h0 : ∑ a ∈ Rᶜ, q a = 0 := sum_eq_zero hW
        linarith
      rw [sum_eq_sum_iff_of_le fun a _ => min_le_left _ _] at heq
      exact ⟨fun a ha => min_eq_left_iff.1 (heq a ha), fun a ha => hW a (mem_compl.2 ha)⟩
    · rintro ⟨hR, hW⟩
      refine isMaxOn_iff.2 fun x hx => ?_
      rw [value q hq hR hW]
      have h1 := upper x hx
      have h2 := hRle x hx
      have h1s : 0 < 1 - s := by linarith
      nlinarith

/-! ### Rounds -/

-- One round: every maximizer gives the right answers at least `p(R) + ε (1 - p(R))`.
private lemma one_round (R : Finset Y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {p q : Y → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hs0 : 0 < ∑ b ∈ R, p b) (hq : q ∈ updates p)
    (hmax : IsMaxOn (clippedObjective R ε p) (updates p) q) :
    ∑ b ∈ R, p b + ε * (1 - ∑ b ∈ R, p b) ≤ ∑ b ∈ R, q b := by
  obtain ⟨hs1, hcomp⟩ := mass_le_one R hp hp1
  have hsplit := sum_add_sum_compl R q
  obtain ⟨hq0, hq1, hqs⟩ := hq
  rcases hs1.lt_or_eq with hs1 | hs1
  · rcases le_or_gt ((1 + ε) * ∑ b ∈ R, p b) 1 with hc | hc
    · obtain ⟨-, hW⟩ := ((clippedObjective_maximizers R hε0 hp).2.2.2.1 hp1 hs0 hs1 hε1 hc q
        ⟨hq0, hq1, hqs⟩).1 hmax
      have : ∑ a ∈ Rᶜ, q a ≤ (1 - ε) * (1 - ∑ b ∈ R, p b) := by
        rw [← hcomp, mul_sum]
        exact sum_le_sum fun a ha => hW a (mem_compl.1 ha)
      nlinarith
    · obtain ⟨-, hW⟩ := ((clippedObjective_maximizers R hε0 hp).2.2.2.2 hp1 hs0 hs1 hc q
        ⟨hq0, hq1, hqs⟩).1 hmax
      have : ∑ a ∈ Rᶜ, q a = 0 := sum_eq_zero fun a ha => hW a (mem_compl.1 ha)
      nlinarith
  · -- all the old probability is on the right answers
    have hz : ∑ a ∈ Rᶜ, p a = 0 := by rw [hcomp, hs1]; ring
    rw [sum_eq_zero_iff_of_nonneg fun a _ => hp a] at hz
    have : ∑ a ∈ Rᶜ, q a = 0 := sum_eq_zero fun a ha => hqs a (hz a ha)
    rw [hs1]
    linarith

-- The divergence of a maximizer from the old policy is at least `ε log (1 / p(R)) - log 2`.
private lemma kl_lower (R : Finset Y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {p q : Y → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hs0 : 0 < ∑ b ∈ R, p b) (hq : q ∈ updates p)
    (hmax : IsMaxOn (clippedObjective R ε p) (updates p) q) :
    ε * Real.log (∑ b ∈ R, p b)⁻¹ - Real.log 2 ≤ ∑ a, q a * Real.log (q a / p a) := by
  have hround := one_round R hε0 hε1 hp hp1 hs0 hq hmax
  obtain ⟨hs1, hcomp⟩ := mass_le_one R hp hp1
  obtain ⟨hq0, hq1, hqs⟩ := hq
  have hqcomp : ∑ a ∈ Rᶜ, q a = 1 - ∑ b ∈ R, q b := by
    have := sum_add_sum_compl R q
    linarith
  -- the log-sum inequality on the answers of positive old probability
  have logsum : ∀ T : Finset Y, (∑ a ∈ T, q a) * Real.log ((∑ a ∈ T, q a) / ∑ a ∈ T, p a) ≤
      ∑ a ∈ T, q a * Real.log (q a / p a) := by
    intro T
    have hzero : ∀ a, ¬ 0 < p a → p a = 0 := fun a h => le_antisymm (not_lt.1 h) (hp a)
    have e1 : ∑ a ∈ T, q a = ∑ a ∈ T.filter (fun a => 0 < p a), q a := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rfl
      · exact hqs a (hzero a h)
    have e2 : ∑ a ∈ T, p a = ∑ a ∈ T.filter (fun a => 0 < p a), p a := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rfl
      · exact hzero a h
    have e3 : ∑ a ∈ T, q a * Real.log (q a / p a) =
        ∑ a ∈ T.filter (fun a => 0 < p a), q a * Real.log (q a / p a) := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rfl
      · rw [hqs a (hzero a h), zero_mul]
    rw [e1, e2, e3]
    exact Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div _ q p (fun a _ => hq0 a)
      fun a ha => (mem_filter.1 ha).2
  have h1 := logsum R
  have h2 := logsum Rᶜ
  rw [hqcomp, hcomp] at h2
  have hsplit : ∑ a ∈ R, q a * Real.log (q a / p a) + ∑ a ∈ Rᶜ, q a * Real.log (q a / p a) =
      ∑ a, q a * Real.log (q a / p a) := sum_add_sum_compl R _
  set y := ∑ b ∈ R, p b with hy
  set x := ∑ b ∈ R, q b with hx
  have hx1 : x ≤ 1 := by
    have : 0 ≤ ∑ a ∈ Rᶜ, q a := sum_nonneg fun a _ => hq0 a
    linarith
  have hxε : ε ≤ x := by nlinarith
  have hx0 : 0 < x := by nlinarith
  have hlogy : 0 ≤ Real.log y⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨hs0, hs1⟩)
  have hA : x * Real.log (x / y) = x * Real.log x + x * Real.log y⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul hx0.ne' (inv_ne_zero hs0.ne')]
    ring
  have hB : (1 - x) * Real.log (1 - x) ≤ (1 - x) * Real.log ((1 - x) / (1 - y)) := by
    rcases (sub_nonneg.2 hx1).eq_or_lt with h | h
    · rw [← h]
      simp
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log h ?_) h.le
      have h1y : 0 < 1 - y := by nlinarith
      rw [le_div_iff₀ h1y]
      nlinarith
  have hH := Real.binEntropy_le_log_two (p := x)
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def] at hH
  nlinarith [mul_le_mul_of_nonneg_right hxε hlogy]

/-- **With rewards $1$ on a set $R$ of right answers and $0$ elsewhere and $0 \le \epsilon \le 1$,
from every old policy $p$, nonnegative with sum $1$ and $p(R) > 0$, the clipped objective has a
maximizer, every maximizer $q$ has $q(R) \ge p(R) + \epsilon(1 - p(R))$ and
$\sum_a q(a) \log(q(a)/p(a)) \ge \epsilon \log(1/p(R)) - \log 2$, and after $k$ rounds that each
maximize the clipped objective of the last policy, $1 - p_k(R) \le (1 - \epsilon)^k (1 - p_0(R))$.**
Let $Y$ be a finite set of answers with decidable equality, $R \subseteq Y$ the set of right
answers, with reward $1$ on $R$ and $0$ elsewhere, $\epsilon$ a real number, and
$p : Y \to \mathbb{R}$ an old policy with $p(a) \ge 0$ for every $a$; write
$p(R) = \sum_{b \in R} p(b)$. For a real function $q$ on $Y$, the clipped objective is
$L_p(q) = \sum_{a \in Y} p(a) \min(\rho_a A(a), c_a A(a))$, where $\rho_a = q(a)/p(a)$, a quotient
by $0$ being $0$, $c_a = \min(\max(\rho_a, 1 - \epsilon), 1 + \epsilon)$, and $A(a) = 1 - p(R)$ if
$a \in R$ and $A(a) = -p(R)$ otherwise. A new policy is a function $q$ with $q(a) \ge 0$ for every
$a$, $\sum_{a} q(a) = 1$ and $q(a) = 0$ wherever $p(a) = 0$, and a maximizer is a new policy at
which $L_p$ is largest among the new policies. Suppose $0 \le \epsilon \le 1$, and write
$q(R) = \sum_{b \in R} q(b)$. Then:

1. for every old policy $p$ with $\sum_a p(a) = 1$ and $p(R) > 0$, there is a maximizer;
2. for every such $p$, every maximizer $q$ has $q(R) \ge p(R) + \epsilon(1 - p(R))$ and
   $\sum_a q(a) \log(q(a)/p(a)) \ge \epsilon \log(1/p(R)) - \log 2$, with the natural logarithm and
   $\log 0 = 0$;
3. for every sequence $p_0, p_1, \dots$ of real functions on $Y$ with $p_0(a) \ge 0$,
   $\sum_a p_0(a) = 1$ and $p_0(R) > 0$, such that for every $k$ the function $p_{k+1}$ is a new
   policy for the old policy $p_k$ and a maximizer of $L_{p_k}$, one has
   $1 - p_k(R) \le (1 - \epsilon)^k (1 - p_0(R))$ for every $k$.

Source: derived here. Background: J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov,
*Proximal Policy Optimization Algorithms*, preprint, arXiv:1707.06347v2, 2017 (not read;
unverified). -/
theorem clipped_rounds (R : Finset Y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∀ p : Y → ℝ, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → 0 < ∑ b ∈ R, p b →
      ∃ q ∈ updates p, IsMaxOn (clippedObjective R ε p) (updates p) q) ∧
    (∀ p q : Y → ℝ, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → 0 < ∑ b ∈ R, p b → q ∈ updates p →
      IsMaxOn (clippedObjective R ε p) (updates p) q →
      ∑ b ∈ R, p b + ε * (1 - ∑ b ∈ R, p b) ≤ ∑ b ∈ R, q b ∧
      ε * Real.log (∑ b ∈ R, p b)⁻¹ - Real.log 2 ≤ ∑ a, q a * Real.log (q a / p a)) ∧
    ∀ P : ℕ → Y → ℝ, (∀ a, 0 ≤ P 0 a) → ∑ a, P 0 a = 1 → 0 < ∑ b ∈ R, P 0 b →
      (∀ k, P (k + 1) ∈ updates (P k) ∧
        IsMaxOn (clippedObjective R ε (P k)) (updates (P k)) (P (k + 1))) →
      ∀ k, 1 - ∑ b ∈ R, P k b ≤ (1 - ε) ^ k * (1 - ∑ b ∈ R, P 0 b) := by
  refine ⟨fun p hp hp1 hs0 => ?_, fun p q hp hp1 hs0 hq hmax =>
    ⟨one_round R hε0 hε1 hp hp1 hs0 hq hmax, kl_lower R hε0 hε1 hp hp1 hs0 hq hmax⟩, ?_⟩
  · obtain ⟨hs1, hcomp⟩ := mass_le_one R hp hp1
    have hmax := clippedObjective_maximizers R hε0 hp
    rcases hs1.lt_or_eq with hs1 | hs1
    · rcases le_or_gt ((1 + ε) * ∑ b ∈ R, p b) 1 with hc | hc
      · obtain ⟨q, hq, hcq⟩ := exists_attaining R hε0 hε1 hp hp1 hs0 hs1 hc
        exact ⟨q, hq, (hmax.2.2.2.1 hp1 hs0 hs1 hε1 hc q hq).2 hcq⟩
      · obtain ⟨q, hq, hR, hW⟩ := exists_restricted R hp hs0 hc.le
        exact ⟨q, hq, (hmax.2.2.2.2 hp1 hs0 hs1 hc q hq).2 ⟨hR, hW⟩⟩
    · -- the objective is `0` on every policy
      refine ⟨p, ⟨hp, hp1, fun a ha => ha⟩, isMaxOn_iff.2 fun x hx => ?_⟩
      have hz : ∑ a ∈ Rᶜ, p a = 0 := by rw [hcomp, hs1]; ring
      rw [sum_eq_zero_iff_of_nonneg fun a _ => hp a] at hz
      have hzero : ∀ x ∈ updates p, clippedObjective R ε p x = 0 := by
        rintro x ⟨-, -, h2⟩
        have hW : ∑ a ∈ Rᶜ, max (x a) ((1 - ε) * p a) = 0 :=
          sum_eq_zero fun a ha => by rw [h2 a (hz a ha), hz a ha]; simp
        rw [hmax.1 hs1.le x h2, hs1, hW]
        ring
      rw [hzero x hx, hzero p ⟨hp, hp1, fun a ha => ha⟩]
  · intro P hP0 hP1 hPR hstep
    have key : ∀ k, (∀ a, 0 ≤ P k a) ∧ ∑ a, P k a = 1 ∧ 0 < ∑ b ∈ R, P k b ∧
        1 - ∑ b ∈ R, P k b ≤ (1 - ε) ^ k * (1 - ∑ b ∈ R, P 0 b) := by
      intro k
      induction k with
      | zero => exact ⟨hP0, hP1, hPR, by simp⟩
      | succ k ih =>
        obtain ⟨h0, h1, h2, h3⟩ := ih
        obtain ⟨hmem, hmax⟩ := hstep k
        have hround := one_round R hε0 hε1 h0 h1 h2 hmem hmax
        obtain ⟨hsle, -⟩ := mass_le_one R h0 h1
        refine ⟨hmem.1, hmem.2.1, by nlinarith, ?_⟩
        calc 1 - ∑ b ∈ R, P (k + 1) b ≤ (1 - ε) * (1 - ∑ b ∈ R, P k b) := by linarith
          _ ≤ (1 - ε) * ((1 - ε) ^ k * (1 - ∑ b ∈ R, P 0 b)) :=
            mul_le_mul_of_nonneg_left h3 (by linarith)
          _ = (1 - ε) ^ (k + 1) * (1 - ∑ b ∈ R, P 0 b) := by ring
    exact fun k => (key k).2.2.2

end Cslib.MachineLearning.ClippedRounds
