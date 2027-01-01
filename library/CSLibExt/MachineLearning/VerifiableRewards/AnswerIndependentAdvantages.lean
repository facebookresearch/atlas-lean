/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.ClippedRounds

/-!
# With advantages independent of the answer, the clipped objective gives no direction of improvement

Proximal policy optimization replaces the old policy $p$ by a maximizer of the clipped objective
$J(q) = \sum_a p(a)\, \mathbb{E}[\min(\rho_a A, \bar\rho_a A)]$, where $\rho_a = q(a)/p(a)$ is the
ratio of the new to the old probability of the answer $a$, $\bar\rho_a$ is $\rho_a$ clipped to
$[1 - \epsilon, 1 + \epsilon]$, and $A$ is the advantage. When the advantage is independent of the
answer and of mean $0$, as for random rewards with a baseline that does not look at the answer, the
objective of a policy $q$ that vanishes where $p$ does is $J(q) = -m \sum_a |q(a) - \bar q(a)|$,
where $\bar q(a) = \min(\max(q(a), (1 - \epsilon) p(a)), (1 + \epsilon) p(a))$ and $m$ is the mean
of the positive part of $A$. For $\epsilon \ge 0$ this $\bar q(a)$ is $q(a)$ clipped to
$[(1 - \epsilon) p(a), (1 + \epsilon) p(a)]$, and when moreover $m > 0$, $J \le 0 = J(p)$ and the
maximizers are exactly the policies within these bounds: in exact expectation the clipped objective
gives no direction of improvement.

* `clippedObjective`: the clipped objective of a new policy, with the clipped term `PPO.clipTerm`,
  for an advantage of finite law independent of the answer.
* `clippedObjective_eq`: the identity above, for an advantage of mean $0$.
* `isMaxOn_clippedObjective_iff`: for $\epsilon \ge 0$ and a positive mean of $A^+$, the maximizers
  among the policies that vanish where the old one does (`ClippedRounds.updates`) are those with
  $(1 - \epsilon) p \le q \le (1 + \epsilon) p$.

**Reading.** For two answers of old probability $1/2$, advantages $\pm 1$ with probability $1/2$
each and $\epsilon = 1/5$, the policy $(7/10, 3/10)$ has $J = -1/10$, and the policies within
$[2/5, 3/5]$ are the maximizers (tests).

## References

* R. Shao et al., *Spurious Rewards: Rethinking Training Signals in RLVR*, 2025.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.AnswerIndependentAdvantages

open Finset Cslib.MachineLearning

variable {Y J : Type*} [Fintype Y] [Fintype J]

/-- **The clipped objective with an advantage independent of the answer.** For a finite set of
answers, an old policy $p$, a new policy $q$, $\epsilon \in \mathbb{R}$ and real weights $w_j$ of
the values $A_j$ of the advantage, $j$ in a finite set, the same for every answer, the number
$\sum_a p(a) \sum_j w_j \min(\rho_a A_j, \bar\rho_a A_j)$, where $\rho_a = q(a)/p(a)$ and
$\bar\rho_a = \min(\max(\rho_a, 1 - \epsilon), 1 + \epsilon)$. Where $p(a) = 0$ the ratio is $0$ by
the convention $x/0 = 0$, and such an answer has weight $0$ in the sum. When $w$ is a probability
law, this is the mean over an advantage that takes the value $A_j$ with probability $w_j$ whatever
the answer.

Source: the clipped objective of J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov,
*Proximal Policy Optimization Algorithms*, 2017, for an advantage independent of the answer, in
substance. -/
noncomputable def clippedObjective (ε : ℝ) (w A : J → ℝ) (p q : Y → ℝ) : ℝ :=
  ∑ a, p a * ∑ j, w j * PPO.clipTerm ε (q a / p a) (A j)


-- the clipped term splits into the positive and the negative part of the advantage
private theorem min_mul_split (ρ c A : ℝ) :
    min (ρ * A) (c * A) = max A 0 * min ρ c - max (-A) 0 * max ρ c := by
  rcases le_total 0 A with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), zero_mul, sub_zero, ← min_mul_of_nonneg _ _ h,
      mul_comm]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_mul, zero_sub]
    rcases le_total ρ c with h2 | h2
    · rw [min_eq_right (mul_le_mul_of_nonpos_right h2 h), max_eq_right h2]; ring
    · rw [min_eq_left (mul_le_mul_of_nonpos_right h2 h), max_eq_left h2]; ring

-- the mean clipped term at the ratio `ρ` is `-m |ρ - clip ρ|`
private theorem sum_clipTerm (ε : ℝ) {w A : J → ℝ} (hA : ∑ j, w j * A j = 0) (ρ : ℝ) :
    ∑ j, w j * PPO.clipTerm ε ρ (A j) =
      -(∑ j, w j * max (A j) 0) * |ρ - min (max ρ (1 - ε)) (1 + ε)| := by
  set c := min (max ρ (1 - ε)) (1 + ε)
  have hneg : ∑ j, w j * max (-A j) 0 = ∑ j, w j * max (A j) 0 := by
    have h : ∀ j, w j * max (-A j) 0 = w j * max (A j) 0 - w j * A j := fun j => by
      rcases le_total 0 (A j) with h | h
      · rw [max_eq_right (by linarith), max_eq_left h]; ring
      · rw [max_eq_left (by linarith), max_eq_right h]; ring
    simp only [h, sum_sub_distrib, hA, sub_zero]
  have h1 : ∀ j, w j * PPO.clipTerm ε ρ (A j) =
      w j * max (A j) 0 * min ρ c - w j * max (-A j) 0 * max ρ c := fun j => by
    rw [PPO.clipTerm, min_mul_split]; ring
  simp only [h1, sum_sub_distrib, ← sum_mul, hneg]
  rw [← max_sub_min_eq_abs, max_comm c ρ, min_comm c ρ]
  ring

/-- **When the values $A_j$ of the advantage and their weights $w_j$ are the same for every answer
and $\sum_j w_j A_j = 0$, the clipped objective of a new policy $q$ that vanishes where the old
policy $p$ does is $-m \sum_a |q(a) - \min(\max(q(a), (1 - \epsilon) p(a)), (1 + \epsilon) p(a))|$,
with $m = \sum_j w_j \max(A_j, 0)$.** For a finite set of answers, $\epsilon \in \mathbb{R}$, real
weights $w_j$ of the values $A_j$ of the advantage, the same for every answer, with
$\sum_j w_j A_j = 0$, an old policy $p \ge 0$ and a new policy $q$ that vanishes where $p$ does,
$J(q) = -m \sum_a |q(a) - \min(\max(q(a), (1 - \epsilon) p(a)), (1 + \epsilon) p(a))|$, where
$m = \sum_j w_j \max(A_j, 0)$, which for a probability law $w$ is the mean of the positive part of
the advantage, and equals the mean of its negative part. For $\epsilon \ge 0$ the inner minimum is
$q(a)$ clipped to the bounds.

Source: derived here. -/
theorem clippedObjective_eq (ε : ℝ) {w A : J → ℝ} (hA : ∑ j, w j * A j = 0) {p q : Y → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, p a = 0 → q a = 0) :
    clippedObjective ε w A p q = -(∑ j, w j * max (A j) 0) *
      ∑ a, |q a - min (max (q a) ((1 - ε) * p a)) ((1 + ε) * p a)| := by
  rw [clippedObjective, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_clipTerm ε hA]
  rcases (hp a).eq_or_lt with h0 | hpos
  · rw [← h0, hq a h0.symm]; simp
  · have hρ : p a * (q a / p a) = q a := by field_simp
    have hc : p a * min (max (q a / p a) (1 - ε)) (1 + ε) =
        min (max (q a) ((1 - ε) * p a)) ((1 + ε) * p a) := by
      rw [mul_min_of_nonneg _ _ hpos.le, mul_max_of_nonneg _ _ hpos.le, hρ]
      ring_nf
    rw [mul_left_comm, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub, hρ, hc]

/-- **For $\epsilon \ge 0$, when the values $A_j$ of the advantage and their weights $w_j$ are the
same for every answer, $\sum_j w_j A_j = 0$ and $\sum_j w_j \max(A_j, 0) > 0$, the maximizers of the
clipped objective among the policies that vanish where the old policy $p$ does are exactly those
within the bounds $(1 \pm \epsilon) p$.** For a finite set of answers, $\epsilon \ge 0$, real
weights $w_j$ of the values $A_j$ of the advantage, the same for every answer (its law when they are
a probability law), with $\sum_j w_j A_j = 0$ and $\sum_j w_j \max(A_j, 0) > 0$, an old policy $p$
($p \ge 0$, $\sum_a p(a) = 1$) and a new policy $q$ among the policies that vanish where the old one
does, $q$ maximizes the clipped objective among these policies if and only if
$(1 - \epsilon) p(a) \le q(a) \le (1 + \epsilon) p(a)$ for every answer $a$; the old policy is one
of them.

Source: derived here. -/
theorem isMaxOn_clippedObjective_iff {ε : ℝ} (hε : 0 ≤ ε) {w A : J → ℝ} (hA : ∑ j, w j * A j = 0)
    (hm : 0 < ∑ j, w j * max (A j) 0) {p : Y → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {q : Y → ℝ} (hq : q ∈ ClippedRounds.updates p) :
    IsMaxOn (clippedObjective ε w A p) (ClippedRounds.updates p) q ↔
      ∀ a, (1 - ε) * p a ≤ q a ∧ q a ≤ (1 + ε) * p a := by
  set m := ∑ j, w j * max (A j) 0
  set S : (Y → ℝ) → ℝ := fun r => ∑ a, |r a - min (max (r a) ((1 - ε) * p a)) ((1 + ε) * p a)|
  have hJ : ∀ r ∈ ClippedRounds.updates p, clippedObjective ε w A p r = -m * S r :=
    fun r hr => clippedObjective_eq ε hA hp hr.2.2
  have hS : ∀ r, 0 ≤ S r := fun r => sum_nonneg fun a _ => abs_nonneg _
  -- a term vanishes exactly when the value lies between the two bounds
  have hterm : ∀ x a, |x - min (max x ((1 - ε) * p a)) ((1 + ε) * p a)| = 0 ↔
      (1 - ε) * p a ≤ x ∧ x ≤ (1 + ε) * p a := fun x a => by
    have hle : (1 - ε) * p a ≤ (1 + ε) * p a := by nlinarith [hp a]
    rw [abs_eq_zero, sub_eq_zero]
    constructor
    · intro h
      refine ⟨?_, h ▸ min_le_right _ _⟩
      by_contra hlt
      push Not at hlt
      rw [max_eq_right hlt.le, min_eq_left hle] at h
      linarith
    · rintro ⟨h1, h2⟩
      rw [max_eq_left h1, min_eq_left h2]
  have hS0 : ∀ r, S r = 0 ↔ ∀ a, (1 - ε) * p a ≤ r a ∧ r a ≤ (1 + ε) * p a := fun r => by
    rw [sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg _]
    simp only [mem_univ, true_implies, hterm]
  have hpmem : p ∈ ClippedRounds.updates p := ⟨hp, hp1, fun a h => h⟩
  have hSp : S p = 0 := (hS0 p).2 fun a => ⟨by nlinarith [hp a], by nlinarith [hp a]⟩
  constructor
  · intro hmax
    have h := hmax hpmem
    simp only [Set.mem_ofPred_eq, hJ p hpmem, hJ q hq, hSp, mul_zero] at h
    have : S q ≤ 0 := by nlinarith [hS q]
    exact (hS0 q).1 (le_antisymm this (hS q))
  · intro hb r hr
    simp only [Set.mem_ofPred_eq, hJ r hr, hJ q hq, (hS0 q).2 hb, mul_zero]
    nlinarith [hS r]

end Cslib.MachineLearning.VerifiableRewards.AnswerIndependentAdvantages
