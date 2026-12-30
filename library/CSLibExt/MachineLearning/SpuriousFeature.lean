/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rule of largest training accuracy can follow a spurious feature

A binary label $Y$ comes with two binary features. In the training law, given each label $Y = y$,
the spurious feature $S$ and the core feature $C$ are independent and equal $y$ with probabilities
$\rho$ and $q$, where $1/2 < q < \rho \le 1$; in the first theorem $Y$ is a fair coin. A rule maps
$(S, C)$ to a guess of $Y$.

* `accuracy_le_spurious`: when $Y$ is a fair coin, the rule of largest accuracy on this training law
  is unique and equals $S$ at all four inputs, because $\rho (1 - q) > q (1 - \rho)$.
* `accuracy_shift`: under any law in which $S$ is independent of the pair $(Y, C)$ and $C$ equals
  $Y$ with probability $q$ given $Y$, the rule $S$ has accuracy $\sum_y P(Y = y) P(S = y)$, which is
  $1/2$ when $S$ is a fair coin, and the rule $C$ has accuracy $q$.
* `worst_group`: over the four groups given by $Y$ and $S$, when $C$ equals $Y$ with probability
  $q \in [1/2, 1]$ in each group, the rule $S$ has accuracy $0$ on the groups with $S \ne Y$, the
  rule $C$ has accuracy $q$ on every group, and no rule of $(S, C)$ has a smallest group accuracy
  above $q$.

**Reading.** For $\rho = 19/20$, $q = 9/10$ and $Y$ a fair coin, the rule of largest training
accuracy follows $S$, with accuracy $19/20$ against $9/10$ for $C$; when $S$ becomes a fair coin
independent of the pair $(Y, C)$, it has accuracy $1/2$ against $9/10$, and its smallest group
accuracy is $0$ against $9/10$. With $P(Y = 1) = 99/100$ instead of a fair coin, the constant guess
$1$ has a larger training accuracy than $S$ (tests).

## References

* R. Geirhos et al., *Shortcut learning in deep neural networks*, Nature Machine Intelligence 2
  (2020).
* S. Sagawa, P. W. Koh, T. B. Hashimoto and P. Liang, *Distributionally robust neural networks for
  group shifts*, ICLR 2020.
-/

@[expose] public section

namespace Cslib.MachineLearning.SpuriousFeature

-- the accuracy of a rule is the sum over the inputs of the weight of its guess
private lemma accuracy_eq (P : Bool → Bool → Bool → ℝ) (f : Bool → Bool → Bool) :
    (∑ y, ∑ s, ∑ c, if f s c = y then P y s c else 0) = ∑ s, ∑ c, P (f s c) s c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by simp

/-- **When $Y$ is a fair coin and, given each label $Y = y$, the features $S$ and $C$ are
independent and equal $y$ with probabilities $\rho$ and $q$, $1/2 < q < \rho \le 1$, the rule of
largest accuracy on the training law is unique and equals $S$ at all four inputs.** Let
$1/2 < q < \rho$ be real numbers, let $a(s, y) = \rho$ if $s = y$ and $1 - \rho$ otherwise, let
$b(c, y) = q$ if $c = y$ and $1 - q$ otherwise, and let $P(y, s, c) = \tfrac12 a(s, y) b(c, y)$ be
the weights of $(Y, S, C) \in \{0, 1\}^3$, the training law when $\rho \le 1$. For every rule $f$
mapping $(s, c)$ to a guess, the score, which is the accuracy when $\rho \le 1$,
$\sum_{y, s, c} P(y, s, c) \mathbf 1\{f(s, c) = y\}$ is at most that of the rule $(s, c) \mapsto s$,
with equality exactly when $f$ is that rule. The reason is $\rho (1 - q) > q (1 - \rho)$, that is
$\rho/(1 - \rho) > q/(1 - q)$ for $\rho < 1$: when $S$ and $C$ disagree, $S$ is the likelier.

Source: derived here. Shortcut learning, a rule that follows a feature correlated with the label in
training, is described in R. Geirhos et al., *Shortcut learning in deep neural networks*, Nature
Machine Intelligence 2 (2020). -/
theorem accuracy_le_spurious {P : Bool → Bool → Bool → ℝ} {ρ q : ℝ} (hq : 1 / 2 < q) (hqρ : q < ρ)
    (hP : ∀ y s c, P y s c = 1 / 2 * (if s = y then ρ else 1 - ρ) * (if c = y then q else 1 - q))
    (f : Bool → Bool → Bool) :
    (∑ y, ∑ s, ∑ c, if f s c = y then P y s c else 0) ≤
        (∑ y, ∑ s, ∑ c, if s = y then P y s c else 0) ∧
      ((∑ y, ∑ s, ∑ c, if f s c = y then P y s c else 0) =
          (∑ y, ∑ s, ∑ c, if s = y then P y s c else 0) ↔ f = fun s _ => s) := by
  -- the two comparisons of a guess of `S` with the other guess
  have h1 : (1 - ρ) * (1 - q) < ρ * q := by nlinarith
  have h2 : (1 - ρ) * q < ρ * (1 - q) := by nlinarith
  -- at every input, guessing `S` has at least the weight of any guess, and more for the other
  have hle : ∀ b s c, P b s c ≤ P s s c := by
    intro b s c
    cases b <;> cases s <;> cases c <;> simp [hP] <;> nlinarith
  have heq : ∀ b s c, P b s c = P s s c → b = s := by
    intro b s c h
    cases b <;> cases s <;> cases c <;> simp [hP] at h ⊢ <;> nlinarith
  have hS := accuracy_eq P fun s _ => s
  rw [accuracy_eq, hS]
  refine ⟨Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ => hle _ s c,
    fun h => ?_, fun h => by rw [h]⟩
  have hall := (Finset.sum_eq_sum_iff_of_le fun s _ =>
    Finset.sum_le_sum fun c _ => hle (f s c) s c).1 h
  funext s c
  exact heq _ s c ((Finset.sum_eq_sum_iff_of_le fun c _ => hle (f s c) s c).1
    (hall s (Finset.mem_univ s)) c (Finset.mem_univ c))

/-- **For real weights $\pi$ and $\sigma$ on $\{0, 1\}$ of sum $1$ and a real $q$, when $(Y, S, C)$
has the weights $\pi(y) \sigma(s) (q \text{ if } c = y \text{ else } 1 - q)$, the rule $S$ has the
score $\sum_y \pi(y) \sigma(y)$ and the rule $C$ the score $q$.** The score of a rule $f$ of
$(s, c)$ is the sum of the weights with $f(s, c) = y$. For $\pi, \sigma \ge 0$ and $q \in [0, 1]$
the weights are the law under which $S$ is independent of the pair $(Y, C)$ and $C$ equals $Y$ with
probability $q$ given $Y$, and the scores are accuracies: the rule $(s, c) \mapsto s$ has accuracy
$\sum_y P(Y = y) P(S = y)$, which is $1/2$ when $S$ is a fair coin, and the rule $(s, c) \mapsto c$
has accuracy $q$.

Source: derived here. Shortcut learning and its failure when the correlation disappears are
described in R. Geirhos et al., *Shortcut learning in deep neural networks*, Nature Machine
Intelligence 2 (2020). -/
theorem accuracy_shift {P : Bool → Bool → Bool → ℝ} {π σ : Bool → ℝ} {q : ℝ}
    (hπ : ∑ y, π y = 1) (hσ : ∑ s, σ s = 1)
    (hP : ∀ y s c, P y s c = π y * σ s * (if c = y then q else 1 - q)) :
    (∑ y, ∑ s, ∑ c, if s = y then P y s c else 0) = ∑ y, π y * σ y ∧
      (∑ y, ∑ s, ∑ c, if c = y then P y s c else 0) = q := by
  have hS := accuracy_eq P fun s _ => s
  have hC := accuracy_eq P fun _ c => c
  rw [hS, hC]
  simp only [Fintype.sum_bool, hP] at hπ hσ ⊢
  simp only [ite_true, Bool.true_eq_false, Bool.false_eq_true, ite_false]
  constructor
  · ring
  · linear_combination q * (σ true + σ false) * hπ + q * hσ

/-- **For $q \ge 1/2$, when $C$ equals $Y$ with weight $q$ and differs from it with weight $1 - q$
in each of the four groups given by $Y$ and $S$, the rule $S$ has the score $0$ on the groups with
$S \ne Y$, the rule $C$ has the score $q$ on every group, and no rule of $(S, C)$ has a smallest
group score above $q$.** The score of a rule $f$ on the group $(y, s)$ is
$\sum_c (q \text{ if } c = y \text{ else } 1 - q) \mathbf 1\{f(s, c) = y\}$. For $q \le 1$ it is the
accuracy of $f$ on the group when $C$ equals $Y$ with probability $q$ given the group, as when $S$
and $C$ are conditionally independent given $Y$; a group of probability $0$ has its score too. For
every rule $f$ some group has a score of at most $q$.

Source: derived here. The accuracy on the worst group is the criterion of S. Sagawa, P. W. Koh, T.
B. Hashimoto and P. Liang, *Distributionally robust neural networks for group shifts*, ICLR 2020. -/
theorem worst_group {q : ℝ} (hq : 1 / 2 ≤ q) :
    (∀ y s : Bool, s ≠ y → (∑ c, if s = y then (if c = y then q else 1 - q) else 0) = 0) ∧
    (∀ y : Bool, (∑ c, if c = y then (if c = y then q else 1 - q) else 0) = q) ∧
    ∀ f : Bool → Bool → Bool, ∃ y s,
      (∑ c, if f s c = y then (if c = y then q else 1 - q) else 0) ≤ q := by
  refine ⟨fun y s h => by simp [h], fun y => ?_, fun f => ?_⟩
  · cases y <;> simp
  · -- for `s = true`, one of the two groups has accuracy at most `q`
    cases h1 : f true true <;> cases h0 : f true false
    · exact ⟨true, true, by simp [h1, h0]; linarith⟩
    · exact ⟨true, true, by simp [h1, h0]; linarith⟩
    · exact ⟨true, true, by simp [h1, h0]⟩
    · exact ⟨false, true, by simp [h1, h0]; linarith⟩

end Cslib.MachineLearning.SpuriousFeature
