/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.CounterfactualReach
import Mathlib.Tactic

/-!
# Immediate counterfactual regret

Fix a finite extensive-form game, a player $i$ and behavior profiles $\sigma^1, \dots, \sigma^T$
played in $T$ rounds. At an information set $I$ of $i$, how much would the player have gained, in
reach-weighted counterfactual value, by always playing one action $a$ at $I$ and keeping the rest of
each profile?

* `cumulativeCounterfactualRegret`: the cumulative counterfactual regret
  $C_i^T(I, a) = \sum_{t=1}^T \bigl(v_i(\sigma^{t, I \to a}, I) - v_i(\sigma^t, I)\bigr)$, where
  $\sigma^{t, I \to a}$ is $\sigma^t$ with the distribution of $i$ at $I$ replaced by the point
  mass at $a$.
* `immediateCounterfactualRegret`: for a nonempty finite action set at $I$, the immediate
  counterfactual regret $R_{i, \mathrm{imm}}^T(I) = \frac{1}{T} \max_a C_i^T(I, a)$ (the number
  $0$ for $T = 0$).
* `counterfactualReach_update_self`, `counterfactualValue_update_sub_eq_zero`,
  `cumulativeCounterfactualRegret_eq_sum_filter`: for finite action sets, the strategy of $i$ does
  not change the counterfactual reach $\pi_{-i}^\sigma(I)$; so a round with zero counterfactual
  reach at $I$ contributes zero, and $C_i^T(I, a)$ is the sum over the rounds of positive
  counterfactual reach.

**Reading.** The counterfactual value weighs the histories of $I$ by the probability that chance
and the other players lead to them; when that weight is zero in a round, no change of the play of
$i$ at $I$ matters in that round.

## Conventions

The rounds are indexed by `Fin T`. The definitions do not need perfect recall.

## References

* M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
  incomplete information*, Advances in Neural Information Processing Systems 20 (2007).
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

open Finset
open scoped ENNReal

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w} [DecidableEq ι]
  [∀ i, DecidableEq (I i)]

omit [∀ i, DecidableEq (I i)] in
-- The reach of a history by chance and the others does not depend on the strategy of `i`.
private theorem occurrenceOtherReach_update_self (i : ι) (σ : ∀ j, BehaviorStrategy A j)
    (τ : BehaviorStrategy A i) : ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence),
    occurrenceOtherReach i (Function.update σ i τ) t o = occurrenceOtherReach i σ t o
  | .terminal _, _ => rfl
  | .chance _ _, none => rfl
  | .chance law next, some o => by
    simp only [occurrenceOtherReach]
    rw [occurrenceOtherReach_update_self i σ τ (next o.1) o.2]
  | .decision _ _ _, none => rfl
  | .decision j h next, some o => by
    simp only [occurrenceOtherReach]
    rw [occurrenceOtherReach_update_self i σ τ (next o.1) o.2]
    by_cases hj : j = i <;> simp [hj]

variable [∀ i h, Fintype (A i h)]

/-- **The cumulative counterfactual regret of an action.** In a finite extensive-form game with
finite action sets, let $\sigma^1, \dots, \sigma^T$ be behavior profiles, $i$ a player, $I$ an
information set of $i$ and $a$ an action at $I$. With $v_i$ the reach-weighted counterfactual value
and $\sigma^{t, I \to a}$ the profile $\sigma^t$ in which the distribution of $i$ at $I$ is replaced
by the point mass at $a$,

$$
C_i^T(I, a) = \sum_{t=1}^T \bigl(v_i(\sigma^{t, I \to a}, I) - v_i(\sigma^t, I)\bigr),
$$

the number $0$ for $T = 0$.

Source: M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
incomplete information*, Advances in Neural Information Processing Systems 20 (2007), in
substance, with the reach-weighted value. -/
noncomputable def cumulativeCounterfactualRegret (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (h : I i) (a : A i h) : ℝ :=
  ∑ s, (t.counterfactualValue i
      (Function.update (σs s) i (Function.update (σs s i) h (PMF.pure a))) h -
    t.counterfactualValue i (σs s) h)

/-- **The immediate counterfactual regret of an information set.** In a finite extensive-form game
with finite action sets, let $\sigma^1, \dots, \sigma^T$ be behavior profiles, $i$ a player and $I$
an information set of $i$ with a nonempty action set $A(I)$. With $C_i^T(I, a)$ the cumulative
counterfactual regret of the action $a$,

$$
R_{i, \mathrm{imm}}^T(I) = \frac{1}{T} \max_{a \in A(I)} C_i^T(I, a),
$$

the number $0$ for $T = 0$.

Source: M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
incomplete information*, Advances in Neural Information Processing Systems 20 (2007), in
substance. -/
noncomputable def immediateCounterfactualRegret (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (h : I i) [Nonempty (A i h)] : ℝ :=
  (univ.sup' univ_nonempty fun a ↦ t.cumulativeCounterfactualRegret i σs h a) / T

omit [∀ i, DecidableEq (I i)] in
/-- **The strategy of a player does not change their counterfactual reach.** In a finite
extensive-form game with finite action sets, for a player $i$, a behavior profile $\sigma$, a
behavior strategy $\tau$ of $i$ and an information set $I$ of $i$, the counterfactual reach of $I$
is the same under $\sigma$ and under $(\tau, \sigma_{-i})$:
$\pi_{-i}^{(\tau, \sigma_{-i})}(I) = \pi_{-i}^\sigma(I)$.

Source: derived here. -/
theorem counterfactualReach_update_self (t : ExtensiveFormGame ι I A) (i : ι)
    (σ : ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) (h : I i) :
    t.counterfactualReach i (Function.update σ i τ) h = t.counterfactualReach i σ h := by
  simp only [counterfactualReach, occurrenceOtherReach_update_self]

omit [∀ i, DecidableEq (I i)] in
/-- **At zero counterfactual reach, a change of strategy does not change the counterfactual
value.** In a finite extensive-form game with finite action sets, for a player $i$, a behavior
profile $\sigma$, a behavior strategy $\tau$ of $i$ and an information set $I$ of $i$ with
$\pi_{-i}^\sigma(I) = 0$, the reach-weighted counterfactual values satisfy
$v_i((\tau, \sigma_{-i}), I) - v_i(\sigma, I) = 0$; in particular for $\tau$ the strategy of $i$ in
$\sigma^{I \to a}$.

Source: derived here. -/
theorem counterfactualValue_update_sub_eq_zero (t : ExtensiveFormGame ι I A) (i : ι)
    (σ : ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) (h : I i)
    (h0 : t.counterfactualReach i σ h = 0) :
    t.counterfactualValue i (Function.update σ i τ) h - t.counterfactualValue i σ h = 0 := by
  rw [(t.counterfactualValue_eq_mul i σ h).1 h0, (t.counterfactualValue_eq_mul i _ h).1
    (by rw [counterfactualReach_update_self]; exact h0), sub_zero]

/-- **The rounds of zero counterfactual reach contribute nothing to the cumulative counterfactual
regret.** In a finite extensive-form game with finite action sets, let $\sigma^1, \dots, \sigma^T$
be behavior profiles, $i$ a player, $I$ an information set of $i$ and $a$ an action at $I$. Then
$C_i^T(I, a)$ is the sum of $v_i(\sigma^{t, I \to a}, I) - v_i(\sigma^t, I)$ over the rounds $t$
with $\pi_{-i}^{\sigma^t}(I) \ne 0$.

Source: M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
incomplete information*, Advances in Neural Information Processing Systems 20 (2007), in
substance. -/
theorem cumulativeCounterfactualRegret_eq_sum_filter (t : ExtensiveFormGame ι I A) (i : ι)
    {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j) (h : I i) (a : A i h) :
    t.cumulativeCounterfactualRegret i σs h a =
      ∑ s ∈ univ.filter (fun s ↦ t.counterfactualReach i (σs s) h ≠ 0),
        (t.counterfactualValue i (Function.update (σs s) i (Function.update (σs s i) h
          (PMF.pure a))) h - t.counterfactualValue i (σs s) h) := by
  rw [cumulativeCounterfactualRegret]
  refine (sum_filter_of_ne fun s _ hs ↦ ?_).symm
  intro h0
  exact hs (t.counterfactualValue_update_sub_eq_zero i (σs s) _ h h0)

end ExtensiveFormGame

end MathlibExt.GameTheory
