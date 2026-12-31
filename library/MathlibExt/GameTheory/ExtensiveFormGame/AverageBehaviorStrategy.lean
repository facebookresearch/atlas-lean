/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.CounterfactualReach
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# The realization-weighted average behavior strategy

Fix a finite extensive-form game, a player $i$ and behavior profiles $\sigma^1, \dots, \sigma^T$
played in $T$ rounds. Which single behavior strategy of $i$ summarizes the play of the rounds? At
each information set $I$ of $i$, the realization-weighted average mixes the distributions
$\sigma_i^t(I)$ with weights the own reach probabilities $\pi_i^{\sigma^t}(I)$ of $I$.

* `averageBehaviorStrategy`: for a fallback behavior strategy $\nu$ of $i$, the behavior strategy
  $\bar\sigma_i^T$ that plays, at an information set $I$ with
  $\sum_{t=1}^T \pi_i^{\sigma^t}(I) > 0$, the mixture of the $\sigma_i^t(I)$ with weights
  proportional to $\pi_i^{\sigma^t}(I)$, and $\nu(I)$ otherwise.
* `averageBehaviorStrategy_apply`, `averageBehaviorStrategy_of_sum_eq_zero`: with
  $w_t = \pi_i^{\sigma^t}(I)$, if $\sum_t w_t > 0$ then
  $\bar\sigma_i^T(I)(a) = \sum_t w_t\, \sigma_i^t(I)(a) / \sum_t w_t$ for every action $a$, and
  otherwise $\bar\sigma_i^T(I) = \nu(I)$.
* `infoSetOwnReach_ne_top`: the own reach of an information set is finite.

**Reading.** Weighting by the own reach makes the average a mixture of the rounds as seen by the
player: a round in which $i$ plays so as not to reach $I$ does not count at $I$.

## Conventions

The rounds are indexed by `Fin T`; for $T = 0$ the average is the fallback $\nu$. The definition
does not need perfect recall; under perfect recall and nonempty action sets the own reach is the
common own reach of the histories of $I$.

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

/-- **The own reach of an information set is finite.** In a finite extensive-form game, for a
player $i$, a behavior profile $\sigma$ and an information set $I$ of $i$, the own reach
$\pi_i^\sigma(I)$, a product of probabilities, is not $\infty$.

Source: derived here, from the fact that a finite product of finite numbers is finite
(ENNReal.prod_ne_top). -/
theorem infoSetOwnReach_ne_top (t : ExtensiveFormGame ι I A) (i : ι)
    (σ : ∀ j, BehaviorStrategy A j) (h : I i) : t.infoSetOwnReach i σ h ≠ ⊤ := by
  rw [infoSetOwnReach, ownReach, ← Fin.prod_univ_fun_getElem]
  exact ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _

/-- **The realization-weighted average behavior strategy.** In a finite extensive-form game, let
$\sigma^1, \dots, \sigma^T$ be behavior profiles, $i$ a player and $\nu$ a behavior strategy of $i$.
At an information set $I$ of $i$, let $w_t = \pi_i^{\sigma^t}(I)$ be the own reach of $I$ under
$\sigma^t$. If $\sum_{t=1}^T w_t > 0$, the behavior strategy $\bar\sigma_i^T$ plays at $I$ the
mixture of the distributions $\sigma_i^t(I)$ with weights $w_t / \sum_{s=1}^T w_s$, so that

$$
\bar\sigma_i^T(I)(a) = \frac{\sum_{t=1}^T w_t\, \sigma_i^t(I)(a)}{\sum_{t=1}^T w_t};
$$

otherwise it plays the fallback distribution $\nu(I)$, in particular for $T = 0$.

Source: M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
incomplete information*, Advances in Neural Information Processing Systems 20 (2007), in
substance. -/
noncomputable def averageBehaviorStrategy (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (ν : BehaviorStrategy A i) : BehaviorStrategy A i :=
  fun h ↦ if hw : ∑' s, t.infoSetOwnReach i (σs s) h = 0 then ν h else
    (PMF.normalize (fun s ↦ t.infoSetOwnReach i (σs s) h) hw
      (by
        rw [tsum_fintype]
        exact ENNReal.sum_ne_top.2 fun s _ ↦ t.infoSetOwnReach_ne_top i (σs s) h)).bind
      fun s ↦ σs s i h

/-- **Where the own reach weights sum to zero, the average strategy is the fallback.** In a finite
extensive-form game, let $\sigma^1, \dots, \sigma^T$ be behavior profiles, $i$ a player, $\nu$ a
behavior strategy of $i$ and $I$ an information set of $i$ with
$\sum_{t=1}^T \pi_i^{\sigma^t}(I) = 0$. Then $\bar\sigma_i^T(I) = \nu(I)$.

Source: derived here, from the definition, where the sum over the finitely many rounds is written as
an infinite sum (tsum_fintype). -/
theorem averageBehaviorStrategy_of_sum_eq_zero (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (ν : BehaviorStrategy A i) (h : I i)
    (h0 : ∑ s, t.infoSetOwnReach i (σs s) h = 0) :
    t.averageBehaviorStrategy i σs ν h = ν h := by
  have h0' : ∑' s, t.infoSetOwnReach i (σs s) h = 0 := by rwa [tsum_fintype]
  simp only [averageBehaviorStrategy, h0', dite_true]

/-- **At an information set whose own reach weights have a positive sum, the realization-weighted
average plays each action with the weighted mean of its probabilities in the rounds.** In a finite
extensive-form game, let $\sigma^1, \dots, \sigma^T$ be behavior profiles, $i$ a player, $\nu$ a
behavior strategy of $i$ and $I$ an information set of $i$ with own reach weights
$w_t = \pi_i^{\sigma^t}(I)$ such that $\sum_{t=1}^T w_t > 0$. Then for every action $a$ at $I$,

$$
\bar\sigma_i^T(I)(a) = \frac{\sum_{t=1}^T w_t\, \sigma_i^t(I)(a)}{\sum_{t=1}^T w_t}.
$$

Source: derived here. -/
theorem averageBehaviorStrategy_apply (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (ν : BehaviorStrategy A i) (h : I i) (a : A i h)
    (hpos : 0 < ∑ s, (t.infoSetOwnReach i (σs s) h).toReal) :
    (t.averageBehaviorStrategy i σs ν h a).toReal =
      (∑ s, (t.infoSetOwnReach i (σs s) h).toReal * (σs s i h a).toReal) /
        ∑ s, (t.infoSetOwnReach i (σs s) h).toReal := by
  have hfin : ∀ s, t.infoSetOwnReach i (σs s) h ≠ ⊤ := fun s ↦ t.infoSetOwnReach_ne_top i _ h
  have hsum : ∑ s, (t.infoSetOwnReach i (σs s) h).toReal =
      (∑ s, t.infoSetOwnReach i (σs s) h).toReal :=
    (ENNReal.toReal_sum fun s _ ↦ hfin s).symm
  have hne : ∑' s, t.infoSetOwnReach i (σs s) h ≠ 0 := by
    rw [tsum_fintype]
    intro h0
    rw [hsum, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  simp only [averageBehaviorStrategy, hne, ↓reduceDIte]
  rw [PMF.toReal_bind_apply_of_fintype, hsum, sum_div]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [PMF.normalize_apply, tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv]
  ring

end ExtensiveFormGame

end MathlibExt.GameTheory
