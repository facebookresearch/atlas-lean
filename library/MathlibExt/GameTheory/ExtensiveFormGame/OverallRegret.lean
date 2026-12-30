/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.BehavioralNash
import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import Mathlib.Tactic

/-!
# Average overall regret in extensive-form games

Fix a finite extensive-form game, a player $i$ and behavior profiles
$\sigma^1, \dots, \sigma^T$ played in $T$ rounds. The average overall regret of $i$ is
$$R_i^T = \frac{1}{T} \sup_\tau \sum_{t=1}^T (u_i(\tau, \sigma_{-i}^t) - u_i(\sigma^t)),$$
the supremum running over the behavior strategies $\tau$ of $i$: the improvement per round that
the best fixed behavior strategy would have achieved against the play of the others.

* `deviationGain`, `overallRegret`: the total improvement of a fixed behavior strategy $\tau$ over
  the $T$ rounds, and $R_i^T$ (the number $0$ for $T = 0$).
* `deviationGain_le_mul_overallRegret`: with finite action sets, for every behavior strategy
  $\tau$ the total improvement is at most $T R_i^T$, so the supremum is finite; no perfect recall
  is needed.
* `behaviorDistribution_update_eq_bind`: if player $i$ has perfect recall and finitely many
  information sets and actions, then against any behavior strategies of the others, a behavior
  strategy $\tau$ of $i$ gives the terminal histories the law of the mixture over pure plans that
  draws the action at each information set independently from $\tau$.
* `exists_pure_deviationGain_max`: if player $i$ has perfect recall, finitely many information
  sets and finite nonempty action sets, the supremum is a maximum, attained by a pure plan.
* `overallRegret_const_nonpos_iff`: with finite action sets and $T \ge 1$, the constant play
  $\sigma^t = \beta$ gives every player $R_i^T \le 0$ if and only if $\beta$ is a behavioral Nash
  equilibrium.

**Reading.** Under perfect recall the best fixed behavior strategy can be taken pure, because
the payoff of a behavior strategy against fixed behavior of the others is the mean payoff of
pure plans under its product mixture, and a mean is at most the largest term.

## References

* M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
  incomplete information*, Advances in Neural Information Processing Systems 20 (2007).
* H. W. Kuhn, *Extensive games and the problem of information*, in *Contributions to the Theory
  of Games II*, Annals of Mathematics Studies 28, Princeton University Press (1953).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ExtensiveFormGame

open Finset
open scoped ENNReal

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w} [DecidableEq ι]

/-! ### Behavior strategies against behavior opponents -/

/-- **In a finite extensive-form game in which player $i$ has perfect recall and finitely many
information sets and actions, a behavior strategy $\tau$ of $i$ and its product mixture give the
same law on terminal histories against any behavior strategies of the other players.** For every
behavior profile $\sigma$, the law of play with $\tau$ in place of $\sigma_i$ is the mixture, over
the pure plans $s$ drawn with probability $\prod_h \tau(h)(s(h))$, of the laws of play with $s$
in place of $\sigma_i$.

Source: in substance H. W. Kuhn, *Extensive games and the problem of information*, in
*Contributions to the Theory of Games II*, Annals of Mathematics Studies 28, Princeton University
Press (1953), for the realization equivalence; written here against behavior strategies of the
other players, and the proof is derived here. -/
theorem behaviorDistribution_update_eq_bind {i : ι} [Fintype (I i)] [∀ h, Fintype (A i h)]
    {t : ExtensiveFormGame ι I A} (hr : t.PerfectRecall i) (σ : ∀ j, BehaviorStrategy A j)
    (τ : BehaviorStrategy A i) :
    t.behaviorDistribution (Function.update σ i τ) = (behaviorToMixed τ).bind fun s =>
      t.behaviorDistribution (Function.update σ i fun h => PMF.pure (s h)) := by
  ext l
  have key : ∀ β : BehaviorStrategy A i, t.behaviorDistribution (Function.update σ i β) l =
      t.otherReach i σ l * ownReach β (t.trace i l) := fun β => by
    rw [behaviorDistribution_apply, reach_eq_otherReach_mul_ownReach i, Function.update_self,
      otherReach_congr i (fun j hj => Function.update_of_ne hj _ _)]
  rw [key, PMF.bind_apply, ← seqMass_behaviorToMixed τ (hr.nodup_trace l), seqMass,
    PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [key, ownReach_pure]
  by_cases hs : Consistent s (t.trace i l)
  · rw [Set.indicator_of_mem (show s ∈ {s | Consistent s (t.trace i l)} from hs), ite_eq_left hs]
    ring
  · rw [Set.indicator_of_notMem (show s ∉ {s | Consistent s (t.trace i l)} from hs),
      ite_eq_right hs]
    ring

variable [∀ i h, Fintype (A i h)]

/-! ### Overall regret -/

/-- **Total improvement of a fixed behavior strategy.** For behavior profiles
$\sigma^1, \dots, \sigma^T$ and a behavior strategy $\tau$ of player $i$, the sum
$\sum_{t=1}^T (u_i(\tau, \sigma_{-i}^t) - u_i(\sigma^t))$ of the improvements of the expected
payoff of $i$ when $\tau$ replaces $\sigma_i^t$ in every round.

Source: in substance M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in
games with incomplete information*, Advances in Neural Information Processing Systems 20 (2007). -/
noncomputable def deviationGain (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) : ℝ :=
  ∑ s, (t.expectedPayoff (t.behaviorDistribution (Function.update (σs s) i τ)) i -
    t.expectedPayoff (t.behaviorDistribution (σs s)) i)

/-- **Average overall regret.** For behavior profiles $\sigma^1, \dots, \sigma^T$ and a player $i$,
$R_i^T = \frac{1}{T} \sup_\tau \sum_{t=1}^T (u_i(\tau, \sigma_{-i}^t) - u_i(\sigma^t))$, the
supremum running over the behavior strategies $\tau$ of $i$; it is the number $0$ for $T = 0$.

Source: in substance M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in
games with incomplete information*, Advances in Neural Information Processing Systems 20 (2007),
where the supremum is a maximum. -/
noncomputable def overallRegret (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) : ℝ :=
  (⨆ τ : BehaviorStrategy A i, t.deviationGain i σs τ) / T

omit [DecidableEq ι] in
-- An expected payoff is at most the sum of the absolute payoffs.
private theorem abs_expectedPayoff_le (t : ExtensiveFormGame ι I A) (p : PMF t.Leaf) (i : ι) :
    |t.expectedPayoff p i| ≤ ∑ l, |t.leafPayoff l i| := by
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one l))

-- The gains of all deviations are bounded above.
private theorem bddAbove_deviationGain (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) :
    BddAbove (Set.range (t.deviationGain i σs)) := by
  refine ⟨T * (2 * ∑ l, |t.leafPayoff l i|), ?_⟩
  rintro _ ⟨τ, rfl⟩
  calc t.deviationGain i σs τ ≤ ∑ _s : Fin T, 2 * ∑ l, |t.leafPayoff l i| :=
        Finset.sum_le_sum fun s _ => by
          have h1 := abs_le.1 (abs_expectedPayoff_le t
            (t.behaviorDistribution (Function.update (σs s) i τ)) i)
          have h2 := abs_le.1 (abs_expectedPayoff_le t (t.behaviorDistribution (σs s)) i)
          linarith [h1.2, h2.1]
    _ = _ := by simp

/-- **In a finite extensive-form game with finite action sets, for all behavior profiles
$\sigma^1, \dots, \sigma^T$ and every behavior strategy $\tau$ of player $i$, the total improvement
$\sum_{t=1}^T (u_i(\tau, \sigma_{-i}^t) - u_i(\sigma^t))$ is at most $T R_i^T$.** The improvements
are bounded above, so the supremum in $R_i^T$ is a real number; no perfect recall is needed.

Source: derived here. -/
theorem deviationGain_le_mul_overallRegret (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) :
    t.deviationGain i σs τ ≤ T * t.overallRegret i σs := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [deviationGain]
  · rw [overallRegret, mul_div_cancel₀ _ (by positivity)]
    exact le_ciSup (bddAbove_deviationGain t i σs) τ

/-- **In a finite extensive-form game in which player $i$ has perfect recall, finitely many
information sets and finite nonempty action sets, the supremum in the average overall regret is
attained by a pure plan.** For all behavior profiles $\sigma^1, \dots, \sigma^T$ there is a pure
plan $s$ of $i$ whose total improvement is at least that of every behavior strategy, and $R_i^T$
is the total improvement of $s$ divided by $T$.

Source: derived here, for the regret of M. Zinkevich, M. Johanson, M. Bowling and C. Piccione,
*Regret minimization in games with incomplete information*, Advances in Neural Information
Processing Systems 20 (2007). -/
theorem exists_pure_deviationGain_max {i : ι} [Finite (I i)] [∀ h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} (hr : t.PerfectRecall i) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) :
    ∃ s : PureStrategy A i,
      (∀ τ, t.deviationGain i σs τ ≤ t.deviationGain i σs fun h => PMF.pure (s h)) ∧
        t.overallRegret i σs = t.deviationGain i σs (fun h => PMF.pure (s h)) / T := by
  have := Fintype.ofFinite (I i)
  have := Fintype.ofFinite (PureStrategy A i)
  obtain ⟨s, hs⟩ := Finite.exists_max fun s : PureStrategy A i =>
    t.deviationGain i σs fun h => PMF.pure (s h)
  -- the gain of a behavior strategy is the mean gain of the pure plans of its product mixture
  have hmix : ∀ τ : BehaviorStrategy A i, t.deviationGain i σs τ =
      ∑ s, (behaviorToMixed τ s).toReal * t.deviationGain i σs fun h => PMF.pure (s h) := by
    intro τ
    have hone := Probability.FiniteProbability.sum_toReal_eq_one (behaviorToMixed τ)
    simp only [deviationGain, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hone, one_mul]
    congr 1
    rw [behaviorDistribution_update_eq_bind hr, expectedPayoff]
    simp only [PMF.toReal_bind_apply_of_fintype, Finset.sum_mul, expectedPayoff, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hle : ∀ τ, t.deviationGain i σs τ ≤ t.deviationGain i σs fun h => PMF.pure (s h) := by
    intro τ
    rw [hmix τ]
    have hone := Probability.FiniteProbability.sum_toReal_eq_one (behaviorToMixed τ)
    calc ∑ r, (behaviorToMixed τ r).toReal * t.deviationGain i σs (fun h => PMF.pure (r h))
        ≤ ∑ r, (behaviorToMixed τ r).toReal * t.deviationGain i σs (fun h => PMF.pure (s h)) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hs r) ENNReal.toReal_nonneg
      _ = _ := by rw [← Finset.sum_mul, hone, one_mul]
  refine ⟨s, hle, ?_⟩
  rw [overallRegret]
  congr 1
  have : Nonempty (BehaviorStrategy A i) := ⟨fun h => PMF.pure (s h)⟩
  exact le_antisymm (ciSup_le hle) (le_ciSup (bddAbove_deviationGain t i σs) _)

/-- **In a finite extensive-form game with finite action sets and $T \ge 1$ rounds of the same
behavior profile $\beta$, every player has average overall regret at most $0$ if and only if
$\beta$ is a behavioral Nash equilibrium.** No perfect recall is needed.

Source: derived here. -/
theorem overallRegret_const_nonpos_iff (t : ExtensiveFormGame ι I A) {T : ℕ} (hT : 0 < T)
    (β : ∀ j, BehaviorStrategy A j) :
    (∀ i, t.overallRegret i (fun _ : Fin T => β) ≤ 0) ↔ t.IsBehavioralNash β := by
  have hgain : ∀ i (τ : BehaviorStrategy A i), t.deviationGain i (fun _ : Fin T => β) τ =
      T * (t.expectedPayoff (t.behaviorDistribution (Function.update β i τ)) i -
        t.expectedPayoff (t.behaviorDistribution β) i) := fun i τ => by
    simp [deviationGain, mul_sub]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  constructor
  · intro h i δ
    have h1 := deviationGain_le_mul_overallRegret t i (fun _ : Fin T => β) δ
    rw [hgain] at h1
    have h2 := mul_nonpos_of_nonneg_of_nonpos hTpos.le (h i)
    have : T * (t.expectedPayoff (t.behaviorDistribution (Function.update β i δ)) i -
        t.expectedPayoff (t.behaviorDistribution β) i) ≤ 0 := h1.trans h2
    nlinarith
  · intro h i
    rw [overallRegret]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hTpos.le
    have : Nonempty (BehaviorStrategy A i) := ⟨β i⟩
    refine ciSup_le fun τ => ?_
    rw [hgain]
    exact mul_nonpos_of_nonneg_of_nonpos hTpos.le (sub_nonpos.2 (h i τ))

end MathlibExt.GameTheory.ExtensiveFormGame
