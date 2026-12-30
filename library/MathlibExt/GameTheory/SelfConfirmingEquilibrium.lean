/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormBeliefs
public import MathlibExt.GameTheory.ExtensiveFormGame.BehavioralNash
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# Self-confirming equilibrium in extensive-form games

Players who learn from the play they observe and never experiment learn the other players'
behavior only at the information sets that play reaches. A behavior profile $\sigma$ of a finite
extensive-form game is self-confirming when every player $i$ has beliefs $\beta$ about the others'
behavior that agree with $\sigma$ at every information set of the others reached with positive
probability under $\sigma$, and $\sigma_i$ is a best response to $\beta$. Beliefs at unreached
information sets may be wrong, and different players may hold different such beliefs.

* `IsReached`: an information set of a player is reached under $\sigma$ when one of its
  histories is passed with positive probability.
* `IsSelfConfirming`: in a finite extensive-form game, $\sigma$ is self-confirming as above.
* `IsBehavioralNash.isSelfConfirming`: in a finite extensive-form game, every behavioral Nash
  equilibrium is self-confirming.
* `Horse.horse`, `Horse.expectedPayoff_horse`: a three-player game in which player $0$ chooses
  across ($A$) or down ($D$), after $A$ player $1$ chooses across ($a$, ending the game with payoff
  $1$ to each) or down ($d$), and player $2$, without seeing which of $D$ or $Ad$ happened, chooses
  left ($L$) or right ($R$). Player $0$ earns $3$ after $(D, L)$ and $0$ after $(D, R)$; player $1$
  earns $0$ after $(A, d, L)$ and $3$ after $(A, d, R)$.
* `Horse.not_isReached_acrossProfile`, `Horse.isSelfConfirming_acrossProfile`,
  `Horse.not_isBehavioralNash_acrossProfile`: the profile $(A, a, R)$ never reaches player $2$,
  is self-confirming (player $0$ believes $R$ and player $1$ believes $L$), and is not a
  behavioral Nash equilibrium.
* `Horse.not_isBehavioralNash_of_across`: no behavioral Nash equilibrium plays $A$ and $a$ with
  probability $1$; it would need player $2$ to play $L$ with probability at most $1/3$ to keep
  player $0$ across, and at least $2/3$ to keep player $1$ across.

**Reading.** Learning from observed play alone can stop at an outcome that no Nash equilibrium
gives: each of the first two players is deterred by a different belief about the same unreached
information set.

## References

* D. Fudenberg and D. K. Levine, *Self-confirming equilibrium*, Econometrica 61 (1993).
* D. Fudenberg and D. M. Kreps, *Learning in extensive-form games I. Self-confirming
  equilibria*, Games and Economic Behavior 8 (1995), for the horse-shaped example.
* R. Selten, *Reexamination of the perfectness concept for equilibrium points in extensive games*,
  International Journal of Game Theory 4 (1975), for the shape of the game.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ExtensiveFormGame

open Finset

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-- **Reached information set.** The information set $h$ of player $j$ is reached under the behavior
profile $\sigma$ when some history of $h$ is passed with positive probability.

Source: in substance D. Fudenberg and D. K. Levine, *Self-confirming equilibrium*, Econometrica 61
(1993). -/
def IsReached (t : ExtensiveFormGame ι I A) (σ : ∀ i, BehaviorStrategy A i) (j : ι) (h : I j) :
    Prop :=
  ∃ o, t.InCell ⟨j, h⟩ o ∧ 0 < t.occurrenceReach σ o

variable [DecidableEq ι] [∀ i h, Fintype (A i h)]

/-- **Self-confirming equilibrium.** In a finite extensive-form game, a behavior profile $\sigma$ is
self-confirming when for every player $i$ there is a profile of beliefs $\beta$ with
$\beta_i = \sigma_i$, with $\beta_j(h) = \sigma_j(h)$ at every information set $h$ of every other
player $j$ reached under $\sigma$, and such that no behavior strategy of $i$ earns $i$ a higher
expected payoff than $\sigma_i$ against $\beta$.

Source: in substance D. Fudenberg and D. K. Levine, *Self-confirming equilibrium*, Econometrica 61
(1993), for unitary beliefs; written here for behavior strategies. -/
def IsSelfConfirming (t : ExtensiveFormGame ι I A) (σ : ∀ i, BehaviorStrategy A i) : Prop :=
  ∀ i, ∃ β : ∀ j, BehaviorStrategy A j, β i = σ i ∧
    (∀ j, j ≠ i → ∀ h : I j, t.IsReached σ j h → β j h = σ j h) ∧
    ∀ δ : BehaviorStrategy A i,
      t.expectedPayoff (t.behaviorDistribution (Function.update β i δ)) i ≤
        t.expectedPayoff (t.behaviorDistribution β) i

/-- **In a finite extensive-form game, every behavioral Nash equilibrium is self-confirming,** with
beliefs equal to the actual behavior.

Source: in substance D. Fudenberg and D. K. Levine, *Self-confirming equilibrium*, Econometrica 61
(1993). -/
theorem IsBehavioralNash.isSelfConfirming {t : ExtensiveFormGame ι I A}
    {σ : ∀ i, BehaviorStrategy A i} (hσ : t.IsBehavioralNash σ) : t.IsSelfConfirming σ :=
  fun i => ⟨σ, rfl, fun _ _ _ _ => rfl, hσ i⟩

omit [DecidableEq ι] in
-- The expected payoff at a terminal node is its payoff.
private theorem expectedPayoff_terminal (σ : ∀ i, BehaviorStrategy A i) (v : ι → ℝ) (j : ι) :
    (terminal v : ExtensiveFormGame ι I A).expectedPayoff
      ((terminal v : ExtensiveFormGame ι I A).behaviorDistribution σ) j = v j := by
  have : Unique (terminal v : ExtensiveFormGame ι I A).Leaf := inferInstanceAs (Unique PUnit)
  unfold expectedPayoff
  rw [Fintype.sum_unique, behaviorDistribution_apply]
  simp [reach, leafPayoff]

omit [DecidableEq ι] in
-- The expected payoff at a decision node averages the expected payoffs of its children.
private theorem expectedPayoff_decision (σ : ∀ i, BehaviorStrategy A i) (i : ι) (h : I i)
    (next : A i h → ExtensiveFormGame ι I A) (j : ι) :
    (decision i h next).expectedPayoff ((decision i h next).behaviorDistribution σ) j =
      ∑ a, (σ i h a).toReal * (next a).expectedPayoff ((next a).behaviorDistribution σ) j := by
  unfold expectedPayoff
  simp only [behaviorDistribution_apply]
  erw [Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  change (σ i h a * reach σ (next a) l).toReal * leafPayoff (next a) l j = _
  rw [ENNReal.toReal_mul]
  ring

/-! ### A horse-shaped game with a self-confirming equilibrium outside the Nash outcomes -/

namespace Horse

/-- **Information sets of the horse-shaped game.** Each of the three players has a single
information set.

Source: in substance D. Fudenberg and D. M. Kreps, *Learning in extensive-form games
I. Self-confirming equilibria*, Games and Economic Behavior 8 (1995). -/
abbrev Info : Fin 3 → Type := fun _ => Unit

/-- **Actions of the horse-shaped game.** Each player chooses between two actions: across or
down for players $0$ and $1$, left or right for player $2$ (true for across and left).

Source: in substance D. Fudenberg and D. M. Kreps, *Learning in extensive-form games
I. Self-confirming equilibria*, Games and Economic Behavior 8 (1995). -/
abbrev Act : (j : Fin 3) → Info j → Type := fun _ _ => Bool

/-- **The move of player $2$.** Player $2$ chooses left, ending with the payoffs $u_L$, or right,
ending with the payoffs $u_R$.

Source: in substance D. Fudenberg and D. M. Kreps, *Learning in extensive-form games
I. Self-confirming equilibria*, Games and Economic Behavior 8 (1995). -/
def lastMove (uL uR : Fin 3 → ℝ) : ExtensiveFormGame (Fin 3) Info Act :=
  .decision 2 () fun left => if left then .terminal uL else .terminal uR

/-- **The game after player $0$ goes across.** Player $1$ goes across, ending with payoff $1$ to
each player, or down, after which player $2$ moves with payoffs $(0, 0, 1)$ after left and
$(0, 3, 0)$ after right.

Source: in substance D. Fudenberg and D. M. Kreps, *Learning in extensive-form games
I. Self-confirming equilibria*, Games and Economic Behavior 8 (1995). -/
def afterAcross : ExtensiveFormGame (Fin 3) Info Act :=
  .decision 1 () fun across => if across then .terminal ![1, 1, 1] else
    lastMove ![0, 0, 1] ![0, 3, 0]

/-- **The horse-shaped game.** Player $0$ goes across, after which the game continues as described,
or down, after which player $2$ moves with payoffs $(3, 0, 1)$ after left and $(0, 0, 0)$ after
right; player $2$ does not observe whether player $0$ or player $1$ went down.

Source: in substance D. Fudenberg and D. M. Kreps, *Learning in extensive-form games
I. Self-confirming equilibria*, Games and Economic Behavior 8 (1995), with payoffs chosen here. -/
def horse : ExtensiveFormGame (Fin 3) Info Act :=
  .decision 0 () fun across => if across then afterAcross else lastMove ![3, 0, 1] ![0, 0, 0]

-- The expected payoffs after the last move.
private theorem expectedPayoff_lastMove (σ : ∀ j, BehaviorStrategy Act j) (uL uR : Fin 3 → ℝ)
    (j : Fin 3) :
    (lastMove uL uR).expectedPayoff ((lastMove uL uR).behaviorDistribution σ) j =
      (σ 2 () true).toReal * uL j + (σ 2 () false).toReal * uR j := by
  rw [lastMove, expectedPayoff_decision, Fintype.sum_bool]
  change (σ 2 () true).toReal * (terminal uL : ExtensiveFormGame (Fin 3) Info Act).expectedPayoff
      ((terminal uL : ExtensiveFormGame (Fin 3) Info Act).behaviorDistribution σ) j +
    (σ 2 () false).toReal * (terminal uR : ExtensiveFormGame (Fin 3) Info Act).expectedPayoff
      ((terminal uR : ExtensiveFormGame (Fin 3) Info Act).behaviorDistribution σ) j = _
  rw [expectedPayoff_terminal, expectedPayoff_terminal]

-- The expected payoffs after the first player goes across.
private theorem expectedPayoff_afterAcross (σ : ∀ j, BehaviorStrategy Act j) (j : Fin 3) :
    afterAcross.expectedPayoff (afterAcross.behaviorDistribution σ) j =
      (σ 1 () true).toReal * (![1, 1, 1] : Fin 3 → ℝ) j +
        (σ 1 () false).toReal * ((σ 2 () true).toReal * (![0, 0, 1] : Fin 3 → ℝ) j +
          (σ 2 () false).toReal * (![0, 3, 0] : Fin 3 → ℝ) j) := by
  rw [afterAcross, expectedPayoff_decision, Fintype.sum_bool]
  change (σ 1 () true).toReal *
      (terminal ![1, 1, 1] : ExtensiveFormGame (Fin 3) Info Act).expectedPayoff
        ((terminal ![1, 1, 1] : ExtensiveFormGame (Fin 3) Info Act).behaviorDistribution σ) j +
    (σ 1 () false).toReal * (lastMove ![0, 0, 1] ![0, 3, 0]).expectedPayoff
      ((lastMove ![0, 0, 1] ![0, 3, 0]).behaviorDistribution σ) j = _
  rw [expectedPayoff_terminal, expectedPayoff_lastMove]

/-- **Expected payoffs in the horse-shaped game.** For every behavior profile, the expected payoff
of each player is the probability of each terminal history, the product of the choice
probabilities along it, times the payoff there, added over the five terminal histories.

Source: derived here. -/
theorem expectedPayoff_horse (σ : ∀ j, BehaviorStrategy Act j) (j : Fin 3) :
    horse.expectedPayoff (horse.behaviorDistribution σ) j =
      (σ 0 () true).toReal * ((σ 1 () true).toReal * (![1, 1, 1] : Fin 3 → ℝ) j +
        (σ 1 () false).toReal * ((σ 2 () true).toReal * (![0, 0, 1] : Fin 3 → ℝ) j +
          (σ 2 () false).toReal * (![0, 3, 0] : Fin 3 → ℝ) j)) +
      (σ 0 () false).toReal * ((σ 2 () true).toReal * (![3, 0, 1] : Fin 3 → ℝ) j +
        (σ 2 () false).toReal * (![0, 0, 0] : Fin 3 → ℝ) j) := by
  rw [horse, expectedPayoff_decision, Fintype.sum_bool]
  change (σ 0 () true).toReal * afterAcross.expectedPayoff (afterAcross.behaviorDistribution σ) j +
    (σ 0 () false).toReal * (lastMove ![3, 0, 1] ![0, 0, 0]).expectedPayoff
      ((lastMove ![3, 0, 1] ![0, 0, 0]).behaviorDistribution σ) j = _
  rw [expectedPayoff_afterAcross, expectedPayoff_lastMove]

-- The two probabilities of a law on two actions add up to one.
private theorem toReal_add_toReal (p : PMF Bool) : (p true).toReal + (p false).toReal = 1 := by
  have := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
  rwa [Fintype.sum_bool] at this

/-- **The profile $(A, a, R)$.** Players $0$ and $1$ go across and player $2$ chooses right.

Source: in substance D. Fudenberg and D. M. Kreps, *Learning in extensive-form games
I. Self-confirming equilibria*, Games and Economic Behavior 8 (1995). -/
noncomputable def acrossProfile : ∀ j, BehaviorStrategy Act j :=
  fun j _ => PMF.pure (decide (j ≠ 2))

-- The probabilities of the profile in which the first two players go across and the last moves
-- right.
private theorem acrossProfile_apply (j : Fin 3) (x : Bool) :
    (acrossProfile j () x).toReal = if x = decide (j ≠ 2) then 1 else 0 := by
  simp only [acrossProfile, PMF.pure_apply]
  split_ifs <;> simp

/-- **In the horse-shaped game, the profile $(A, a, R)$ is not a behavioral Nash equilibrium:**
player $1$ earns $3$ instead of $1$ by going down.

Source: derived here. -/
theorem not_isBehavioralNash_acrossProfile : ¬ horse.IsBehavioralNash acrossProfile := by
  intro h
  have h1 := h 1 (fun _ => PMF.pure false)
  rw [expectedPayoff_horse, expectedPayoff_horse] at h1
  simp (disch := decide) only [Function.update_self, Function.update_of_ne] at h1
  simp [acrossProfile_apply, PMF.pure_apply] at h1

/-- **In the horse-shaped game, the profile $(A, a, R)$ does not reach the information set of
player $2$.**

Source: derived here. -/
theorem not_isReached_acrossProfile : ¬ horse.IsReached acrossProfile 2 () := by
  rintro ⟨o, ho, hpos⟩
  have h0 : acrossProfile 0 () false = 0 := by simp [acrossProfile]
  have h1 : acrossProfile 1 () false = 0 := by simp [acrossProfile]
  rcases o with _ | ⟨_ | _, o'⟩
  · simp [InCell, subtreeAt, rootLabel, horse] at ho
  · have key := occurrenceReach_decision_some acrossProfile 0 ()
      (fun across => if across then afterAcross else lastMove ![3, 0, 1] ![0, 0, 0]) false o'
    rw [h0, zero_mul] at key
    exact absurd key hpos.ne'
  · rcases o' with _ | ⟨_ | _, o''⟩
    · simp [InCell, subtreeAt, rootLabel, horse, afterAcross] at ho
    · have key := occurrenceReach_decision_some acrossProfile 0 ()
        (fun across => if across then afterAcross else lastMove ![3, 0, 1] ![0, 0, 0]) true
        (some ⟨false, o''⟩)
      have key2 := occurrenceReach_decision_some acrossProfile 1 ()
        (fun across => if across then terminal ![1, 1, 1] else lastMove ![0, 0, 1] ![0, 3, 0])
        false o''
      rw [h1, zero_mul] at key2
      have hz : horse.occurrenceReach acrossProfile (some ⟨true, some ⟨false, o''⟩⟩) = 0 :=
        calc _ = acrossProfile 0 () true * (decision 1 () fun across =>
              if across then terminal ![1, 1, 1] else
                lastMove ![0, 0, 1] ![0, 3, 0]).occurrenceReach
              acrossProfile (some ⟨false, o''⟩) := key
          _ = 0 := by rw [key2, mul_zero]
      exact absurd hz hpos.ne'
    · simp [InCell, subtreeAt, rootLabel, horse, afterAcross] at ho

/-- **In the horse-shaped game, the profile $(A, a, R)$ is self-confirming.** Player $0$ believes
that player $2$ chooses right, as it does, and player $1$ believes that player $2$ chooses left,
which play never contradicts since the information set of player $2$ is not reached.

Source: in substance D. Fudenberg and D. M. Kreps, *Learning in extensive-form games
I. Self-confirming equilibria*, Games and Economic Behavior 8 (1995); the proof is derived here. -/
theorem isSelfConfirming_acrossProfile : horse.IsSelfConfirming acrossProfile := by
  intro i
  fin_cases i
  · -- the first player believes the last one moves right, as it does
    refine ⟨acrossProfile, rfl, fun _ _ _ _ => rfl, fun δ => ?_⟩
    rw [expectedPayoff_horse, expectedPayoff_horse]
    simp (disch := decide) only [Function.update_of_ne]
    simp [acrossProfile_apply]
    have hδ : (δ () true).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (δ ()).coe_le_one true)
    linarith
  · -- the second player believes the last one moves left, off the path of play
    refine ⟨Function.update acrossProfile 2 (fun _ => PMF.pure true),
      Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide) _ _, fun j hj h hr => ?_,
      fun δ => ?_⟩
    · by_cases hj2 : j = 2
      · subst hj2; exact absurd hr not_isReached_acrossProfile
      · rw [Function.update_of_ne hj2]
    · rw [expectedPayoff_horse, expectedPayoff_horse]
      simp (disch := decide) only [Function.update_self, Function.update_of_ne]
      simp [acrossProfile_apply, PMF.pure_apply]
      have hδ : (δ () true).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (δ ()).coe_le_one true)
      linarith
  · -- the last player is never reached
    refine ⟨acrossProfile, rfl, fun _ _ _ _ => rfl, fun δ => ?_⟩
    rw [expectedPayoff_horse, expectedPayoff_horse]
    simp (disch := decide) only [Function.update_of_ne]
    simp [acrossProfile_apply]

/-- **In the horse-shaped game, no behavioral Nash equilibrium plays across for players $0$ and $1$
with probability $1$.** If player $2$ chooses left with probability $x$, player $0$ prefers across
only if $3x \le 1$, and player $1$ prefers across only if $3(1 - x) \le 1$.

Source: in substance D. Fudenberg and D. M. Kreps, *Learning in extensive-form games
I. Self-confirming equilibria*, Games and Economic Behavior 8 (1995); the proof is derived here. -/
theorem not_isBehavioralNash_of_across (σ : ∀ j, BehaviorStrategy Act j)
    (h0 : (σ 0 () true).toReal = 1) (h1 : (σ 1 () true).toReal = 1) :
    ¬ horse.IsBehavioralNash σ := by
  intro h
  have e0 := toReal_add_toReal (σ 0 ())
  have e1 := toReal_add_toReal (σ 1 ())
  have e2 := toReal_add_toReal (σ 2 ())
  have d0 := h 0 (fun _ => PMF.pure false)
  have d1 := h 1 (fun _ => PMF.pure false)
  rw [expectedPayoff_horse, expectedPayoff_horse] at d0 d1
  simp (disch := decide) only [Function.update_self, Function.update_of_ne] at d0 d1
  have h0f : (σ 0 () false).toReal = 0 := by linarith
  have h1f : (σ 1 () false).toReal = 0 := by linarith
  simp [PMF.pure_apply, h0, h0f, h1, h1f] at d0 d1
  linarith

end Horse

end MathlibExt.GameTheory.ExtensiveFormGame
