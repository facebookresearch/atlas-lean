/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CoordinationEquilibriumCount
public import MathlibExt.GameTheory.DominantStrategy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Push

/-!
# One period of memory is not enough

Each player knows only its own payoffs and sees the last pair of actions. Can both, each with a
fixed rule, always find a pure Nash equilibrium when there is one? No: every pair of rules is
defeated by one of five games with two players and two actions. If such a game has a pure
equilibrium and its players take turns, each switching on its turn if and only if its other action
pays strictly more, they reach one after at most three switches.

**Setting.** Each of two players chooses false or true. A rule gives a player's next action from its
own payoff function and the last profile; it is deterministic and the same at every time. The play
reaches a pure equilibrium when it is constant at one from some time on.

* `IsPureNash`: pure Nash equilibria.
* `Rule`, `play`, `ReachesNash`: uncoupled rules with one period of memory, their play, and the play
  reaching a pure equilibrium.
* `matching`, `ownFirst`, `ownSecond`, `game`: the payoffs of the five games.
* `not_reachesNash`: for every pair of rules there are a game among the five, each with a pure
  equilibrium, and a start from which the play does not reach a pure equilibrium.
* `altStep`, `altPlay`: alternating strict better reply, which also uses the parity of the time.
* `altPlay_spec`: in every game with a pure equilibrium, alternating strict better reply is constant
  at a pure equilibrium from time $4$ on, after at most $3$ switches.

**Reading.** In game $4$, where both players are paid for matching, two rules that copy the other
player's last action never reach a pure equilibrium from the start (false, true); taking turns
is at the pure equilibrium (true, true) at times $1$ and $4$ (tests).

## References

* S. Hart and A. Mas-Colell, *Stochastic uncoupled dynamics and Nash equilibrium*, Games and
  Economic Behavior 57 (2006).
* J. F. Nash, *Non-cooperative games*, Annals of Mathematics 54 (1951).
-/

@[expose] public section

namespace MathlibExt.GameTheory.OnePeriodRecall

/-- **Pure Nash equilibrium of a game with two players and two actions.** For payoffs
$u_1, u_2 : \{\mathrm{false}, \mathrm{true}\}^2 \to \mathbb{R}$ of player $1$ and player $2$, a
profile $a = (a_1, a_2)$ is a pure Nash equilibrium when no player gains by changing only its own
action: $u_1(\lnot a_1, a_2) \le u_1(a)$ and $u_2(a_1, \lnot a_2) \le u_2(a)$.

Source: the equilibrium point of J. F. Nash, *Non-cooperative games*, Annals of Mathematics 54
(1951); written here for two players with two actions each. -/
def IsPureNash (u₁ u₂ : Bool × Bool → ℝ) (a : Bool × Bool) : Prop :=
  DominantStrategy.IsNash (S := fun _ : Fin 2 => Bool)
    ![fun σ => u₁ (σ 0, σ 1), fun σ => u₂ (σ 0, σ 1)] ![a.1, a.2]

-- The two conditions of a pure Nash equilibrium.
private theorem isPureNash_iff {u₁ u₂ : Bool × Bool → ℝ} {a : Bool × Bool} :
    IsPureNash u₁ u₂ a ↔ u₁ (!a.1, a.2) ≤ u₁ a ∧ u₂ (a.1, !a.2) ≤ u₂ a := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 (!a.1), by simpa using h 1 (!a.2)⟩
  · rintro ⟨h1, h2⟩ i t
    fin_cases i
    · rcases Bool.eq_or_eq_not t a.1 with rfl | rfl <;> simp [h1]
    · rcases Bool.eq_or_eq_not t a.2 with rfl | rfl <;> simp [h2]

/-- **Uncoupled rule with one period of memory.** A map that gives a player's next action from its
own payoff function $\{\mathrm{false}, \mathrm{true}\}^2 \to \mathbb{R}$ and the last profile of
actions. Such a rule is deterministic, the same at every time, and sees neither the other player's
payoffs nor earlier profiles.

Source: the uncoupled dynamics with one period of recall of S. Hart and A. Mas-Colell, *Stochastic
uncoupled dynamics and Nash equilibrium*, Games and Economic Behavior 57 (2006); written here as a
deterministic rule for games with two players and two actions. -/
abbrev Rule := (Bool × Bool → ℝ) → Bool × Bool → Bool

/-- **Play of two uncoupled rules.** For rules $F_1, F_2$, payoffs $u_1, u_2$ and a start $a_0$:
$a_0$ at time $0$, and at time $t + 1$ the profile $(F_1(u_1, a_t), F_2(u_2, a_t))$, where $a_t$ is
the profile at time $t$.

Source: introduced here as notation. -/
def play (F₁ F₂ : Rule) (u₁ u₂ : Bool × Bool → ℝ) (a₀ : Bool × Bool) : ℕ → Bool × Bool
  | 0 => a₀
  | t + 1 => (F₁ u₁ (play F₁ F₂ u₁ u₂ a₀ t), F₂ u₂ (play F₁ F₂ u₁ u₂ a₀ t))

/-- **The play reaches a pure equilibrium.** For rules $F_1, F_2$, payoffs $u_1, u_2$ and a start
$a_0$: from some time on the play is constant at a pure Nash equilibrium of the game.

Source: the convergence to pure equilibria of S. Hart and A. Mas-Colell, *Stochastic uncoupled
dynamics and Nash equilibrium*, Games and Economic Behavior 57 (2006); written here as constancy of
a deterministic play from some time on. -/
def ReachesNash (F₁ F₂ : Rule) (u₁ u₂ : Bool × Bool → ℝ) (a₀ : Bool × Bool) : Prop :=
  ∃ T b, IsPureNash u₁ u₂ b ∧ ∀ t, T ≤ t → play F₁ F₂ u₁ u₂ a₀ t = b

/-- **Payoff for matching the other player.** The payoff $1$ when both actions are equal and $0$
otherwise.

Source: the coordination game on a set of actions of Y. Shoham and K. Leyton-Brown, *Multiagent
Systems*, Revision 1.1 (2010), Section 4.2.4, here with two actions. -/
noncomputable abbrev matching (a : Bool × Bool) : ℝ := IdentityCoordination.payoff a.1 a.2

/-- **Payoff of player $1$ for one action.** For an action $x$, the payoff $1$ when player $1$ plays
$x$ and $0$ otherwise, whatever player $2$ does.

Source: introduced here as notation. -/
noncomputable def ownFirst (x : Bool) (a : Bool × Bool) : ℝ := if a.1 = x then 1 else 0

/-- **Payoff of player $2$ for one action.** For an action $x$, the payoff $1$ when player $2$ plays
$x$ and $0$ otherwise, whatever player $1$ does.

Source: introduced here as notation. -/
noncomputable def ownSecond (x : Bool) (a : Bool × Bool) : ℝ := if a.2 = x then 1 else 0

/-- **Five games with two players and two actions.** Game $0$: player $1$ is paid for matching and
player $2$ for playing false; game $1$: player $1$ for matching and player $2$ for playing true;
game $2$: player $1$ for playing false and player $2$ for matching; game $3$: player $1$ for playing
true and player $2$ for matching; game $4$: both players for matching.

Source: introduced here as notation. -/
noncomputable def game : Fin 5 → (Bool × Bool → ℝ) × (Bool × Bool → ℝ)
  | 0 => (matching, ownSecond false)
  | 1 => (matching, ownSecond true)
  | 2 => (ownFirst false, matching)
  | 3 => (ownFirst true, matching)
  | 4 => (matching, matching)

/-! ### Plays that come back -/

-- A play that comes back to its start after `k` rounds repeats with period `k`.
private theorem play_add_period {F₁ F₂ : Rule} {u₁ u₂ : Bool × Bool → ℝ} {a₀ : Bool × Bool}
    {k : ℕ} (hk : play F₁ F₂ u₁ u₂ a₀ k = a₀) :
    ∀ t, play F₁ F₂ u₁ u₂ a₀ (t + k) = play F₁ F₂ u₁ u₂ a₀ t
  | 0 => by rw [zero_add]; exact hk
  | t + 1 => by
    rw [show t + 1 + k = (t + k) + 1 by omega, play, play, play_add_period hk t]

-- A play that comes back to its start and reaches a pure equilibrium starts at a fixed point that
-- is a pure equilibrium.
private theorem fixed_of_return {F₁ F₂ : Rule} {u₁ u₂ : Bool × Bool → ℝ} {a₀ : Bool × Bool}
    (h : ReachesNash F₁ F₂ u₁ u₂ a₀) {k : ℕ} (hk0 : 0 < k) (hk : play F₁ F₂ u₁ u₂ a₀ k = a₀) :
    play F₁ F₂ u₁ u₂ a₀ 1 = a₀ ∧ IsPureNash u₁ u₂ a₀ := by
  obtain ⟨T, b, hb, hc⟩ := h
  have hmul : ∀ m, play F₁ F₂ u₁ u₂ a₀ (m * k) = a₀ ∧
      play F₁ F₂ u₁ u₂ a₀ (m * k + 1) = play F₁ F₂ u₁ u₂ a₀ 1 := by
    intro m
    induction m with
    | zero => simp [play]
    | succ m ih =>
      rw [show (m + 1) * k = m * k + k by ring, play_add_period hk,
        show m * k + k + 1 = (m * k + 1) + k by ring, play_add_period hk]
      exact ih
  have hT : T ≤ T * k := Nat.le_mul_of_pos_right T hk0
  obtain ⟨h1, h2⟩ := hmul T
  have e1 := hc (T * k) hT
  have e2 := hc (T * k + 1) (by omega)
  rw [h1] at e1
  rw [h2] at e2
  subst e1
  exact ⟨e2, hb⟩

-- A play that reaches the only pure equilibrium `b₀` of a game makes `b₀` a fixed point.
private theorem fixed_of_unique {F₁ F₂ : Rule} {u₁ u₂ : Bool × Bool → ℝ} {a₀ b₀ : Bool × Bool}
    (h : ReachesNash F₁ F₂ u₁ u₂ a₀) (hu : ∀ b, IsPureNash u₁ u₂ b → b = b₀) :
    F₁ u₁ b₀ = b₀.1 ∧ F₂ u₂ b₀ = b₀.2 := by
  obtain ⟨T, b, hb, hc⟩ := h
  have hb0 := hu b hb
  subst hb0
  have e1 := hc T le_rfl
  have e2 := hc (T + 1) (by omega)
  rw [play, e1] at e2
  exact ⟨congrArg Prod.fst e2, congrArg Prod.snd e2⟩

/-! ### The five games -/

-- Each of the five games, unfolded.
private theorem game_eq_0 : game 0 = (matching, ownSecond false) := rfl
private theorem game_eq_1 : game 1 = (matching, ownSecond true) := rfl
private theorem game_eq_2 : game 2 = (ownFirst false, matching) := rfl
private theorem game_eq_3 : game 3 = (ownFirst true, matching) := rfl
private theorem game_eq_4 : game 4 = (matching, matching) := rfl

/-- **For every pair of uncoupled rules with one period of memory there are a game among five fixed
games
with two players and two actions, each with a pure Nash equilibrium, and a start from which the play
does not reach a pure Nash equilibrium.** Let $F_1, F_2$ be deterministic rules, the same at every
time, each giving a player's next action from its own payoffs and the last profile. Then:

1. each of the five games (player $1$ paid for matching, player $2$ for playing false; the same with
   true; player $1$ for playing false, player $2$ for matching; the same with true; both paid for
   matching) has a pure Nash equilibrium;
2. in one of these five games, from some start, the play of $F_1$ and $F_2$ is not constant at a
   pure Nash equilibrium from any time on.

Source: in substance, that no uncoupled dynamics with one period of recall guarantee convergence to
pure Nash equilibria in all games that have one is in S. Hart and A. Mas-Colell, *Stochastic
uncoupled dynamics and Nash equilibrium*, Games and Economic Behavior 57 (2006). Derived here: the
five games, with the proof. -/
theorem not_reachesNash (F₁ F₂ : Rule) :
    (∀ k, ∃ b, IsPureNash (game k).1 (game k).2 b) ∧
    ∃ k a₀, ¬ ReachesNash F₁ F₂ (game k).1 (game k).2 a₀ := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact ⟨(false, false), by
        norm_num [isPureNash_iff, game, matching, IdentityCoordination.payoff, ownSecond]⟩
    · exact ⟨(true, true), by
        norm_num [isPureNash_iff, game, matching, IdentityCoordination.payoff, ownSecond]⟩
    · exact ⟨(false, false), by
        norm_num [isPureNash_iff, game, matching, IdentityCoordination.payoff, ownFirst]⟩
    · exact ⟨(true, true), by
        norm_num [isPureNash_iff, game, matching, IdentityCoordination.payoff, ownFirst]⟩
    · exact ⟨(true, true), by
        norm_num [isPureNash_iff, game, matching, IdentityCoordination.payoff]⟩
  by_contra hall
  push Not at hall
  have h0 := fun a₀ => hall 0 a₀
  have h1 := fun a₀ => hall 1 a₀
  have h2 := fun a₀ => hall 2 a₀
  have h3 := fun a₀ => hall 3 a₀
  have h4 := hall 4 (false, true)
  rw [game_eq_0] at h0
  rw [game_eq_1] at h1
  rw [game_eq_2] at h2
  rw [game_eq_3] at h3
  rw [game_eq_4] at h4
  simp only at h0 h1 h2 h3 h4
  -- the only pure equilibria of games `0` to `3`
  have u0 : ∀ b, IsPureNash matching (ownSecond false) b → b = (false, false) := by
    rintro ⟨_ | _, _ | _⟩ hb <;> first | rfl |
      norm_num [isPureNash_iff, matching, IdentityCoordination.payoff, ownSecond] at hb
  have u1 : ∀ b, IsPureNash matching (ownSecond true) b → b = (true, true) := by
    rintro ⟨_ | _, _ | _⟩ hb <;> first | rfl |
      norm_num [isPureNash_iff, matching, IdentityCoordination.payoff, ownSecond] at hb
  have u2 : ∀ b, IsPureNash (ownFirst false) matching b → b = (false, false) := by
    rintro ⟨_ | _, _ | _⟩ hb <;> first | rfl |
      norm_num [isPureNash_iff, matching, IdentityCoordination.payoff, ownFirst] at hb
  have u3 : ∀ b, IsPureNash (ownFirst true) matching b → b = (true, true) := by
    rintro ⟨_ | _, _ | _⟩ hb <;> first | rfl |
      norm_num [isPureNash_iff, matching, IdentityCoordination.payoff, ownFirst] at hb
  have f00 : F₁ matching (false, false) = false := (fixed_of_unique (h0 (false, false)) u0).1
  have f11 : F₁ matching (true, true) = true := (fixed_of_unique (h1 (true, true)) u1).1
  have g00 : F₂ matching (false, false) = false := (fixed_of_unique (h2 (false, false)) u2).2
  have g11 : F₂ matching (true, true) = true := (fixed_of_unique (h3 (true, true)) u3).2
  -- player 1 with `matching` copies player 2
  have f10 : F₁ matching (true, false) = false := by
    by_contra hne
    rw [Bool.not_eq_false] at hne
    cases hz : F₂ (ownSecond false) (true, false)
    · have := (fixed_of_return (h0 (true, false)) (k := 1) one_pos
        (by simp [play, hne, hz])).2
      exact absurd (u0 _ this) (by decide)
    · cases hz' : F₂ (ownSecond false) (true, true)
      · have := (fixed_of_return (h0 (true, false)) (k := 2) two_pos
          (by simp [play, hne, hz, hz', f11])).1
        simp [play, hne, hz] at this
      · have := (fixed_of_return (h0 (true, true)) (k := 1) one_pos
          (by simp [play, hz', f11])).2
        exact absurd (u0 _ this) (by decide)
  have f01 : F₁ matching (false, true) = true := by
    by_contra hne
    rw [Bool.not_eq_true] at hne
    cases ho : F₂ (ownSecond true) (false, true)
    · cases ho' : F₂ (ownSecond true) (false, false)
      · have := (fixed_of_return (h1 (false, false)) (k := 1) one_pos
          (by simp [play, ho', f00])).2
        exact absurd (u1 _ this) (by decide)
      · have := (fixed_of_return (h1 (false, true)) (k := 2) two_pos
          (by simp [play, hne, ho, ho', f00])).1
        simp [play, hne, ho] at this
    · have := (fixed_of_return (h1 (false, true)) (k := 1) one_pos
        (by simp [play, hne, ho])).2
      exact absurd (u1 _ this) (by decide)
  -- player 2 with `matching` copies player 1
  have g01 : F₂ matching (false, true) = false := by
    by_contra hne
    rw [Bool.not_eq_false] at hne
    cases hz : F₁ (ownFirst false) (false, true)
    · have := (fixed_of_return (h2 (false, true)) (k := 1) one_pos
        (by simp [play, hne, hz])).2
      exact absurd (u2 _ this) (by decide)
    · cases hz' : F₁ (ownFirst false) (true, true)
      · have := (fixed_of_return (h2 (false, true)) (k := 2) two_pos
          (by simp [play, hne, hz, hz', g11])).1
        simp [play, hne, hz] at this
      · have := (fixed_of_return (h2 (true, true)) (k := 1) one_pos
          (by simp [play, hz', g11])).2
        exact absurd (u2 _ this) (by decide)
  have g10 : F₂ matching (true, false) = true := by
    by_contra hne
    rw [Bool.not_eq_true] at hne
    cases ho : F₁ (ownFirst true) (true, false)
    · cases ho' : F₁ (ownFirst true) (false, false)
      · have := (fixed_of_return (h3 (false, false)) (k := 1) one_pos
          (by simp [play, ho', g00])).2
        exact absurd (u3 _ this) (by decide)
      · have := (fixed_of_return (h3 (true, false)) (k := 2) two_pos
          (by simp [play, hne, ho, ho', g00])).1
        simp [play, hne, ho] at this
    · have := (fixed_of_return (h3 (true, false)) (k := 1) one_pos
        (by simp [play, hne, ho])).2
      exact absurd (u3 _ this) (by decide)
  -- in the coordination game the two copiers alternate for ever
  have := (fixed_of_return h4 (k := 2) two_pos (by simp [play, f01, g01, f10, g10])).1
  simp [play, f01, g01] at this

/-- **One turn of alternating strict better reply.** For payoffs $u_1, u_2$, a time $t$ and a
profile $a$: at even times player $1$ switches its action if the other action gives it strictly more
against $a$, and otherwise keeps it; at odd times player $2$ does the same. This step uses the
parity of the time, so it is not an uncoupled rule with one period of memory in the sense above.

Source: introduced here as notation. -/
noncomputable def altStep (u₁ u₂ : Bool × Bool → ℝ) (t : ℕ) (a : Bool × Bool) : Bool × Bool :=
  if t % 2 = 0 then (if u₁ a < u₁ (!a.1, a.2) then (!a.1, a.2) else a)
  else (if u₂ a < u₂ (a.1, !a.2) then (a.1, !a.2) else a)

/-- **Play of alternating strict better reply.** For payoffs $u_1, u_2$ and a start $a_0$: $a_0$ at
time $0$, and at time $t + 1$ the result of the turn at time $t$ from the profile at time $t$.

Source: introduced here as notation. -/
noncomputable def altPlay (u₁ u₂ : Bool × Bool → ℝ) (a₀ : Bool × Bool) : ℕ → Bool × Bool
  | 0 => a₀
  | t + 1 => altStep u₁ u₂ t (altPlay u₁ u₂ a₀ t)

/-! ### Taking turns -/

-- The alternating dynamics read off which player wants to switch at which profile.
private def absStep (B₁ B₂ : Bool × Bool → Bool) (t : ℕ) (a : Bool × Bool) : Bool × Bool :=
  if t % 2 = 0 then (if B₁ a then (!a.1, a.2) else a) else (if B₂ a then (a.1, !a.2) else a)

-- Its play.
private def absPlay (B₁ B₂ : Bool × Bool → Bool) (a₀ : Bool × Bool) : ℕ → Bool × Bool
  | 0 => a₀
  | t + 1 => absStep B₁ B₂ t (absPlay B₁ B₂ a₀ t)

-- A map on the profiles given by its values at the profiles.
private def ofValues (p q r s : Bool) : Bool × Bool → Bool
  | (false, false) => p
  | (false, true) => q
  | (true, false) => r
  | (true, true) => s

private theorem eq_ofValues (B : Bool × Bool → Bool) :
    B = ofValues (B (false, false)) (B (false, true)) (B (true, false)) (B (true, true)) := by
  funext a
  rcases a with ⟨_ | _, _ | _⟩ <;> rfl

-- The finite check: with a profile where nobody wants to switch, the play has reached such a
-- profile after `4` turns, with at most `3` switches.
private theorem abs_spec : ∀ p q r s p' q' r' s' : Bool, ∀ a₀ : Bool × Bool,
    ¬ (p = true ∧ r = true) → ¬ (q = true ∧ s = true) →
    ¬ (p' = true ∧ q' = true) → ¬ (r' = true ∧ s' = true) →
    (∃ b, ofValues p q r s b = false ∧ ofValues p' q' r' s' b = false) →
    ofValues p q r s (absPlay (ofValues p q r s) (ofValues p' q' r' s') a₀ 4) = false ∧
    ofValues p' q' r' s' (absPlay (ofValues p q r s) (ofValues p' q' r' s') a₀ 4) = false ∧
    ((Finset.range 4).filter fun t =>
      absPlay (ofValues p q r s) (ofValues p' q' r' s') a₀ (t + 1) ≠
        absPlay (ofValues p q r s) (ofValues p' q' r' s') a₀ t).card ≤ 3 := by
  decide

/-- **In every game with two players and two actions that has a pure Nash equilibrium, alternating
strict better reply is constant from time $4$ on at a pure Nash equilibrium, from every start, after
at most $3$ switches.** Let $u_1, u_2 : \{\mathrm{false}, \mathrm{true}\}^2 \to \mathbb{R}$ be
payoffs such that the game has a pure Nash equilibrium, and let the players take turns, player $1$
at even times and player $2$ at odd times, each, on its turn, switching its action if and only if
the other action gives it strictly more. Then from every start $a_0$:

1. the profile at time $4$ is a pure Nash equilibrium;
2. the profile at every time $t \ge 4$ equals the profile at time $4$;
3. among the times $t < 4$, at most $3$ change the profile.

Source: derived here. -/
theorem altPlay_spec (u₁ u₂ : Bool × Bool → ℝ) (h : ∃ b, IsPureNash u₁ u₂ b)
    (a₀ : Bool × Bool) :
    IsPureNash u₁ u₂ (altPlay u₁ u₂ a₀ 4) ∧
    (∀ t, 4 ≤ t → altPlay u₁ u₂ a₀ t = altPlay u₁ u₂ a₀ 4) ∧
    ((Finset.range 4).filter fun t => altPlay u₁ u₂ a₀ (t + 1) ≠ altPlay u₁ u₂ a₀ t).card ≤ 3 := by
  set B₁ : Bool × Bool → Bool := fun a => decide (u₁ a < u₁ (!a.1, a.2)) with hB₁
  set B₂ : Bool × Bool → Bool := fun a => decide (u₂ a < u₂ (a.1, !a.2)) with hB₂
  have hplay : ∀ t, altPlay u₁ u₂ a₀ t = absPlay B₁ B₂ a₀ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [altPlay, absPlay, ih]
      simp only [altStep, absStep, hB₁, hB₂, decide_eq_true_eq]
  have hnash : ∀ a, IsPureNash u₁ u₂ a ↔ B₁ a = false ∧ B₂ a = false := by
    intro a
    simp only [isPureNash_iff, hB₁, hB₂, decide_eq_false_iff_not, not_lt]
  have hstay : ∀ a, B₁ a = false → B₂ a = false → ∀ t, absStep B₁ B₂ t a = a := by
    intro a h1 h2 t
    simp only [absStep, h1, h2, Bool.false_eq_true, ↓reduceIte, ite_self]
  have h1 : ¬ (B₁ (false, false) = true ∧ B₁ (true, false) = true) := by
    simp only [hB₁, decide_eq_true_eq, Bool.not_false, Bool.not_true]
    intro h
    exact absurd (h.1.trans h.2) (lt_irrefl _)
  have h2 : ¬ (B₁ (false, true) = true ∧ B₁ (true, true) = true) := by
    simp only [hB₁, decide_eq_true_eq, Bool.not_false, Bool.not_true]
    intro h
    exact absurd (h.1.trans h.2) (lt_irrefl _)
  have h3 : ¬ (B₂ (false, false) = true ∧ B₂ (false, true) = true) := by
    simp only [hB₂, decide_eq_true_eq, Bool.not_false, Bool.not_true]
    intro h
    exact absurd (h.1.trans h.2) (lt_irrefl _)
  have h4 : ¬ (B₂ (true, false) = true ∧ B₂ (true, true) = true) := by
    simp only [hB₂, decide_eq_true_eq, Bool.not_false, Bool.not_true]
    intro h
    exact absurd (h.1.trans h.2) (lt_irrefl _)
  obtain ⟨b, hb⟩ := h
  have hb' := (hnash b).1 hb
  have key := abs_spec (B₁ (false, false)) (B₁ (false, true)) (B₁ (true, false)) (B₁ (true, true))
    (B₂ (false, false)) (B₂ (false, true)) (B₂ (true, false)) (B₂ (true, true)) a₀ h1 h2 h3 h4
    ⟨b, by rw [← eq_ofValues, ← eq_ofValues]; exact hb'⟩
  rw [← eq_ofValues, ← eq_ofValues] at key
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨?_, fun t ht => ?_, ?_⟩
  · rw [hnash, hplay]
    exact ⟨k1, k2⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [hplay, hplay]
    induction n with
    | zero => rfl
    | succ n ih =>
      change absPlay B₁ B₂ a₀ (4 + n + 1) = _
      rw [absPlay, ih (by omega)]
      exact hstay _ k1 k2 _
  · simp only [hplay]
    exact k3

end MathlibExt.GameTheory.OnePeriodRecall
