/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.IndirectInvasion
public import MathlibExt.GameTheory.RepeatedPrisonersDilemma
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The prisoner's dilemma played by programs that read each other

Two players, for example two language-model agents whose code is open to each other, each submit
a program; each program reads the other program and returns an action, cooperate or defect, and
the players receive the payoffs of the prisoner's dilemma with real payoffs $T$, $R$, $P$, $S$.
When $S < P \le T$, $P \le R$ and $S \le R$, which pairs of programs are Nash equilibria of the
program game, and which payoffs do they give?

* `payoff`: the payoff of a program against another. The program game is the symmetric two-player
  game of this payoff, and its equilibria are the Nash equilibria of that game.
* `isNash_of_cooperates_with_copies`: in the program game with $S \le R$ and $P \le R$, a program
  that cooperates exactly with its own copies is an equilibrium against itself, with payoff $R$.
* `punishment_le_of_isNash`: in the program game with $P \le T$, if some program defects against
  every program, every equilibrium gives each player at least $P$.
* `eval_eq_of_isNash`: in the program game with $S < P \le T$, if some program defects against every
  program, the two programs of every equilibrium take the same action.
* `isNash_of_always_defects`: in the program game with $S \le P$, a program that defects against
  every program is an equilibrium against itself, with payoff $P$.

**Reading.** In the prisoner's dilemma with $T > R > P > S$ played by programs that read each
other, among which one defects against every program, the outcome of a Nash equilibrium is either
mutual cooperation or mutual defection; both occur when a program that cooperates exactly with its
own copies is also available, since it gets $R$ against itself, while in the game without programs
only mutual defection is a Nash equilibrium. With the payoffs $(5, 3, 1, 0)$ two copies of that
program get $3$ each instead of $1$.

## References

* M. Tennenholtz, *Program equilibrium*, Games and Economic Behavior 49 (2004).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ProgramEquilibrium

open MathlibExt.GameTheory.RepeatedPrisonersDilemma MathlibExt.GameTheory.EvolutionaryGame

variable {Prog : Type*}

/-- **The payoff of a program against another in the prisoner's dilemma played by programs that read
each other.** For an evaluation that returns the action of a program after reading the other one,
the payoff of the program $c$ against $d$ is the stage payoff of the action of $c$ against the
action of $d$.

Source: in substance, the program game of M. Tennenholtz, *Program equilibrium*, Games and Economic
Behavior 49 (2004). Written here for an abstract evaluation. -/
def payoff (g : Payoffs) (eval : Prog → Prog → Bool) (c d : Prog) : ℝ :=
  g.stage (eval c d) (eval d c)

-- The Nash equilibria of a symmetric game, as conditions on the deviations of each player.
private lemma isNash_iff [Nonempty Prog] (E : Prog → Prog → ℝ) (c d : Prog) :
    (symmetricGame E).IsNash ![c, d] ↔ (∀ c', E c' d ≤ E c d) ∧ ∀ d', E d' c ≤ E d c := by
  rw [StrategicGame.isNash_iff_update_le, Fin.forall_fin_two]
  simp [symmetricGame]

/-! ### Documented results -/

/-- **In the prisoner's dilemma with $S \le R$ and $P \le R$ played by programs that read each
other, a program that cooperates exactly with its own copies is a Nash equilibrium against itself
and gets $R$.** Two players each submit a program from a set of programs; each program reads the
other program and returns an action, cooperate (true) or defect (false), and the players receive the
payoffs of the prisoner's dilemma with real payoffs $T$, $R$, $P$, $S$ for the two actions. Let
$S \le R$ and $P \le R$, and let the program $c$ cooperate against $d$ if and only if $d = c$. Then
$(c, c)$ is an equilibrium of the program game, and each player gets $R$.

Source: in substance, M. Tennenholtz, *Program equilibrium*, Games and Economic Behavior 49 (2004).
Written here for an abstract set of programs. -/
theorem isNash_of_cooperates_with_copies [Nonempty Prog] [DecidableEq Prog] (g : Payoffs)
    (hSR : g.sucker ≤ g.reward) (hPR : g.punishment ≤ g.reward) (eval : Prog → Prog → Bool)
    {c : Prog} (hc : ∀ d, eval c d = decide (d = c)) :
    (symmetricGame (payoff g eval)).IsNash (fun _ => c) ∧ payoff g eval c c = g.reward := by
  have hcc : eval c c = true := by rw [hc]; simp
  have hdev : ∀ c', payoff g eval c' c ≤ payoff g eval c c := by
    intro c'
    by_cases h : c' = c
    · rw [h]
    · have h1 : eval c c' = false := by rw [hc]; simp [h]
      unfold payoff
      rw [h1, hcc]
      cases eval c' c <;> simp [Payoffs.stage, hSR, hPR]
  refine ⟨(symmetricGame_isNash_iff _ _).2 hdev, ?_⟩
  unfold payoff
  rw [hcc]
  rfl

/-- **In the prisoner's dilemma with $P \le T$ played by programs that read each other, if some
program defects against every program, every Nash equilibrium of the program game gives each player
at least $P$.** Two players each submit a program from a set of programs; each program reads the
other program and returns an action, cooperate (true) or defect (false), and the players receive the
payoffs of the prisoner's dilemma with real payoffs $T$, $R$, $P$, $S$ for the two actions. Let
$P \le T$ and let some program defect against every program. Then in every equilibrium each player
gets at least $P$.

Source: in substance, the individually rational payoffs of M. Tennenholtz, *Program equilibrium*,
Games and Economic Behavior 49 (2004). Written here for an abstract set of programs. -/
theorem punishment_le_of_isNash [Nonempty Prog] (g : Payoffs)
    (hPT : g.punishment ≤ g.temptation) {eval : Prog → Prog → Bool} {dd : Prog}
    (hdd : ∀ x, eval dd x = false) {c d : Prog}
    (h : (symmetricGame (payoff g eval)).IsNash ![c, d]) :
    g.punishment ≤ payoff g eval c d ∧ g.punishment ≤ payoff g eval d c := by
  have key : ∀ x, g.punishment ≤ payoff g eval dd x := by
    intro x
    unfold payoff
    rw [hdd x]
    cases eval x dd <;> simp [Payoffs.stage, hPT]
  obtain ⟨h1, h2⟩ := (isNash_iff _ _ _).1 h
  exact ⟨(key d).trans (h1 dd), (key c).trans (h2 dd)⟩

/-- **In the prisoner's dilemma with $S < P \le T$ played by programs that read each other, if some
program defects against every program, the two programs of every Nash equilibrium of the program
game take the same action.** Two players each submit a program from a set of programs; each program
reads the other program and returns an action, cooperate (true) or defect (false), and the players
receive the payoffs of the prisoner's dilemma with real payoffs $T$, $R$, $P$, $S$ for the two
actions. Let $S < P \le T$ and let some program defect against every program. Then in every
equilibrium either both players cooperate or both defect.

Source: in substance, M. Tennenholtz, *Program equilibrium*, Games and Economic Behavior 49 (2004).
Derived here: the statement for an abstract set of programs. -/
theorem eval_eq_of_isNash [Nonempty Prog] (g : Payoffs) (hSP : g.sucker < g.punishment)
    (hPT : g.punishment ≤ g.temptation) {eval : Prog → Prog → Bool} {dd : Prog}
    (hdd : ∀ x, eval dd x = false) {c d : Prog}
    (h : (symmetricGame (payoff g eval)).IsNash ![c, d]) :
    eval c d = eval d c := by
  obtain ⟨h1, h2⟩ := punishment_le_of_isNash g hPT hdd h
  unfold payoff at h1 h2
  cases hcd : eval c d <;> cases hdc : eval d c <;> simp_all [Payoffs.stage] <;> linarith

/-- **In the prisoner's dilemma with $S \le P$ played by programs that read each other, a program
that defects against every program is a Nash equilibrium against itself and gets $P$.** Two players
each submit a program from a set of programs; each program reads the other program and returns an
action, cooperate (true) or defect (false), and the players receive the payoffs of the prisoner's
dilemma with real payoffs $T$, $R$, $P$, $S$ for the two actions. Let $S \le P$ and let the program
$d$ defect against every program. Then $(d, d)$ is an equilibrium of the program game, and each
player gets $P$.

Source: in substance, M. Tennenholtz, *Program equilibrium*, Games and Economic Behavior 49 (2004).
Written here for an abstract set of programs. -/
theorem isNash_of_always_defects [Nonempty Prog] (g : Payoffs) (hSP : g.sucker ≤ g.punishment)
    (eval : Prog → Prog → Bool) {dd : Prog} (hdd : ∀ x, eval dd x = false) :
    (symmetricGame (payoff g eval)).IsNash (fun _ => dd) ∧
      payoff g eval dd dd = g.punishment := by
  have hdev : ∀ c', payoff g eval c' dd ≤ payoff g eval dd dd := by
    intro c'
    unfold payoff
    rw [hdd c', hdd dd]
    cases eval c' dd <;> simp [Payoffs.stage, hSP]
  refine ⟨(symmetricGame_isNash_iff _ _).2 hdev, ?_⟩
  unfold payoff
  rw [hdd dd]
  rfl

end MathlibExt.GameTheory.ProgramEquilibrium

end
