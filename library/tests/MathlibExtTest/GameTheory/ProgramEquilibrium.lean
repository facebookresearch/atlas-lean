/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ProgramEquilibrium
public import MathlibExt.GameTheory.PrisonersDilemmaStageGame
import Mathlib.Tactic

/-! # Tests for the prisoner's dilemma played by programs

The examples take the payoffs $(T, R, P, S) = (5, 3, 1, 0)$ and three programs: program $0$
cooperates exactly with its own copies, program $1$ cooperates against every program and program
$2$ defects against every program. Two copies of program $0$ form an equilibrium with payoff $3$
each, two copies of program $2$ one with payoff $1$, two copies of program $1$ none, and in every
equilibrium the two programs take the same action. The hypotheses of the theorems are proved for
these payoffs: $S = 0 \le R = 3$, $P = 1 \le R$, $S = 0 < P = 1 \le T = 5$, and program $2$ defects
against every program; the last example assumes that its two programs form an equilibrium. -/

open MathlibExt.GameTheory.RepeatedPrisonersDilemma MathlibExt.GameTheory.ProgramEquilibrium
  MathlibExt.GameTheory.EvolutionaryGame

namespace MathlibExtTest.GameTheory.ProgramEquilibrium

-- The evaluation of the three programs: 0 cooperates with its copies, 1 with every program,
-- 2 with none.
private def eval3 (c d : Fin 3) : Bool :=
  if c = 0 then decide (d = 0) else if c = 1 then true else false

/-- With the payoffs $(5, 3, 1, 0)$, two copies of the program that cooperates exactly with its own
copies form an equilibrium in which each player gets $3$. -/
example :
    (symmetricGame (payoff Payoffs.classic eval3)).IsNash (fun _ => 0) ∧
      payoff Payoffs.classic eval3 0 0 = 3 := by
  have h := isNash_of_cooperates_with_copies Payoffs.classic (by norm_num [Payoffs.classic])
    (by norm_num [Payoffs.classic]) eval3 (c := 0) (fun d => by simp [eval3])
  exact ⟨h.1, by rw [h.2]; rfl⟩

/-- With the payoffs $(5, 3, 1, 0)$, two copies of the program that defects against every program
form an equilibrium in which each player gets $1$. -/
example :
    (symmetricGame (payoff Payoffs.classic eval3)).IsNash (fun _ => 2) ∧
      payoff Payoffs.classic eval3 2 2 = 1 := by
  have h := isNash_of_always_defects Payoffs.classic (by norm_num [Payoffs.classic]) eval3
    (dd := 2) (fun x => by simp [eval3])
  exact ⟨h.1, by rw [h.2]; rfl⟩

/-- With the payoffs $(5, 3, 1, 0)$, two copies of the program that cooperates against every program
form no equilibrium: defecting gives $5$ instead of $3$. -/
example : ¬ (symmetricGame (payoff Payoffs.classic eval3)).IsNash (fun _ => 1) := by
  intro h
  have := (symmetricGame_isNash_iff _ _).1 h 2
  simp [payoff, eval3, Payoffs.stage, Payoffs.classic] at this
  norm_num at this

/-- With the payoffs $(5, 3, 1, 0)$, in every equilibrium of the three programs the two programs
take the same action. -/
example (c d : Fin 3) (h : (symmetricGame (payoff Payoffs.classic eval3)).IsNash ![c, d]) :
    eval3 c d = eval3 d c :=
  eval_eq_of_isNash Payoffs.classic (by norm_num [Payoffs.classic])
    (by norm_num [Payoffs.classic]) (dd := 2) (fun x => by simp [eval3]) h

end MathlibExtTest.GameTheory.ProgramEquilibrium
