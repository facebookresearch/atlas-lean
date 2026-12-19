/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.ClosureAnalysisCubic
public import CSLibExtTest.Languages.LambdaCalculus.ZeroCFA.SolverTests

@[expose] public section

/-!
# Client tests for closure analysis and the cubic algorithm

On the higher-order example of *Static Program Analysis* §10.1, which is well labelled and has
unique binders, `closureAnalysis_cubic` turns the output of the charged solver into the least
solution at all 17 constraint variables; the run on its 49 constraints is charged `1056`, below
`14 ^ 3` for its 14 nodes, and one constant bounds the charges of both clauses of the theorem.
`closureAnalysis_cubic'` gives the least solution for a well-labelled program with a repeated
binder and for a program with unique binders and a repeated label, which `closureAnalysis_cubic`
does not cover. On a short list of constraints that no program generates, every least solution is
the output of the run, the run ends with an empty work-list, two solutions that are not least
intersect to a solution, and the empty set of solutions gives the full assignment. Every
computation is checked by the kernel.
-/

namespace Cslib.Languages.LambdaCalculus.ZeroCFA.ClosureAnalysisCubicTests

open Cslib.Languages.LambdaCalculus.ZeroCFA
open Cslib.Languages.LambdaCalculus.ZeroCFA.ConstraintsTests (Nm spa spaTable asSets p6 lamA
  lamA' lamB isSolution_of_check spa_wellLabelled)
open Cslib.Languages.LambdaCalculus.ZeroCFA.SolverTests (spaVars cs7 tau7Larger vz)

/-! ### The higher-order example -/

/-- The example has unique binders. -/
theorem spa_uniqueBinders : spa.UniqueBinders := by
  unfold Tm.UniqueBinders
  decide

/-- The charged solver returns the book's table at all 17 variables. -/
theorem run_spa : ∀ w ∈ spaVars, (CubicCost.run (constraints spa)).1.sol w = spaTable w := by
  decide +kernel

/-- Through `closureAnalysis_cubic`, the book's table is the least solution at all 17
variables. -/
example : ∀ w ∈ spaVars, leastSolution (constraints spa) w = asSets spaTable w := by
  obtain ⟨_, _, _, h⟩ := closureAnalysis_cubic.{0, 0, 0, 0}
  intro w hw
  rw [← (h spa spa_wellLabelled spa_uniqueBinders).2.2.1 w, run_spa w hw]
  rfl

/-- The run on the 49 constraints of the example's 14 nodes, which mention 7 tokens and 17
variables, is charged `1056`, below `14 ^ 3 = 2744`. -/
example : (CubicCost.run (constraints spa)).2 = 1056 ∧ (constraints spa).length = 49 ∧
    spa.subterms.length = 14 ∧ (CubicCost.tokens (constraints spa)).card = 7 ∧
    (CubicCost.vars (constraints spa)).card = 17 := by
  decide +kernel

/-- One constant bounds both charges: that of the run on `cs7` (the list of the last section),
which has 4 constraints, 2 tokens and 3 variables, by `C * (4 + 3 * 4 ^ 2)`, and that of the run
on the example by `C * 14 ^ 3`. -/
example : ∃ C : ℕ, 0 < C ∧ (CubicCost.run cs7).2 ≤ C * (4 + 3 * 4 ^ 2) ∧
    (CubicCost.run (constraints spa)).2 ≤ C * 14 ^ 3 := by
  obtain ⟨C, hC, h₁, h₂⟩ := closureAnalysis_cubic.{0, 0, 0, 0}
  have hcs : cs7.length = 4 ∧ (CubicCost.tokens cs7).card = 2 ∧
      (CubicCost.vars cs7).card = 3 := by
    decide +kernel
  have hn : spa.subterms.length = 14 := rfl
  refine ⟨C, hC, ?_, ?_⟩
  · simpa [hcs.1, hcs.2.1, hcs.2.2] using (h₁ cs7).2.2.2.2.2.2
  · simpa [hn] using (h₂ spa spa_wellLabelled spa_uniqueBinders).2.2.2

/-! ### Programs that `closureAnalysis_cubic` does not cover -/

/-- `(λx.λx.x) (λp.p) (λq.q)` is well labelled but binds `x` twice, so it does not have unique
binders. Its variable `x`, shared by both binders, holds `λq` and `λp` in the least solution, by
`closureAnalysis_cubic'`. -/
example : p6.WellLabelled ∧ ¬ p6.UniqueBinders ∧
    leastSolution (constraints p6) (.var .x) = {8, 6} := by
  obtain ⟨_, _, _, h⟩ := closureAnalysis_cubic'.{0, 0, 0, 0}
  have hrun : (CubicCost.run (constraints p6)).1.sol (.var .x) = [8, 6] := by
    decide +kernel
  refine ⟨by unfold Tm.WellLabelled; decide, by unfold Tm.UniqueBinders; decide, ?_⟩
  rw [← (h p6).2.2.1 (.var .x), hrun]
  ext l
  simp

/-- `λw.w`, labelled `60` and `61`. -/
def lamW : Tm Nm ℕ := .lam .w (.var .w 61) 60

/-- `(λa.a) (λb.b)` applied to `(λc.c) (λw.w)`, where both inner applications carry the label
`10` and every other label is distinct. -/
def pRepeatedLabel : Tm Nm ℕ := .app (.app lamA lamB 10) (.app lamA' lamW 10) 20

/-- `pRepeatedLabel` has unique binders but is not well labelled. Its two applications labelled
`10` share one constraint variable, which holds both of their values, `λw` and `λb`, in the least
solution, by `closureAnalysis_cubic'`. -/
example : pRepeatedLabel.UniqueBinders ∧ ¬ pRepeatedLabel.WellLabelled ∧
    leastSolution (constraints pRepeatedLabel) (.node 10) = {60, 40} := by
  obtain ⟨_, _, _, h⟩ := closureAnalysis_cubic'.{0, 0, 0, 0}
  have hrun : (CubicCost.run (constraints pRepeatedLabel)).1.sol (.node 10) = [60, 40] := by
    decide +kernel
  refine ⟨by unfold Tm.UniqueBinders; decide, by unfold Tm.WellLabelled; decide, ?_⟩
  rw [← (h pRepeatedLabel).2.2.1 (.node 10), hrun]
  ext l
  simp

/-! ### A list that no program generates -/

/-- The least solution of `cs7` with `7` added to `z`. -/
def tau7Other : Tok Nm ℕ → List ℕ := fun w => if w = vz then [1, 3, 7] else solve cs7 w

/-- Every least solution of `1 ∈ x`, `1 ∈ x ⟹ y ⊆ z`, `3 ∈ y` and `3 ∈ y ⟹ x ⊆ z` is the output
of the charged run, so it is `{1, 3}` at `z`. The run ends with an empty work-list, in the state
of `SolverState.run`, and is charged `96`. -/
example (σ : Tok Nm ℕ → Set ℕ) (hσ : IsLeast {σ | IsSolution cs7 σ} σ) :
    σ vz = {1, 3} ∧ (CubicCost.run cs7).1.work = [] ∧
      (CubicCost.run cs7).1 = SolverState.run (fuel cs7) cs7 ∧ (CubicCost.run cs7).2 = 96 := by
  obtain ⟨_, _, h, _⟩ := closureAnalysis_cubic'.{0, 0, 0, 0}
  obtain ⟨-, huniq, hstate, hwork, -, hleast, -⟩ := h cs7
  have hrun : (CubicCost.run cs7).1.sol vz = [1, 3] := by
    decide +kernel
  refine ⟨?_, hwork, hstate, by decide +kernel⟩
  rw [huniq.unique hσ hleast]
  change {t | t ∈ (CubicCost.run cs7).1.sol vz} = {1, 3}
  rw [hrun]
  ext t
  simp

/-- Two solutions of `cs7` that are not least, with `5` and with `7` added to `z`, intersect to
a solution, and the empty set of solutions gives the assignment of every token to every
variable. -/
example : IsSolution cs7 (fun x => asSets tau7Larger x ∩ asSets tau7Other x) ∧
    IsSolution cs7 (fun _ => Set.univ) := by
  obtain ⟨_, _, h, _⟩ := closureAnalysis_cubic'.{0, 0, 0, 0}
  have h₁ := isSolution_of_check tau7Larger cs7 (by decide +kernel)
  have h₂ := isSolution_of_check tau7Other cs7 (by decide +kernel)
  refine ⟨?_, ?_⟩
  · simpa [Set.image_pair, Set.sInter_pair] using
      (h cs7).1 {asSets tau7Larger, asSets tau7Other} (by rintro σ (rfl | rfl) <;> assumption)
  · simpa using (h cs7).1 ∅ (by simp)

end Cslib.Languages.LambdaCalculus.ZeroCFA.ClosureAnalysisCubicTests
