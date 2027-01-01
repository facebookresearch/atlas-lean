/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.WorkStealing
import Mathlib.Tactic.FinCases

/-! # Tests for work stealing on nested-parallel computations

The uniprocess execution of a fork visits the two branches in depth-first order and steals
nothing; with two workers the second branch can be stolen, which splits the accesses between
the workers and counts one steal. The least-recently-used cache, starting from the empty cache,
misses on the first access to a block and on a block evicted since its last access.
-/

namespace CSLibExtTest.WorkStealing

open Cslib.Algorithms.Lean.Parallel.ForkJoin
open Cslib.Algorithms.Lean.Parallel.WorkStealing

private def prog : Comp ℕ := .seq (.par (.instr 0) (.instr 1)) (.instr 2)

-- The depth-first access sequence runs the left branch, the right branch, then what follows.
example : prog.accesses = [0, 1, 2] := rfl

example : prog.toProg.work = 3 := rfl

example : prog.toProg.span = 2 := rfl

-- Nesting on the left does not change the depth-first order of the leaves.
example : (Comp.par (.par (.instr 0) (.instr 1)) (.instr 2)).accesses = [0, 1, 2] := rfl

/-! ### A uniprocess execution -/

-- One worker runs the fork depth first: it takes the left branch, finds its own deque holding
-- the right branch when it reaches the join, and runs it before carrying on past the join.
example : ∃ c : Config ℕ 1, IsExecution prog c ∧ c.trace 0 = prog.accesses ∧ c.steals = 0 := by
  refine ⟨?_, ⟨?chain, ?fin⟩, ?tr, ?st⟩
  case chain =>
    refine .head (Step.seq _ 0 (.par (.instr 0) (.instr 1)) (.instr 2) []
      (by simp [Config.start, prog])) ?_
    refine .head (Step.fork _ 0 (.instr 0) (.instr 1) [Item.run (.instr 2)]
      (by simp [Config.start])) ?_
    refine .head (Step.instr _ 0 0 [Item.join 0] (by simp [Config.start])) ?_
    refine .head (Step.joinFirst _ 0 0 (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.pop _ 0 [Item.run (.instr 1), Item.join 0] []
      (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.instr _ 0 1 [Item.join 0] (by simp [Config.start])) ?_
    refine .head (Step.joinSecond _ 0 0 (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.instr _ 0 2 [] (by simp [Config.start])) ?_
    exact .refl
  case fin =>
    intro q
    fin_cases q
    simp [Config.start]
  case tr => simp [Config.start, prog, Comp.accesses]
  case st => simp [Config.start]

/-! ### An execution with one steal -/

-- With two workers the right branch of the fork can be stolen from the top of the first
-- worker's deque: each worker then runs one branch, and the branch reaching the join second
-- carries on with the work stored at the fork.
example : ∃ c : Config ℕ 2, IsExecution prog c ∧ c.steals = 1 ∧
    c.trace 0 = [0] ∧ c.trace 1 = [1, 2] := by
  refine ⟨?_, ⟨?chain, ?fin⟩, ?st, ?tr0, ?tr1⟩
  case chain =>
    refine .head (Step.seq _ 0 (.par (.instr 0) (.instr 1)) (.instr 2) []
      (by simp [Config.start, prog])) ?_
    refine .head (Step.fork _ 0 (.instr 0) (.instr 1) [Item.run (.instr 2)]
      (by simp [Config.start])) ?_
    refine .head (Step.steal _ 1 0 [] [Item.run (.instr 1), Item.join 0] (by simp)
      (by simp [Config.start]) (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.instr _ 0 0 [Item.join 0] (by simp [Config.start])) ?_
    refine .head (Step.instr _ 1 1 [Item.join 0] (by simp [Config.start])) ?_
    refine .head (Step.joinFirst _ 0 0 (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.joinSecond _ 1 0 (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.instr _ 1 2 [] (by simp [Config.start])) ?_
    exact .refl
  case fin =>
    intro q
    fin_cases q <;> simp [Config.start]
  case st => simp [Config.start]
  case tr0 => simp [Config.start]
  case tr1 => simp [Config.start]

/-! ### Caches -/

private def two : Cache ℕ := Cache.lru ℕ 2

-- From `two.start`, every first access to a block misses, and a block still resident hits.
example : two.misses two.start [7, 7] = 1 := by decide

example : two.misses two.start [7, 8, 7] = 2 := by decide

-- With room for two blocks, a third block evicts the least recently used one.
example : two.misses two.start [7, 8, 9, 7] = 4 := by decide

-- The same sequence from a warm state misses less: this is the gap `Cache.IsStable` bounds.
example : two.misses [7, 8] [7, 8, 9, 7] = 2 := by decide

-- A cache that never misses satisfies every stability bound `C`, including `0`.
private def perfect : Cache ℕ where
  State := Unit
  start := ()
  step _ _ := ()
  miss _ _ := false

example (C : ℕ) : perfect.IsStable C := by
  intro s t as
  induction as generalizing s t with
  | nil => simp [Cache.misses]
  | cons b bs ih => simp [Cache.misses, perfect]

/-! ### Nested forks: pops take the bottom of the deque, steals its top -/

private def nested : Comp ℕ := .par (.par (.instr 0) (.instr 1)) (.instr 2)

-- With nested forks the deque holds two threads. One worker pops the newer one, from the
-- bottom, so it still runs depth first.
example : ∃ c : Config ℕ 1, IsExecution nested c ∧ c.trace 0 = nested.accesses := by
  refine ⟨?_, ⟨?chain, ?fin⟩, ?tr⟩
  case chain =>
    refine .head (Step.fork _ 0 (.par (.instr 0) (.instr 1)) (.instr 2) []
      (by simp [Config.start, nested])) ?_
    refine .head (Step.fork _ 0 (.instr 0) (.instr 1) [Item.join 0]
      (by simp [Config.start])) ?_
    refine .head (Step.instr _ 0 0 [Item.join 1] (by simp [Config.start])) ?_
    refine .head (Step.joinFirst _ 0 1 (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.pop _ 0 [Item.run (.instr 1), Item.join 1]
      [[Item.run (.instr 2), Item.join 0]] (by simp [Config.start])
      (by simp [Config.start])) ?_
    refine .head (Step.instr _ 0 1 [Item.join 1] (by simp [Config.start])) ?_
    refine .head (Step.joinSecond _ 0 1 (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.joinFirst _ 0 0 (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.pop _ 0 [Item.run (.instr 2), Item.join 0] []
      (by simp [Config.start]) (by simp [Config.start])) ?_
    refine .head (Step.instr _ 0 2 [Item.join 0] (by simp [Config.start])) ?_
    refine .head (Step.joinSecond _ 0 0 (by simp [Config.start]) (by simp [Config.start])) ?_
    exact .refl
  case fin =>
    intro q
    fin_cases q
    simp [Config.start]
  case tr => simp [Config.start, nested, Comp.accesses]

-- After the two forks, an idle second worker steals the older thread, from the top.
example : ∃ c c' : Config ℕ 2, Relation.ReflTransGen Step (Config.start nested) c ∧ Step c c' ∧
    c'.thread 1 = [Item.run (.instr 2), Item.join 0] ∧
    c'.deque 0 = [[Item.run (.instr 1), Item.join 1]] :=
  ⟨_, _,
    .head (Step.fork _ 0 (.par (.instr 0) (.instr 1)) (.instr 2) []
        (by simp [Config.start, nested]))
      (.single (Step.fork _ 0 (.instr 0) (.instr 1) [Item.join 0] (by simp [Config.start]))),
    Step.steal _ 1 0 [[Item.run (.instr 1), Item.join 1]] [Item.run (.instr 2), Item.join 0]
      (by decide) (by simp [Config.start]) (by simp [Config.start]) (by simp [Config.start]),
    by simp, by simp⟩

/-! ### The bridge to the repository's LRU paging policy -/

example (C : ℕ) (s as : List ℕ) :
    (Cache.lru ℕ C).misses s as = Cslib.Algorithms.Lean.Online.Paging.lruMisses C s as :=
  Cache.misses_lru C s as

end CSLibExtTest.WorkStealing
