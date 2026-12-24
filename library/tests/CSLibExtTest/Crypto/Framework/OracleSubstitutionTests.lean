/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.OracleSubstitution

/-!
# Tests for oracle substitution

A program asks a bit-valued query, makes a private uniform draw and asks the query again. Each
query is replaced by a program that asks a counter twice, whose state goes up by one at each
query, and returns whether the first reply is a multiple of four. Written out, the substituted
program asks four counter queries with the draw in the middle; from the state `0`, its run is the
point mass at the pair of replies `true` and `false` with the final state `4`. The original
program, run from `0` against the handler that answers each query by running the replacement
against the counter, gets the same point mass, both through the substitution theorem and by a
direct computation. The substituted program makes at most `2 * 2` queries, and not at most `3`.

A program that makes one private draw and returns, with every query answered at once, shows the
role of the query count: counting every node as a query, the program makes at most one query and
each replacement none, but the substituted program does not make at most `1 * 0` queries; with
draws not counted, it does.
-/

namespace Cslib.Crypto.FrameworkTests.OracleSubstitution

open Cslib.Crypto.Framework

/-- One query, answered by a bit. -/
private abbrev BitQuery : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- One query, answered by a number. -/
private abbrev CounterQuery : PFunctor.{0, 0} := ⟨Unit, fun _ => ℕ⟩

/-- A counter: it replies with its state and adds one to it. -/
private noncomputable def counter (t : ℕ) (q : CounterQuery.A) : PMF (CounterQuery.B q × ℕ) :=
  PMF.pure (t, t + 1)

/-- Answer the bit query by asking the counter twice and returning whether the first reply is a
multiple of four. -/
private noncomputable def viaCounter (q : BitQuery.A) :
    (WithSample uniformFinFamily CounterQuery).FreeM (BitQuery.B q) :=
  queryThen () fun m => queryThen () fun _ => pure (m % 4 == 0)

/-- Ask the bit query, draw a uniform bit, ask the bit query again and return both replies. -/
private noncomputable def askDrawAsk :
    (WithSample uniformFinFamily BitQuery).FreeM (Bool × Bool) :=
  queryThen () fun b₁ => uniformThen 1 fun _ => queryThen () fun b₂ => pure (b₁, b₂)

/-- The substituted program, written out: two counter queries, the draw, and two counter
queries. -/
private noncomputable def substituted :
    (WithSample uniformFinFamily CounterQuery).FreeM (Bool × Bool) :=
  queryThen () fun m => queryThen () fun _ => uniformThen 1 fun _ =>
    queryThen () fun m' => queryThen () fun _ => pure (m % 4 == 0, m' % 4 == 0)

-- Substitution replaces each bit query by two counter queries and keeps the draw.
private theorem simulate_viaCounter_askDrawAsk : simulate viaCounter askDrawAsk = substituted :=
  rfl

-- The first two queries read the counter at `0` and `1`, the draw leaves the state alone, and the
-- last two queries read it at `2` and `3`.
private theorem run_substituted :
    runProbabilisticOracle counter substituted 0 = PMF.pure ((true, false), 4) := by
  simp [substituted, counter, uniformThen]

-- Through the substitution theorem, the run of the original program against the handler that runs
-- the replacement against the counter is the run of the substituted program.
example : runProbabilisticOracle (fun t q => runProbabilisticOracle counter (viaCounter q) t)
    askDrawAsk 0 = PMF.pure ((true, false), 4) := by
  rw [← runProbabilisticOracle_simulate, simulate_viaCounter_askDrawAsk, run_substituted]

-- The same law, computed directly.
example : runProbabilisticOracle (fun t q => runProbabilisticOracle counter (viaCounter q) t)
    askDrawAsk 0 = PMF.pure ((true, false), 4) := by
  simp [askDrawAsk, viaCounter, counter, uniformThen]

private theorem oracleBounded_askDrawAsk : OracleBounded 2 askDrawAsk :=
  (FreeM.costBoundedWith_liftBind_of_costly rfl 1).mpr fun _ =>
    (FreeM.costBoundedWith_liftBind_of_free rfl 1).mpr fun _ =>
      (FreeM.costBoundedWith_liftBind_of_costly rfl 0).mpr fun _ =>
        (FreeM.costBoundedWith_pure' 0 _).mpr trivial

private theorem oracleBounded_viaCounter (q : BitQuery.A) : OracleBounded 2 (viaCounter q) :=
  (FreeM.costBoundedWith_liftBind_of_costly rfl 1).mpr fun _ =>
    (FreeM.costBoundedWith_liftBind_of_costly rfl 0).mpr fun _ =>
      (FreeM.costBoundedWith_pure' 0 _).mpr trivial

-- Two queries, each replaced by two queries: at most `2 * 2` queries. The state universe occurs
-- only in the first part of the theorem, so it is given explicitly.
example : OracleBounded (2 * 2) (simulate viaCounter askDrawAsk) :=
  (oracle_substitution.{0, 0, 0} askDrawAsk viaCounter).2.1 2 2 oracleBounded_askDrawAsk
    oracleBounded_viaCounter

-- On the path where every reply and the draw are `0`, the fourth counter query comes with no
-- budget left.
example : ¬ OracleBounded 3 (simulate viaCounter askDrawAsk) := by
  intro h
  exact absurd (h 0 0 0 0).1 (by decide)

-- Substitution keeps a private draw and substitutes into its continuations.
example (k : Fin 2 → (WithSample uniformFinFamily BitQuery).FreeM (Bool × Bool)) :
    simulate viaCounter (uniformThen 1 k) = uniformThen 1 fun i => simulate viaCounter (k i) :=
  (oracle_substitution.{0, 0, 0} (uniformThen 1 k) viaCounter).2.2 ⟨1⟩ fun b => k b.down

/-- One private uniform draw, whose outcome is returned. -/
private noncomputable def drawOnce : (WithSample uniformFinFamily BitQuery).FreeM ℕ :=
  uniformThen 1 fun i => pure i.val

/-- Answer the bit query with `false`, with no query and no draw. -/
private noncomputable def answerFalse (q : BitQuery.A) :
    (WithSample uniformFinFamily CounterQuery).FreeM (BitQuery.B q) :=
  pure false

-- Counting every node as a query, draws included: at most one query for the program and none for
-- each replacement, but not at most `1 * 0` for the substituted program, which keeps the draw.
example : FreeM.IsQueryBounded 1 drawOnce ∧ (∀ q, FreeM.IsQueryBounded 0 (answerFalse q)) ∧
    ¬ FreeM.IsQueryBounded (1 * 0) (simulate answerFalse drawOnce) :=
  ⟨fun _ => trivial, fun _ => trivial, fun h => h⟩

-- With draws not counted, the substituted program makes at most `1 * 0` queries.
example : OracleBounded (1 * 0) (simulate answerFalse drawOnce) :=
  (oracle_substitution.{0, 0, 0} drawOnce answerFalse).2.1 1 0
    ((FreeM.costBoundedWith_liftBind_of_free rfl 1).mpr fun _ =>
      (FreeM.costBoundedWith_pure' 1 _).mpr trivial)
    fun _ => (FreeM.costBoundedWith_pure' 0 _).mpr trivial

end Cslib.Crypto.FrameworkTests.OracleSubstitution
