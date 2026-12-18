/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.ExpectedQueryCost

/-!
# Tests for the expected query cost

A program asks a bit-valued query and asks it once more when the reply is `true`. Against a
fair coin its expected number of queries is `1 + 1/2`, below its worst-case number `2`. Behind a
private uniform draw, it makes at most two queries along every path, but it does not make at most
two operations when the draw counts as one; the bound of the unit-cost theorem holds. A program that
makes at most `B` operations along every path, draws included, makes at most `B` queries, so the
bound also holds with every operation counted.

Against a handler that replies with its state and then sets it to `true`, asking once costs `1`
from the state `false`, and the program above costs `1` from `false` and `2` from `true`. Asking
once and then running that program costs `3` from `false`, not `1 + 1`: the second program starts
from the state the first one leaves, as the composition theorem says.

Two handlers that differ only on a query the program never asks give it the same expected cost.
A program whose number of queries is the reply to its first query has an unbounded worst-case cost,
`⊤`, while its expected cost against a handler that always replies `4` is `5`. A query with no
possible response contributes its own cost to the worst-case cost and is a query the program can
make.
-/

namespace Cslib.Crypto.FrameworkTests.ExpectedQueryCost

open Cslib.Crypto.Framework Cslib.Probability.PMF
open scoped ENNReal

universe u

/-- One query, answered by a bit. -/
private abbrev BitQuery : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- A fair coin: each reply is a uniform bit, and the single state is kept. -/
private noncomputable def coinReplies (s : Unit) (q : BitQuery.A) : PMF (BitQuery.B q × Unit) :=
  (uniformOfFintype Bool).map fun b => (b, s)

/-- Ask the query, and ask it once more if the reply is `true`. -/
private noncomputable def askAgainIfTrue : (WithSample uniformFinFamily BitQuery).FreeM Unit :=
  queryThen () fun b => if b then queryThen () fun _ => pure () else pure ()

-- One query: its cost, whatever the handler.
private theorem expectedQueryCost_askOnce {σ : Type} (h : σ → (q : BitQuery.A) →
    PMF (BitQuery.B q × σ)) (s : σ) (c : BitQuery.A → ℕ) :
    expectedQueryCost (queryThen (Smp := uniformFinFamily) () fun _ => pure ()) h s c = c () := by
  simp [PMF.expectENN_const]

-- Against the fair coin, the second query is asked with probability `1/2`.
private theorem expectedQueryCost_askAgainIfTrue_fairCoin :
    expectedQueryCost askAgainIfTrue coinReplies () (fun _ => 1) = 1 + 2⁻¹ := by
  rw [askAgainIfTrue, expectedQueryCost_queryThen, coinReplies, PMF.expectENN_map,
    PMF.expectENN_eq_sum]
  simp [PMF.expectENN_const]

-- Every path asks at most two queries, and one path asks two.
private theorem worstCaseQueryCost_askAgainIfTrue :
    worstCaseQueryCost askAgainIfTrue (fun _ => 1) = 2 := by
  have hW : ∀ b : Bool, worstCaseQueryCost (Smp := uniformFinFamily) (P := BitQuery)
      (if b then queryThen () fun _ => pure () else pure ()) (fun _ => 1) = if b then 1 else 0 := by
    rintro (_ | _)
    · rfl
    · change ((1 : ℕ) : ℕ∞) + ⨆ _ : Bool, (0 : ℕ∞) = 1
      simp
  rw [askAgainIfTrue, queryThen, worstCaseQueryCost]
  simp only [hW]
  rw [show (⨆ b : Bool, (if b then 1 else 0 : ℕ∞)) = 1 from
    le_antisymm (iSup_le fun b => by cases b <;> simp) (le_iSup_of_le true (by simp))]
  norm_num

-- The expected cost, `1 + 1/2`, is strictly below the worst-case cost, `2`.
example : expectedQueryCost askAgainIfTrue coinReplies () (fun _ => 1) <
    worstCaseQueryCost askAgainIfTrue (fun _ => 1) := by
  rw [expectedQueryCost_askAgainIfTrue_fairCoin, worstCaseQueryCost_askAgainIfTrue]
  calc (1 : ℝ≥0∞) + 2⁻¹ < 1 + 1 :=
        ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)
    _ = ((2 : ℕ∞) : ℝ≥0∞) := by norm_num

-- The general bound, here for a cost of `3` per query.
example : expectedQueryCost askAgainIfTrue coinReplies () (fun _ => 3) ≤
    worstCaseQueryCost askAgainIfTrue (fun _ => 3) :=
  expectedQueryCost_le_worstCaseQueryCost coinReplies askAgainIfTrue () _

/-- Draw a uniform bit; on `1`, run `askAgainIfTrue`. -/
private noncomputable def drawThenAsk : (WithSample uniformFinFamily BitQuery).FreeM Unit :=
  uniformThen 1 fun i => if i = 0 then pure () else askAgainIfTrue

-- At most two queries along every path, the draw not being counted.
private theorem oracleBounded_drawThenAsk : OracleBounded 2 drawThenAsk := by
  refine oracleBoundedWith_sampleThen fun i => ?_
  dsimp only
  split
  · trivial
  · refine (FreeM.costBoundedWith_liftBind_of_costly rfl 1).mpr fun b => ?_
    cases b
    · trivial
    · exact (FreeM.costBoundedWith_liftBind_of_costly rfl 0).mpr fun _ => trivial

-- Counting the draw as an operation, the path through two queries has three.
example : ¬ FreeM.IsQueryBounded 2 drawThenAsk := fun hA =>
  hA ⟨1⟩ true

-- The unit-cost bound.
example : expectedQueryCost drawThenAsk coinReplies () (fun _ => 1) ≤ 2 :=
  expectedQueryCost_le_of_oracleBounded coinReplies drawThenAsk () oracleBounded_drawThenAsk

-- A program that makes at most `B` operations along every path, draws included, makes at most `B`
-- queries.
private theorem oracleBounded_of_isQueryBounded {Smp : SampleFam.{u}} {P : PFunctor.{u, u}}
    {α : Type*} : ∀ {B : ℕ} {A : (WithSample Smp P).FreeM α},
      FreeM.IsQueryBounded B A → OracleBounded B A
  | _, .pure _, _ => trivial
  | 0, .liftBind _ _, hA => hA.elim
  | B + 1, .liftBind (.inl _) _, hA => (FreeM.costBoundedWith_liftBind_of_free rfl (B + 1)).mpr
      fun b => (oracleBounded_of_isQueryBounded (hA b)).mono (Nat.le_succ B)
  | B + 1, .liftBind (.inr _) _, hA => (FreeM.costBoundedWith_liftBind_of_costly rfl B).mpr
      fun b => oracleBounded_of_isQueryBounded (hA b)

-- The unit-cost bound with every operation counted: the program makes at most three.
example : expectedQueryCost drawThenAsk coinReplies () (fun _ => 1) ≤ 3 := by
  refine expectedQueryCost_le_of_oracleBounded coinReplies drawThenAsk ()
    (oracleBounded_of_isQueryBounded fun i => ?_)
  dsimp only
  split
  · trivial
  · rintro (_ | _)
    · trivial
    · exact fun _ => trivial

/-- Reply with the state, then set the state to `true`. -/
private noncomputable def stateReplies (s : Bool) (q : BitQuery.A) : PMF (BitQuery.B q × Bool) :=
  PMF.pure (s, true)

private theorem expectedQueryCost_askAgainIfTrue_stateReplies (s : Bool) :
    expectedQueryCost askAgainIfTrue stateReplies s (fun _ => 1) = if s then 2 else 1 := by
  rw [askAgainIfTrue, expectedQueryCost_queryThen, stateReplies, PMF.expectENN_eq_sum]
  cases s <;> simp [PMF.pure_apply, PMF.expectENN_const, one_add_one_eq_two]

/-- Ask once, then run `askAgainIfTrue`. -/
private noncomputable def askOnceThenAgain : (WithSample uniformFinFamily BitQuery).FreeM Unit :=
  (queryThen () fun _ => pure ()).bind fun _ => askAgainIfTrue

-- From `false`, the first query leaves the state `true`, so the second program asks twice.
private theorem expectedQueryCost_askOnceThenAgain :
    expectedQueryCost askOnceThenAgain stateReplies false (fun _ => 1) = 3 := by
  change expectedQueryCost (queryThen () fun _ => askAgainIfTrue) stateReplies false
    (fun _ => 1) = 3
  rw [expectedQueryCost_queryThen, stateReplies,
    PMF.expectENN_eq_sum_of_finite_support _ {(false, true)} fun p hp => by
      simpa [PMF.pure_apply] using hp,
    Finset.sum_singleton, PMF.pure_apply_self, one_mul,
    expectedQueryCost_askAgainIfTrue_stateReplies]
  norm_num

-- That is not the sum of the expected costs of the two programs from `false`.
example : expectedQueryCost askOnceThenAgain stateReplies false (fun _ => 1) ≠
    expectedQueryCost (queryThen (Smp := uniformFinFamily) () fun _ => pure ()) stateReplies
      false (fun _ => 1) + expectedQueryCost askAgainIfTrue stateReplies false (fun _ => 1) := by
  rw [expectedQueryCost_askOnceThenAgain, expectedQueryCost_askOnce,
    expectedQueryCost_askAgainIfTrue_stateReplies]
  norm_num

-- The composition theorem: the second program starts from the state `true` that the first leaves.
example : expectedQueryCost askOnceThenAgain stateReplies false (fun _ => 1) =
    1 + expectedQueryCost askAgainIfTrue stateReplies true (fun _ => 1) := by
  rw [askOnceThenAgain, expectedQueryCost_bind, expectedQueryCost_askOnce,
    runProbabilisticOracle_queryThen, stateReplies, PMF.pure_bind, runProbabilisticOracle_pure,
    PMF.expectENN_eq_sum_of_finite_support _ {((), true)} fun p hp => by
      simpa [PMF.pure_apply] using hp,
    Finset.sum_singleton, PMF.pure_apply_self, one_mul, Nat.cast_one]

/-- Two queries, each answered by a bit. -/
private abbrev TwoQueries : PFunctor.{0, 0} := ⟨Bool, fun _ => Bool⟩

/-- Ask the query `true`, and ask it again if the reply is `true`. -/
private noncomputable def askTrue : (WithSample uniformFinFamily TwoQueries).FreeM Unit :=
  queryThen true fun b => if b then queryThen true fun _ => pure () else pure ()

/-- A fair coin on the query `true`; the query `false` is answered by `a`. -/
private noncomputable def coinOr (a : Bool) (s : Unit) (q : TwoQueries.A) :
    PMF (TwoQueries.B q × Unit) :=
  if q then (uniformOfFintype Bool).map fun b => (b, s) else PMF.pure (a, s)

-- The only query that `askTrue` can make is `true`.
private theorem eq_true_of_mem_possibleQueries_askTrue {q : Bool}
    (hq : q ∈ possibleQueries askTrue) : q = true := by
  change q ∈ insert true (⋃ b : Bool, possibleQueries
    (if b then queryThen (Smp := uniformFinFamily) (P := TwoQueries) true (fun _ => pure ())
      else pure ())) at hq
  rcases hq with rfl | hq
  · rfl
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hq
    cases b
    · exact absurd hb (Set.notMem_empty q)
    · change q ∈ insert true (⋃ _ : Bool, (∅ : Set Bool)) at hb
      simpa using hb

-- The handlers differ only on the query `false`, which `askTrue` never asks.
example (c : TwoQueries.A → ℕ) :
    expectedQueryCost askTrue (coinOr true) () c = expectedQueryCost askTrue (coinOr false) () c :=
  expectedQueryCost_congr (coinOr true) askTrue (fun q hq s => by
    rw [eq_true_of_mem_possibleQueries_askTrue hq]
    rfl) () c

/-- One query, answered by a number. -/
private abbrev NatQuery : PFunctor.{0, 0} := ⟨Unit, fun _ => ℕ⟩

/-- Ask the query `n` times. -/
private noncomputable def askTimes : ℕ → (WithSample uniformFinFamily NatQuery).FreeM Unit
  | 0 => pure ()
  | n + 1 => queryThen () fun _ => askTimes n

/-- Ask the query, then ask it as many times as the reply. -/
private noncomputable def askThenRepeat : (WithSample uniformFinFamily NatQuery).FreeM Unit :=
  queryThen () fun n => askTimes n

private theorem worstCaseQueryCost_askTimes (n : ℕ) :
    worstCaseQueryCost (askTimes n) (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [askTimes, queryThen, worstCaseQueryCost]
    simp only [ih, ciSup_const]
    norm_num [add_comm]

-- The number of queries is unbounded, so the worst-case cost is `⊤`.
example : worstCaseQueryCost askThenRepeat (fun _ => 1) = ⊤ := by
  rw [askThenRepeat, queryThen, worstCaseQueryCost]
  simp only [worstCaseQueryCost_askTimes, ENat.iSup_natCast]
  rfl

/-- Always reply `4`. -/
private noncomputable def replyFour (s : Unit) (q : NatQuery.A) : PMF (NatQuery.B q × Unit) :=
  PMF.pure (4, s)

private theorem expectedQueryCost_askTimes (n : ℕ) (s : Unit) :
    expectedQueryCost (askTimes n) replyFour s (fun _ => 1) = n := by
  induction n with
  | zero => simp [askTimes]
  | succ n ih =>
    rw [askTimes, expectedQueryCost_queryThen]
    simp only [ih, PMF.expectENN_const]
    norm_num [add_comm]

-- Against a handler that replies `4`, the expected cost is finite: one query, then four.
example : expectedQueryCost askThenRepeat replyFour () (fun _ => 1) = 5 := by
  rw [askThenRepeat, expectedQueryCost_queryThen, replyFour,
    PMF.expectENN_eq_sum_of_finite_support _ {((4 : ℕ), ())} fun p hp => by
      simpa [PMF.pure_apply] using hp]
  simp [expectedQueryCost_askTimes]
  norm_num

/-- One query, with no possible response. -/
private abbrev EmptyQuery : PFunctor.{0, 0} := ⟨Unit, fun _ => Empty⟩

/-- Ask the query that has no response. -/
private noncomputable def askStuck : (WithSample uniformFinFamily EmptyQuery).FreeM Unit :=
  queryThen () fun e => nomatch e

-- The query is charged, and the path ends there.
example : worstCaseQueryCost askStuck (fun _ => 3) = 3 := by
  change ((3 : ℕ) : ℕ∞) + ⨆ e : Empty, worstCaseQueryCost (nomatch e) (fun _ => 3) = 3
  simp

example : possibleQueries askStuck = {()} := by
  change insert () (⋃ e : Empty, possibleQueries
    (nomatch e : (WithSample uniformFinFamily EmptyQuery).FreeM Unit)) = ({()} : Set Unit)
  simp

end Cslib.Crypto.FrameworkTests.ExpectedQueryCost
