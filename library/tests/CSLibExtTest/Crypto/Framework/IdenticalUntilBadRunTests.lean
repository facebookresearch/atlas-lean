/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.IdenticalUntilBadRun

/-!
# Tests for identical-until-bad handlers over a whole adaptive run

Boolean states are bad exactly at `true`. From a good state, query `true` gets a uniformly
random answer and stays good, while query `false` enters the bad state with probability
`1 / 2`. The left and right handlers differ only in the answer they give when entering, or
after entering, the bad state. The tests check the empty-bad boundary, that this difference
on entry is allowed, that one query attains the bad-probability bound, the branch masses of
an adaptive two-query run whose second query is the first random answer, bad-start
absorption, that clearing the bad flag is rejected, and that a program whose fair private coin
chooses its query attains the bound of `fundamentalLemmaGamePlaying` too.
-/

namespace Cslib.Crypto.FrameworkTests.IdenticalUntilBadRun

open Cslib.Crypto.Framework Cslib.Crypto.Framework.LazySampling

-- With no bad states, one-step agreement gives the same whole output distribution, in fact
-- by first giving the same joint distribution of output and final state.
example {σ X Y : Type*} {α : Type*} {H₁ H₂ : σ → X → PMF (Y × σ)}
    (h : IdenticalUntilBad (∅ : Set σ) H₁ H₂) (c : OracleComp X Y α) (s : σ) :
    (runState H₁ c s).map Prod.fst = (runState H₂ c s).map Prod.fst := by
  have hrun : runState H₁ c s = runState H₂ c s := by
    ext z
    exact h.runState_apply_eq_of_not_mem_bad c (by simp) z.1 (by simp)
  rw [hrun]

private def badStates : Set Bool := {true}

/-- From a good state, query `true` gets a uniformly random answer and stays good; query
`false` stays good answering `false` with probability `1 / 2`, and otherwise enters the bad
state answering `badAnswer`. A bad state is absorbing. -/
private noncomputable def coinHandler (badAnswer s q : Bool) : PMF (Bool × Bool) :=
  if s then PMF.pure (badAnswer, true)
  else if q then fairCoin.map fun b => (b, false)
  else fairCoin.map fun b => if b then (badAnswer, true) else (false, false)

private noncomputable def leftHandler : Bool → Bool → PMF (Bool × Bool) := coinHandler false

private noncomputable def rightHandler : Bool → Bool → PMF (Bool × Bool) := coinHandler true

/-- The left handler, except that a bad state is cleared instead of absorbing. -/
private noncomputable def resetHandler (s q : Bool) : PMF (Bool × Bool) :=
  if s then PMF.pure (false, false) else leftHandler s q

private def oneQuery : OracleComp Bool Bool Bool :=
  OracleComp.query false fun a => .pure a

/-- Query `true`, then use the first answer itself as the second query. -/
private def twoQueries : OracleComp Bool Bool (Bool × Bool) :=
  OracleComp.query true fun a => OracleComp.query a fun b => .pure (a, b)

private theorem run_oneQuery (H : Bool → Bool → PMF (Bool × Bool)) (s : Bool) :
    runState H oneQuery s = (H s false).bind fun p => PMF.pure (p.1, p.2) := rfl

private theorem run_twoQueries (H : Bool → Bool → PMF (Bool × Bool)) (s : Bool) :
    runState H twoQueries s =
      (H s true).bind fun p => (H p.2 p.1).bind fun r => PMF.pure ((p.1, r.1), r.2) := rfl

private theorem identicalUntilBad_coinHandlers :
    IdenticalUntilBad badStates leftHandler rightHandler := by
  constructor
  · intro s hs q a t ht
    cases s <;> cases q <;> cases a <;> cases t <;>
      simp_all [badStates, leftHandler, rightHandler, coinHandler, PMF.map_apply, tsum_fintype,
        fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro s hs q
    cases s <;> cases q <;>
      simp_all [badStates, leftHandler, rightHandler, coinHandler, PMF.pure_apply]

-- The answer on the step that first enters the bad state may differ: at query `false` from
-- the good state, the left handler enters it answering `false` and the right answering
-- `true`, each with probability `1 / 2`.
example : leftHandler false false (false, true) = 1 / 2 ∧
    rightHandler false false (false, true) = 0 ∧
    rightHandler false false (true, true) = 1 / 2 := by
  simp [leftHandler, rightHandler, coinHandler, PMF.map_apply, tsum_fintype, fairCoin,
    Cslib.Probability.PMF.uniformOfFintype_apply]

private theorem bad_probability_oneQuery :
    (runState leftHandler oneQuery false).toOuterMeasure (Prod.snd ⁻¹' badStates) = 1 / 2 := by
  rw [run_oneQuery]
  simp [badStates, leftHandler, coinHandler, PMF.toOuterMeasure_apply_fintype, PMF.map_apply,
    tsum_fintype, fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.sum_prod_type,
    Set.indicator]

-- Both handlers end the one-query run in the bad state with probability `1 / 2`.
example : (runState rightHandler oneQuery false).toOuterMeasure (Prod.snd ⁻¹' badStates) =
    1 / 2 := by
  rw [← identicalUntilBad_coinHandlers.toOuterMeasure_runState_bad_eq oneQuery
    (by simp [badStates])]
  exact bad_probability_oneQuery

private theorem left_true_oneQuery :
    ((runState leftHandler oneQuery false).map Prod.fst).toOuterMeasure {true} = 0 := by
  rw [run_oneQuery]
  simp [leftHandler, coinHandler, PMF.toOuterMeasure_apply_fintype, PMF.map_apply, tsum_fintype,
    fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Set.indicator]

private theorem right_true_oneQuery :
    ((runState rightHandler oneQuery false).map Prod.fst).toOuterMeasure {true} = 1 / 2 := by
  rw [run_oneQuery]
  simp [rightHandler, coinHandler, PMF.toOuterMeasure_apply_fintype, PMF.map_apply, tsum_fintype,
    fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Set.indicator]

-- The outputs differ only on the bad event, and the event bound is attained: the
-- probabilities of `true` are `0` and `1 / 2`, and the bad probability is `1 / 2`.
example : |(((runState leftHandler oneQuery false).map Prod.fst).toOuterMeasure {true}).toReal -
      (((runState rightHandler oneQuery false).map Prod.fst).toOuterMeasure {true}).toReal| ≤
      ((runState leftHandler oneQuery false).toOuterMeasure (Prod.snd ⁻¹' badStates)).toReal ∧
    |(((runState leftHandler oneQuery false).map Prod.fst).toOuterMeasure {true}).toReal -
      (((runState rightHandler oneQuery false).map Prod.fst).toOuterMeasure {true}).toReal| =
      1 / 2 ∧
    ((runState leftHandler oneQuery false).toOuterMeasure (Prod.snd ⁻¹' badStates)).toReal =
      1 / 2 := by
  refine ⟨identicalUntilBad_coinHandlers.abs_toReal_toOuterMeasure_map_fst_runState_sub_le
    oneQuery (by simp [badStates]) {true}, ?_, ?_⟩
  · rw [left_true_oneQuery, right_true_oneQuery]
    norm_num
  · rw [bad_probability_oneQuery]
    norm_num

-- In the framework's advantage vocabulary, the same run is bounded by `1 / 2`.
example : advantage ((runState leftHandler oneQuery false).map Prod.fst)
      ((runState rightHandler oneQuery false).map Prod.fst) ≤ 1 / 2 := by
  have h := identicalUntilBad_coinHandlers.advantage_map_fst_runState_le (s := false) oneQuery
    (by simp [badStates])
  rw [bad_probability_oneQuery] at h
  norm_num at h
  exact h

-- The adaptive two-query program has the same mass at every good final state under both
-- handlers. The first answer is uniform: on `true` the second query is `true`, which stays
-- good with a uniform answer; on `false` the second query is `false`, which stays good,
-- answering `false`, only with probability `1 / 2`. So three good outcomes have mass `1 / 4`
-- each and `(false, true)` has good mass `0`: a second query fixed at `true` would always
-- stay good, and one fixed at `false` would stay good only with probability `1 / 2`.
example : (∀ x : Bool × Bool,
      runState leftHandler twoQueries false (x, false) =
        runState rightHandler twoQueries false (x, false)) ∧
    runState leftHandler twoQueries false ((true, true), false) = 1 / 4 ∧
    runState leftHandler twoQueries false ((true, false), false) = 1 / 4 ∧
    runState leftHandler twoQueries false ((false, false), false) = 1 / 4 ∧
    runState leftHandler twoQueries false ((false, true), false) = 0 ∧
    runState rightHandler twoQueries false ((false, false), false) = 1 / 4 := by
  have heq : ∀ x : Bool × Bool,
      runState leftHandler twoQueries false (x, false) =
        runState rightHandler twoQueries false (x, false) := fun x =>
    identicalUntilBad_coinHandlers.runState_apply_eq_of_not_mem_bad twoQueries
      (by simp [badStates]) x (by simp [badStates])
  have hmass : ∀ a b : Bool, runState leftHandler twoQueries false ((a, b), false) =
      if a = false ∧ b = true then 0 else 1 / 4 := by
    intro a b
    cases a <;> cases b <;>
      simp [run_twoQueries, leftHandler, coinHandler, PMF.bind_apply, PMF.map_apply, tsum_fintype,
        fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply, PMF.pure_apply,
        Fintype.sum_prod_type] <;>
      rw [← ENNReal.mul_inv (by norm_num) (by norm_num)] <;> norm_num
  exact ⟨heq, hmass true true, hmass true false, hmass false false, hmass false true,
    (heq (false, false)).symm.trans (hmass false false)⟩

-- A run that starts bad never reaches a good final state.
example (x : Bool × Bool) : runState leftHandler twoQueries true (x, false) = 0 :=
  runState_apply_eq_zero_of_mem_bad
    (fun s hs q => (identicalUntilBad_coinHandlers.2 s hs q).1) twoQueries (by simp [badStates])
    x (by simp [badStates])

-- Clearing the bad flag is not identical until bad, even though the good steps are the left
-- handler's: from the bad state the resetting handler ends a one-query run good with
-- probability `1`.
example : ¬ IdenticalUntilBad badStates leftHandler resetHandler ∧
    runState resetHandler oneQuery true (false, false) = 1 := by
  constructor
  · intro h
    have hreset := (h.2 true (by simp [badStates]) false).2 false false (by simp [badStates])
    simp [resetHandler, PMF.pure_apply] at hreset
  · rw [run_oneQuery]
    simp [resetHandler]

/-- A program whose private coin chooses its one query and which outputs the answer. -/
private def coinQuery (r : Bool) : OracleComp Bool Bool Bool :=
  OracleComp.query r fun a => .pure a

private theorem run_coinQuery (H : Bool → Bool → PMF (Bool × Bool)) (s r : Bool) :
    runState H (coinQuery r) s = (H s r).bind fun p => PMF.pure (p.1, p.2) := rfl

private theorem left_mass_coinQuery :
    runCoinsStateful leftHandler fairCoin coinQuery false (false, false) = 1 / 2 := by
  simp [runCoinsStateful, run_coinQuery, leftHandler, coinHandler, PMF.bind_apply,
    PMF.map_apply, tsum_fintype, fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

private theorem left_true_coinQuery :
    (runCoinsStateful leftHandler fairCoin coinQuery false).toOuterMeasure
      {p | p.1 ∈ ({true} : Set Bool)} = 1 / 4 := by
  simp [runCoinsStateful, run_coinQuery, leftHandler, coinHandler,
    PMF.toOuterMeasure_apply_fintype, PMF.bind_apply, PMF.map_apply, tsum_fintype, fairCoin,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Set.indicator]
  rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num

private theorem right_true_coinQuery :
    (runCoinsStateful rightHandler fairCoin coinQuery false).toOuterMeasure
      {p | p.1 ∈ ({true} : Set Bool)} = 1 / 2 := by
  simp [runCoinsStateful, run_coinQuery, rightHandler, coinHandler,
    PMF.toOuterMeasure_apply_fintype, PMF.bind_apply, PMF.map_apply, tsum_fintype, fairCoin,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Set.indicator]
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

private theorem left_bad_coinQuery :
    (runCoinsStateful leftHandler fairCoin coinQuery false).toOuterMeasure
      {p | p.2 ∈ badStates} = 1 / 4 := by
  simp [runCoinsStateful, run_coinQuery, badStates, leftHandler, coinHandler,
    PMF.toOuterMeasure_apply_fintype, PMF.bind_apply, PMF.map_apply, tsum_fintype, fairCoin,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Set.indicator]
  rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num

-- With a fair private coin choosing the query, the fundamental lemma applies to the two coin
-- handlers. The good outcome `(false, false)` gets mass `1 / 2` under both, a quarter from each
-- coin. The probabilities of the output `true` are `1 / 4` and `1 / 2`, and both runs end bad
-- with probability `1 / 4`, so the event bound is attained.
example :
    runCoinsStateful rightHandler fairCoin coinQuery false (false, false) = 1 / 2 ∧
    |((runCoinsStateful leftHandler fairCoin coinQuery false).toOuterMeasure
          {p | p.1 ∈ ({true} : Set Bool)}).toReal -
        ((runCoinsStateful rightHandler fairCoin coinQuery false).toOuterMeasure
          {p | p.1 ∈ ({true} : Set Bool)}).toReal| ≤
      ((runCoinsStateful leftHandler fairCoin coinQuery false).toOuterMeasure
        {p | p.2 ∈ badStates}).toReal ∧
    |((runCoinsStateful leftHandler fairCoin coinQuery false).toOuterMeasure
          {p | p.1 ∈ ({true} : Set Bool)}).toReal -
        ((runCoinsStateful rightHandler fairCoin coinQuery false).toOuterMeasure
          {p | p.1 ∈ ({true} : Set Bool)}).toReal| = 1 / 4 ∧
    ((runCoinsStateful leftHandler fairCoin coinQuery false).toOuterMeasure
        {p | p.2 ∈ badStates}).toReal = 1 / 4 ∧
    ((runCoinsStateful rightHandler fairCoin coinQuery false).toOuterMeasure
        {p | p.2 ∈ badStates}).toReal = 1 / 4 := by
  obtain ⟨hgood, hevent, hbad⟩ := fundamentalLemmaGamePlaying badStates leftHandler
    rightHandler identicalUntilBad_coinHandlers false (by simp [badStates]) fairCoin coinQuery
  refine ⟨(hgood false false (by simp [badStates])).symm.trans left_mass_coinQuery,
    hevent {true}, ?_, ?_, ?_⟩
  · rw [left_true_coinQuery, right_true_coinQuery]
    norm_num
  · rw [left_bad_coinQuery]
    norm_num
  · rw [← hbad, left_bad_coinQuery]
    norm_num

end Cslib.Crypto.FrameworkTests.IdenticalUntilBadRun
