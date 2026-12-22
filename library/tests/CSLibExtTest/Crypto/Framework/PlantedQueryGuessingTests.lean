/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.PlantedQueryGuessing

/-!
# Tests for planted-query guessing

Queries and answers are Booleans. The first tests stop a program whose first query is not a
target query, where the target queries are the queries `true`. In the others every query is a
target query, a query is bad when it is `true`, the state is trivial and the handler answers
every query with a fair coin. The program `echo` asks `false`, then asks the answer it received,
so it asks exactly two target queries. Its latched run sets the flag exactly when the first
answer is `true`, with probability `1 / 2`. The guessing reduction with `Q = 2` stops either at
the first query, which is never bad, or at the second, which is bad with probability `1 / 2`, so
it succeeds with probability `1 / 4`, and the guessing bound `1 / 2 ≤ 2 · (1 / 4)` holds with
equality. A simulation that answers the bad query `true` with a fixed answer and still answers the
good query `false` with a fair coin, as the handler does, is faithful, and the bound applies to
it; one that answers `false` with a fixed answer is not.
-/

namespace Cslib.Crypto.FrameworkTests.PlantedQueryGuessing

open Cslib.Crypto.Framework Cslib.Crypto.Framework.LazySampling
open scoped ENNReal

/-- Ask `false`, then `true` twice, and stop. -/
private def mixed : OracleComp Bool Bool Unit :=
  OracleComp.query false fun _ => OracleComp.query true fun _ => OracleComp.query true fun _ =>
    .pure ()

-- With the queries `true` as the target queries, the non-target query `false` is asked and not
-- counted, target query number `0` is the second query and target query number `1` the third.
-- A program with only two target queries never reaches target query number `2`.
example : OracleComp.stopAtTarget id 0 mixed =
    OracleComp.query false fun _ => .pure (some true) := rfl

example : OracleComp.stopAtTarget id 1 mixed =
    OracleComp.query false fun _ => OracleComp.query true fun _ => .pure (some true) := rfl

example : OracleComp.stopAtTarget id 2 mixed =
    OracleComp.query false fun _ => OracleComp.query true fun _ => OracleComp.query true fun _ =>
      .pure none := rfl

/-- Every query is answered by a fair coin; the state is trivial. -/
private noncomputable def coinHandler (_ : Unit) (_ : Bool) : PMF (Bool × Unit) :=
  fairCoin.map fun b => (b, ())

/-- Ask `false`, then ask the answer received, and output the second answer. -/
private def echo : OracleComp Bool Bool Bool :=
  OracleComp.query false fun a => OracleComp.query a fun b => .pure b

private theorem run_echo {τ : Type} (L : τ → Bool → PMF (Bool × τ)) (s : τ) :
    runState L echo s =
      (L s false).bind fun p => (L p.2 p.1).bind fun p' => PMF.pure (p'.1, p'.2) :=
  rfl

-- `echo` asks two target queries along every path, and not just one.
private theorem echo_costBounded :
    FreeM.CostBoundedWith (fun _ : Bool => true) (fun _ _ => True) 2 echo :=
  fun _ _ => trivial

example : ¬ FreeM.CostBoundedWith (fun _ : Bool => true) (fun _ _ => True) 1 echo :=
  fun h => FreeM.not_costBoundedWith_zero_of_costly (cont := fun _ _ => True) rfl (h true)

private theorem flag_echo :
    (runCoinsStateful (latchTargetBad (fun _ => true) (fun q _ => q) coinHandler) (PMF.pure ())
      (fun _ => echo) ((), false)).toOuterMeasure {p | p.2.2 = true} = 1 / 2 := by
  simp only [runCoinsStateful, PMF.pure_bind, run_echo]
  simp [latchTargetBad, coinHandler, PMF.toOuterMeasure_apply_fintype, PMF.bind_apply,
    PMF.map_apply, tsum_fintype, fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.sum_prod_type, Set.indicator]
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

private theorem stop_echo_zero :
    OracleComp.stopAtTarget (fun _ : Bool => true) 0 echo = .pure (some false) := rfl

private theorem stop_echo_one :
    OracleComp.stopAtTarget (fun _ : Bool => true) 1 echo =
      OracleComp.query false fun a => .pure (some a) := rfl

private theorem guess_echo :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin 2)).bind fun j =>
      runCoinsStateful coinHandler (PMF.pure ())
        (fun _ => OracleComp.stopAtTarget (fun _ => true) j echo) ()).toOuterMeasure
      {p | ∃ q, p.1 = some q ∧ q = true} = 1 / 4 := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, stop_echo_zero, stop_echo_one, runCoinsStateful,
    PMF.pure_bind]
  simp [runState, coinHandler, PMF.toOuterMeasure_apply_fintype, PMF.bind_apply, tsum_fintype,
    fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Set.indicator]
  rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num

-- The handler is a faithful simulation of itself.
private theorem identicalUntilBad_coinHandler :
    IdenticalUntilBad {p : Unit × Bool | p.2 = true}
      (latchTargetBad (fun _ => true) (fun q _ => q) coinHandler)
      (latchTargetBad (fun _ => true) (fun q _ => q) coinHandler) :=
  identicalUntilBad_latchTargetBad_iff.mpr fun _ _ _ => rfl

-- The guessing bound for `echo` with `Q = 2` holds with equality: `1 / 2 = 2 · (1 / 4)`.
example : (runCoinsStateful (latchTargetBad (fun _ => true) (fun q _ => q) coinHandler)
      (PMF.pure ()) (fun _ => echo) ((), false)).toOuterMeasure {p | p.2.2 = true} ≤
      2 * ((Cslib.Probability.PMF.uniformOfFintype (Fin 2)).bind fun j =>
        runCoinsStateful coinHandler (PMF.pure ())
          (fun _ => OracleComp.stopAtTarget (fun _ => true) j echo) ()).toOuterMeasure
        {p | ∃ q, p.1 = some q ∧ q = true} ∧
    (runCoinsStateful (latchTargetBad (fun _ => true) (fun q _ => q) coinHandler)
      (PMF.pure ()) (fun _ => echo) ((), false)).toOuterMeasure {p | p.2.2 = true} =
      2 * ((Cslib.Probability.PMF.uniformOfFintype (Fin 2)).bind fun j =>
        runCoinsStateful coinHandler (PMF.pure ())
          (fun _ => OracleComp.stopAtTarget (fun _ => true) j echo) ()).toOuterMeasure
        {p | ∃ q, p.1 = some q ∧ q = true} := by
  refine ⟨?_, ?_⟩
  · have h := toOuterMeasure_runCoinsStateful_latchTargetBad_le (fun _ => true) (fun q _ => q)
      coinHandler coinHandler identicalUntilBad_coinHandler 2 (PMF.pure ()) (fun _ => echo)
      (fun _ => echo_costBounded) ()
    simpa using h
  · rw [flag_echo, guess_echo, one_div, one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
      one_mul]

/-- Answer the bad query `true` with `false` and keep the state; answer `false` as the handler. -/
private noncomputable def rejectHandler (s : Unit) (q : Bool) : PMF (Bool × Unit) :=
  if q then PMF.pure (false, s) else coinHandler s q

-- A simulation that differs from the handler only on bad target queries is faithful, and the
-- guessing bound applies to it.
private theorem identicalUntilBad_rejectHandler :
    IdenticalUntilBad {p : Unit × Bool | p.2 = true}
      (latchTargetBad (fun _ => true) (fun q _ => q) coinHandler)
      (latchTargetBad (fun _ => true) (fun q _ => q) rejectHandler) :=
  identicalUntilBad_latchTargetBad_iff.mpr fun s q hq => by
    simp only [Bool.true_and] at hq
    simp [rejectHandler, hq]

example : (runCoinsStateful (latchTargetBad (fun _ => true) (fun q _ => q) coinHandler)
      (PMF.pure ()) (fun _ => echo) ((), false)).toOuterMeasure {p | p.2.2 = true} ≤
      2 * ((Cslib.Probability.PMF.uniformOfFintype (Fin 2)).bind fun j =>
        runCoinsStateful rejectHandler (PMF.pure ())
          (fun _ => OracleComp.stopAtTarget (fun _ => true) j echo) ()).toOuterMeasure
        {p | ∃ q, p.1 = some q ∧ q = true} := by
  have h := toOuterMeasure_runCoinsStateful_latchTargetBad_le (fun _ => true) (fun q _ => q)
    coinHandler rejectHandler identicalUntilBad_rejectHandler 2 (PMF.pure ()) (fun _ => echo)
    (fun _ => echo_costBounded) ()
  simpa using h

/-- Answer every query with `true`. -/
private noncomputable def alwaysTrue (s : Unit) (_ : Bool) : PMF (Bool × Unit) :=
  PMF.pure (true, s)

-- A simulation that differs from the handler on the good query `false` is not faithful.
example : ¬ IdenticalUntilBad {p : Unit × Bool | p.2 = true}
    (latchTargetBad (fun _ => true) (fun q _ => q) coinHandler)
    (latchTargetBad (fun _ => true) (fun q _ => q) alwaysTrue) := by
  intro h
  have hfalse := congrArg (fun μ : PMF (Bool × Unit) => μ (false, ()))
    (identicalUntilBad_latchTargetBad_iff.mp h () false rfl)
  simp [coinHandler, alwaysTrue, PMF.map_apply, tsum_fintype, fairCoin,
    Cslib.Probability.PMF.uniformOfFintype_apply] at hfalse

end Cslib.Crypto.FrameworkTests.PlantedQueryGuessing
