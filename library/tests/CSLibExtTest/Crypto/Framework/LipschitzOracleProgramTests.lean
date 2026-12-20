/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.LipschitzOracleProgram

/-!
# Tests for the Lipschitz bound of oracle programs

A program that asks one query and returns the reply attains the bound: against a handler that
always replies `true` and one that always replies `false`, its output laws are at distance `1`,
the bound for one query and `ε = 1`. A program that only makes private draws has the same output
law against any two handlers. A program with a dependent reply type, a private draw between its
two queries and a number as handler state gets the bound `2 * ε`.
-/

namespace Cslib.Crypto.FrameworkTests.LipschitzOracleProgram

open Cslib.Crypto.Framework MathlibExt.Probability.TotalVariationDistance

/-- One query, answered by a bit. -/
private abbrev BitQuery : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- Ask the query once and return the reply. -/
private noncomputable def askOnce : (WithSample uniformFinFamily BitQuery).FreeM Bool :=
  queryThen () fun b => pure b

/-- A handler with no state that always replies `b`. -/
private noncomputable def constantReply (b : Bool) :
    Unit → (a : BitQuery.A) → PMF (BitQuery.B a × Unit) :=
  fun s _ => PMF.pure (b, s)

private theorem oracleBounded_askOnce : OracleBounded 1 askOnce :=
  (FreeM.costBoundedWith_liftBind_of_costly rfl 0).mpr fun b =>
    (FreeM.costBoundedWith_pure' 0 b).mpr trivial

private theorem map_fst_run_askOnce (b : Bool) :
    (runProbabilisticOracle (constantReply b) askOnce ()).map Prod.fst = PMF.pure b := by
  simp only [askOnce, runProbabilisticOracle_queryThen, constantReply, PMF.pure_bind,
    runProbabilisticOracle_pure, PMF.pure_map]

-- The bound is attained: the two output laws are point masses at different values.
example :
    letI : MeasurableSpace Bool := ⊤
    totalVariationDist
        ((runProbabilisticOracle (constantReply true) askOnce ()).map Prod.fst).toMeasure
        ((runProbabilisticOracle (constantReply false) askOnce ()).map Prod.fst).toMeasure =
      1 := by
  let _ : MeasurableSpace Bool := ⊤
  simp [map_fst_run_askOnce, PMF.toMeasure_pure, totalVariationDist_dirac]

example :
    letI : MeasurableSpace Bool := ⊤
    totalVariationDist
        ((runProbabilisticOracle (constantReply true) askOnce ()).map Prod.fst).toMeasure
        ((runProbabilisticOracle (constantReply false) askOnce ()).map Prod.fst).toMeasure ≤
      ((1 : ℕ) : ℝ) * 1 :=
  totalVariationDist_map_fst_runProbabilisticOracle_le askOnce 1 oracleBounded_askOnce _ _ () 1
    zero_le_one fun _ _ => @totalVariationDist_le_one _ ⊤ _ _ _ _

/-- A program that asks no query: one private uniform bit, returned. -/
private noncomputable def drawOnly : (WithSample uniformFinFamily BitQuery).FreeM ℕ :=
  uniformThen 1 fun i => pure i.val

-- With no query, the output laws agree against any two handlers.
example (O O' : Unit → (a : BitQuery.A) → PMF (BitQuery.B a × Unit)) :
    letI : MeasurableSpace ℕ := ⊤
    totalVariationDist ((runProbabilisticOracle O drawOnly ()).map Prod.fst).toMeasure
      ((runProbabilisticOracle O' drawOnly ()).map Prod.fst).toMeasure = 0 := by
  let _ : MeasurableSpace ℕ := ⊤
  have hbound : OracleBounded 0 drawOnly :=
    (FreeM.costBoundedWith_liftBind_of_free rfl 0).mpr fun i =>
      (FreeM.costBoundedWith_pure' 0 _).mpr trivial
  refine le_antisymm ?_ totalVariationDist_nonneg
  simpa using totalVariationDist_map_fst_runProbabilisticOracle_le drawOnly 0 hbound O O' () 1
    zero_le_one fun _ _ => @totalVariationDist_le_one _ ⊤ _ _ _ _

/-- Query `false` is answered by a number and query `true` by a bit. -/
private abbrev Signature : PFunctor.{0, 0} := ⟨Bool, fun b => if b then Bool else ℕ⟩

/-- Two queries with a private uniform bit between them. -/
private noncomputable def twoQueries :
    (WithSample uniformFinFamily Signature).FreeM (ℕ × Bool × ℕ) :=
  queryThen false fun n => uniformThen 1 fun i => queryThen true fun t => pure (n, t, i.val)

private theorem oracleBounded_twoQueries : OracleBounded 2 twoQueries :=
  (FreeM.costBoundedWith_liftBind_of_costly rfl 1).mpr fun _ =>
    (FreeM.costBoundedWith_liftBind_of_free rfl 1).mpr fun _ =>
      (FreeM.costBoundedWith_liftBind_of_costly rfl 0).mpr fun _ =>
        (FreeM.costBoundedWith_pure' 0 _).mpr trivial

-- Any two handlers with a number as state, within `ε` at every state and query.
example (O O' : ℕ → (a : Signature.A) → PMF (Signature.B a × ℕ)) (ε : ℝ) (hε : 0 ≤ ε)
    (hO : ∀ (a : Signature.A) (s : ℕ), letI : MeasurableSpace (Signature.B a × ℕ) := ⊤
      totalVariationDist (O s a).toMeasure (O' s a).toMeasure ≤ ε) :
    letI : MeasurableSpace (ℕ × Bool × ℕ) := ⊤
    totalVariationDist ((runProbabilisticOracle O twoQueries 0).map Prod.fst).toMeasure
      ((runProbabilisticOracle O' twoQueries 0).map Prod.fst).toMeasure ≤ 2 * ε := by
  simpa using totalVariationDist_map_fst_runProbabilisticOracle_le twoQueries 2
    oracleBounded_twoQueries O O' 0 ε hε hO

end Cslib.Crypto.FrameworkTests.LipschitzOracleProgram
