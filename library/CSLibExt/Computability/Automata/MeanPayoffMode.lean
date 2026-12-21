/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator

/-!
# Lower and upper mean payoffs of real sequences

`Cslib.Automata.MeanPayoff.Mode.eval` takes the limit inferior or the limit superior, in the
extended reals, of the averages of the nonempty prefixes of a real sequence. The mean-payoff
automata of `CSLibExt.Computability.Automata.NA.MeanPayoff` and the mean-payoff games of
`CSLibExt.Computability.Games.MeanPayoffDeterminacy` both use it.
-/

@[expose] public section

open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator (cesaroMean)

namespace Cslib.Automata.MeanPayoff

/-- Select either the limit inferior (`limInfAvg`) or the limit superior (`limSupAvg`)
of the nonempty prefix means. -/
inductive Mode where
  | limInfAvg
  | limSupAvg
  deriving DecidableEq

/-- The limit inferior or superior, in `EReal`, of `n ↦ cesaroMean v n` at infinity.
Index `n` averages the first `n+1` weights. -/
noncomputable def Mode.eval (mode : Mode) (v : Nat → ℝ) : EReal :=
  match mode with
  | .limInfAvg => Filter.liminf (fun n => ((cesaroMean v n : ℝ) : EReal)) Filter.atTop
  | .limSupAvg => Filter.limsup (fun n => ((cesaroMean v n : ℝ) : EReal)) Filter.atTop

end Cslib.Automata.MeanPayoff
