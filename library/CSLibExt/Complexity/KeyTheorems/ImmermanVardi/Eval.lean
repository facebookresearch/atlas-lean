/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Basic
import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Eval.Compile

/-!
# Immerman-Vardi: FO + LFP formulas are evaluated in polynomial time

For a fixed FO + LFP formula `φ`, a multi-stack Turing machine reads the unary layout
`1^n 0 t` of an ordered graph and decides, in time polynomial in `n`, whether the graph satisfies
`φ`: it keeps one counter per variable slot, enumerates the values of quantified variables, and
computes each least fixed point by iterating its body `n ^ arity` times over a table of all
tuples.

The machine is compiled from a structured stack program (`StackProg.Program`) whose semantics is
proved to evaluate `φ` within a polynomial number of steps
(`StackProg.exists_isPolyTime_evaluator`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.ComplexityTheory

open Classical in
theorem exists_isPolyTime_eval (φ : OGFO) (b : Bool) :
    ∃ g : List Bool → Bool, IsPolyTime g ∧ g [] = false ∧
      ∀ (n : ℕ) (t : List Bool), t.length = n * n →
        g (layout n t) = if h : 0 < n then decide (ogLFPSat (n, t) h φ) else b :=
  StackProg.exists_isPolyTime_evaluator φ b

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
