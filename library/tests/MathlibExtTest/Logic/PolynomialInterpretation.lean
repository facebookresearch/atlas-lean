/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.PolynomialInterpretation

namespace MathlibExt.Logic.PolynomialInterpretationTest

open FirstOrder FirstOrder.Language MathlibExt.Logic.PolynomialInterpretationWanted

variable {L : FirstOrder.Language.{0, 0}} (I : PolynomialInterpretation L)

-- A variable has its own indeterminate as polynomial.
example {α : Type} (x : α) : (semantics I).termPoly (Term.var x) = MvPolynomial.X x :=
  (semantics I).termPoly_var x

-- No term exceeds itself: test the comparison at the assignment that is `1` everywhere.
example {α : Type} (t : L.Term α) : ¬ (semantics I).gt t t := fun h =>
  lt_irrefl _ (((semantics I).gt_spec t t).mp h fun _ => 1)

-- A nullary symbol evaluates to its constant.
example (c : L.Functions 0) (k : ℕ) (hc : I.poly c = MvPolynomial.C k) (a : Fin 0 → PNat) :
    ((semantics I).funEval c a).val = k := by
  rw [(semantics I).funEval_spec, hc, MvPolynomial.eval_C]

end MathlibExt.Logic.PolynomialInterpretationTest
