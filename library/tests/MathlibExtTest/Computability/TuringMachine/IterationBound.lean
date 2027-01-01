/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.TuringMachine.IterationBound

/-!
# Tests of the bounded iteration of polynomial-time functions

Iterating a polynomial-time function for the encoded input length plus one steps is
polynomial-time if a polynomial in that length bounds the encoded lengths of all iterates
through the last step.
-/

open MetaMathlibExt ComplexityTheory BitstringEncoding Turing

-- The identity on bit strings, iterated `|input| + 1` times.
example : IsPolyTime (fun l : List Bool =>
    (id : List Bool → List Bool)^[(bitEncode l).length + 1] l) :=
  IsPolyTime.iterate_bound ⟨idComputableInPolyTime _⟩ Polynomial.X (fun b i _ => by simp)
