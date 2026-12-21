/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize)
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- On an input of length n, concatenate unary words of lengths 0 through n - 1.
example : IsPolyTime (fun x : List Bool =>
    (List.range x.length).flatMap fun i => List.replicate i false) := by
  apply polyFlatMapRange (n := List.length) (f := fun _ i => List.replicate i false)
  · simpa using polySize Polynomial.X
  · simpa [Function.comp_def] using polyFirstFrame.comp (polySize Polynomial.X)
