/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-! Tabulation with both the index and the shared context in the output. -/

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

example {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun x => (List.range (g x).length).flatMap fun i =>
      List.replicate i false ++ g x :=
  polyTabulate hg hg (f := fun i c => i ++ c) (polyAppend polyFirstFrame polyAfterFrame)
