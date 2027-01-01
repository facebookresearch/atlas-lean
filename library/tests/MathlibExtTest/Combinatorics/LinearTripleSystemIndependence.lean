/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LinearTripleSystemIndependence

open MathlibExt.Combinatorics.LinearTripleSystemIndependenceErdosProblem1024Wanted

-- Both directions should be available for the extremal function itself.
example : Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ (linearTripleIndependence n : ℝ))
    (fun n : ℕ ↦ Real.sqrt (n * Real.log n)) :=
  linearTripleIndependenceAsymp_holds.1

example : Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ Real.sqrt (n * Real.log n))
    (fun n : ℕ ↦ (linearTripleIndependence n : ℝ)) :=
  linearTripleIndependenceAsymp_holds.2
