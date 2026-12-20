/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CompositeTestRelaxation

-- Three messages on a two-symbol input exercise the cap and slack in the LP.
example := InformationTheory.composite_test_relaxation
  (fun x y : Bool => if x = y then (1 : ℝ) else 0) 3 (by decide)
