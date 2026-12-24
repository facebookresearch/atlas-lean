/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Diagnostics.DifferenceVersusMean

open WantedExt.Biology.DifferenceVersusMeanWanted

#check @differenceVersusMeanPlot

-- The docstring's example, read off the bundled property: readings 494 and 512 L/min give the
-- point (503, -18) L/min.
example (ι : Type) (i : ι) :
    (differenceVersusMeanPlot ι).1 (fun _ => 494) (fun _ => 512) i = (503, -18) :=
  (differenceVersusMeanPlot ι).2.2.2.2 i

-- Its value: the mean and the signed difference.
example (ι : Type) (a b : ι → ℝ) (i : ι) :
    (differenceVersusMeanPlot ι).1 a b i = ((a i + b i) / 2, a i - b i) := rfl
