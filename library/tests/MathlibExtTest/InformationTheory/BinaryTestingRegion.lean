/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinaryTestingRegion

open InformationTheory Set

-- A test may ignore all observations and use its bias alone.
example {A : Type*} [Fintype A] (p q : PMF A) :
    ((1/3 : ℝ), (1/3 : ℝ)) ∈ binaryTestingRegion p q :=
  (binaryTestingRegion_geometry p q).2.2.2.1 _ (by constructor <;> norm_num)
