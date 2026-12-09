/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic

@[expose] public section

namespace MetaMathlibExt

noncomputable def beukersKernel3 (x y z : ℝ) : ℝ :=
  if 0 < 1 - (1 - x * y) * z then
    x * (1 - x) * y * (1 - y) * z * (1 - z) / (1 - (1 - x * y) * z)
  else 0

end MetaMathlibExt
