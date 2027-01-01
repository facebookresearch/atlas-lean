/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DiskSeparation

open scoped ComplexConjugate

example {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    max (1 - ‖u‖) ‖u - v‖ ≤ ‖1 - conj v * u‖ := by
  exact max_le ((Complex.depth_le_diskDenom hv u).trans_eq (Complex.diskDenom_symm _ _))
    (Complex.norm_sub_le_diskDenom hu hv)
