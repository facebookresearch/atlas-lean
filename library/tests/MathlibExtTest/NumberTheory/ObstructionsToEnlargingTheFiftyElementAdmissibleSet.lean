/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ObstructionsToEnlargingTheFiftyElementAdmissibleSet

import Mathlib

open Finset

example :
    let h : Finset ℤ :=
    {0, 4, 6, 16, 30, 34, 36, 46, 48, 58, 60, 64, 70, 78, 84, 88, 90, 94, 100, 106, 108,
    114, 118, 126, 130, 136, 144, 148, 150, 156, 160, 168, 174, 178, 184, 190, 196, 198,
    204, 210, 214, 216, 220, 226, 228, 234, 238, 240, 244, 246}
    MetaMathlibExt.IsAdmissibleFinset h :=
  MetaMathlibExt.obstructions_to_enlarging_the_fifty_element_admissible_set.2.2.2.1
