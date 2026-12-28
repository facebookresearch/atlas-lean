/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MirrorSlopeErasureBlindRadii
import Mathlib.Tactic

/-! # Mirrored derivative probes after symmetric value erasures

Vadhan evaluates polynomial words at field points. Real symmetric anchors and derivative probes on
the two-dimensional residual space are additional measurements derived here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§5.1.3, Construction 5.14,
p. 139)][vadhan2012pseudorandomness]. -/

namespace MirrorSlopeErasureBlindRadiiTest
open MathlibExt.InformationTheory.MirrorSlopeErasureBlindRadii

example : meter ({1, 3} : Finset ℝ) (3/2) = 4 := by norm_num [meter, Finset.sum_insert]

end MirrorSlopeErasureBlindRadiiTest
