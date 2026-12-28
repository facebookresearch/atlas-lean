/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ModularStrideProbeOrbits
import Mathlib.Tactic

/-! # Coverage of modular-stride probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan uses a collision-free static table and affine field hashes. This deterministic cyclic probe schedule concerns a possibly composite bucket modulus and is derived here. -/

open MathlibExt.Combinatorics.ModularStrideProbeOrbits Finset
namespace ModularStrideProbeOrbitsTest
-- Stride four visits just three of twelve buckets from address one. Bucket two is
-- never reached, although the table can have a great deal of free space.
example : (range 3).image (slot (1 : ZMod 12) 4) = {1,5,9} ∧ slot (1 : ZMod 12) 4 3=1 := by
  decide +kernel
end ModularStrideProbeOrbitsTest
