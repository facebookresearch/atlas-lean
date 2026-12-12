/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.OeisA000108

/-!
# Tests for fractional parts of sums of Catalan-number reciprocals

The theorem distinguishes the exceptional interval from an ordinary interval in both orders,
two ordinary intervals with equal starts, and two ordinary intervals with different starts.

Source: OEIS A000108, comment by Zhi-Wei Sun (24 Sep 2015), https://oeis.org/A000108.
-/

namespace MathlibExtTest.NumberTheory.OeisA000108

open MathlibExt.NumberTheory.OeisA000108Wanted

example : fracPart (catalanReciprocalSum 1 1) ≠ fracPart (catalanReciprocalSum 2 3) :=
  catalanReciprocalSum_fracPart_inj_holds
    (by unfold IndexCond; decide) (by unfold IndexCond; decide) (by decide)

example : fracPart (catalanReciprocalSum 2 3) ≠ fracPart (catalanReciprocalSum 1 1) :=
  catalanReciprocalSum_fracPart_inj_holds
    (by unfold IndexCond; decide) (by unfold IndexCond; decide) (by decide)

example : fracPart (catalanReciprocalSum 2 3) ≠ fracPart (catalanReciprocalSum 2 4) :=
  catalanReciprocalSum_fracPart_inj_holds
    (by unfold IndexCond; decide) (by unfold IndexCond; decide) (by decide)

example : fracPart (catalanReciprocalSum 2 4) ≠ fracPart (catalanReciprocalSum 3 5) :=
  catalanReciprocalSum_fracPart_inj_holds
    (by unfold IndexCond; decide) (by unfold IndexCond; decide) (by decide)

end MathlibExtTest.NumberTheory.OeisA000108
