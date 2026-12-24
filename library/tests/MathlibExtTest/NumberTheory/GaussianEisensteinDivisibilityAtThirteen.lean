/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianEisensteinDivisibilityAtThirteen
meta import MathlibExt.NumberTheory.GaussianEisensteinDivisibilityAtThirteen

open MetaMathlibExt.BuzzardQuartic

#guard chi 2 = ii
#guard chi 13 = 0
#guard a 270 = (⟨0, 8⟩ : G)
#guard a 486 = (⟨6, 6⟩ : G)
#guard ex 6 (a 270) = true
#guard ex 5 (a 270) = false
#guard localProd 270 = a 270
#guard primeFactor (-1) 3 = 0
#guard primeFactor ii 3 = 0

#print axioms MetaMathlibExt.gaussian_divisibility_of_a_quartic_eisenstein_series_at_level_thirteen
