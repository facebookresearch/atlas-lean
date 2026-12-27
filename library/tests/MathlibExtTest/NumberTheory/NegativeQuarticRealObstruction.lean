/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NegativeQuarticRealObstruction

#print axioms MetaMathlibExt.negative_quartic_double_cover_has_no_real_projective_point

-- The affine obstruction cannot be bypassed by going to the projective chart at infinity.
example (x y u : ℚ) (h : MetaMathlibExt.negativeQuarticModel x y u 0) : u = 0 :=
  (MetaMathlibExt.negative_quartic_double_cover_has_no_real_projective_point.{0}.2.1 x y u 0 h).2.2.1
