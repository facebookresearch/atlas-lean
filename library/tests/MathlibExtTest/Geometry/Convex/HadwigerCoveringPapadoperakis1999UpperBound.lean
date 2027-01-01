/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.CubeCovering
import MathlibExt.Geometry.Convex.HadwigerCoveringPapadoperakis1999UpperBound

namespace MathlibExtTest.Geometry.Convex.HadwigerCoveringPapadoperakis1999UpperBound

open ConvexCovering

example : CoveredByInteriorTranslates (coordinateCube 3) 16 :=
  papadoperakis1999UpperBound _ (coordinateCube_isConvexBody 3)

end MathlibExtTest.Geometry.Convex.HadwigerCoveringPapadoperakis1999UpperBound
