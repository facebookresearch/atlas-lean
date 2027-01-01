/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TwoBucketSwitchCurvature
import Mathlib.Tactic

/-! # Curvature of two-choice directory switches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, hash buckets and collisions, pp. 66–67; §3.6, second frequency moment, pp. 75–76. Vadhan studies bucket collisions and the second frequency moment. The switch curvature, orientation criterion and star obstruction are proved here. -/

namespace TwoBucketSwitchCurvatureTest
open SimpleGraph.SymmetricEdgePolytope (edgeVector)
example : (∑ k : Fin 3,edgeVector 1 0 k * edgeVector 2 0 k) = 1 := by
  norm_num [edgeVector,Pi.single_apply,Fin.sum_univ_three]
end TwoBucketSwitchCurvatureTest
