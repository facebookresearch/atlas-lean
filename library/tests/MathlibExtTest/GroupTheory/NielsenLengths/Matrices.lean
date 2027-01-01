/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Matrices

/-!
# Leading diagonal entries of the integer contractions
-/

namespace MathlibExt.NielsenLengths.Evaluator.Matrices

example : (contraction oneEven).head?.map Prod.fst = some 242710722608456733 := by
  decide +kernel

example : (contraction twoEven).head?.map Prod.fst = some 224610558799625560 := by
  decide +kernel

example : (contraction twoMixed).head?.map Prod.fst = some 475237305103240996 := by
  decide +kernel

example : (contraction twoOdd).head?.map Prod.fst = some 215082655333890668 := by
  decide +kernel

example : (contraction threeEven).head?.map Prod.fst = some 41322130344551396 := by
  decide +kernel

example : (contraction threeOne).head?.map Prod.fst = some 128457898599073124 := by
  decide +kernel

example : (contraction threeTwo).head?.map Prod.fst = some 122823899759160684 := by
  decide +kernel

example : (contraction threeOdd).head?.map Prod.fst = some 42969369446486968 := by
  decide +kernel

end MathlibExt.NielsenLengths.Evaluator.Matrices
