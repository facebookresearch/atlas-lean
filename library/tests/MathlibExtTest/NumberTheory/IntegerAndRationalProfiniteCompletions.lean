/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegerAndRationalProfiniteCompletions

#print axioms MathlibExt.NumberTheory.integer_and_rational_profinite_completion_maps

example : ¬Function.Surjective (ProfiniteAddGrp.ProfiniteCompletion.etaFn (AddGrpCat.of ℤ)) :=
  MathlibExt.NumberTheory.integer_and_rational_profinite_completion_maps.2.2.1
