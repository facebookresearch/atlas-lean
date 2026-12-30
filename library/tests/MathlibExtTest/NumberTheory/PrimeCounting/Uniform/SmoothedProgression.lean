/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.SmoothedProgression

open ArithmeticFunction vonMangoldt PerronKernel

#print axioms ArithmeticFunction.vonMangoldt.smoothed_progression

example (x : ℝ) : firstMean (residueClass (1 : ZMod 1)) x = firstMean (vonMangoldt ·) x := by
  unfold firstMean
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [residueClass, Set.indicator_of_mem, Subsingleton.elim (n : ZMod 1) 1]
