/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedFormsMinusThirtyOne

open MetaMathlibExt BinaryQuadraticForm

example : ¬ IsGaussReduced 1 (-1) 8 := by
  intro h
  have := (minus_thirty_one_reduced_forms 1 (-1) 8).1 ⟨h,by decide⟩
  norm_num at this
