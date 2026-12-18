/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.ThreeClassNumberTables

open MetaMathlibExt

example : (3, -2, 5) ∈ reducedFormsOfDiscriminant (-56) := by
  rw [reducedForms_neg20_neg56_neg260.2.1]; decide

example : (9, -8, 9) ∉ reducedFormsOfDiscriminant (-260) := by
  rw [reducedForms_neg20_neg56_neg260.2.2.1]; decide
