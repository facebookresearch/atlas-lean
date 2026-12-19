/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusSixtyEightFormComposition

open MetaMathlibExt BinaryQuadraticForm

example : IsGaussReduced 3 (-2) 6 ∧ discrim (3 : ℤ) (-2) 6 = -68 :=
  (minus_sixty_eight_reduced_form_composition.1 3 (-2) 6).mpr ⟨3, rfl⟩
