/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.TensorResolution

/-!
# The tensor resolution in degrees zero and one

For a presentation of the ideal of a closed immersion, test
surjectivity on stalks of the chain augmentation and vanishing
of degree-one homology.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

variable {X S : Scheme} {r : X ⟶ S} [IsClosedImmersion r]
  {L : S.Modules} {l : L ⟶ SheafOfModules.unit S.ringCatSheaf}
  (h : TensorPresentation r l)

example (x : X) : Function.Surjective ((stalk (r x)).map (h.augmentation.f 0)) := by
  erw [TensorPresentation.augmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  exact TensorPresentation.aug_surjective x L

example : h.complex.ExactAt 1 := by
  have := h.quasiIso_augmentation
  rw [← quasiIsoAt_iff_exactAt' h.augmentation 1 (ChainComplex.exactAt_succ_single_obj _ 0)]
  infer_instance
