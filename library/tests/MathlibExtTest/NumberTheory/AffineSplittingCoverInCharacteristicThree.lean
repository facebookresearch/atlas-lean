/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AffineSplittingCoverInCharacteristicThree

open IntermediateField Module MetaMathlibExt

example (F : Type*) [Field F] [CharP F 3] :
    finrank F⟮-(((RatFunc.X : RatFunc F)^3-RatFunc.X)⁻¹)^2⟯ (RatFunc F) = 6 :=
  (the_affine_splitting_cover_of_the_generic_cubic_in_characteristic_three F).1
