/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MixedRadicalsCharacteristicTwo

open Polynomial IntermediateField MetaMathlibExt
open scoped IntermediateField

example (E : Type*) [Field E] [Algebra (RatFunc (ZMod 2)) E] (a : E)
    (h : a ^ 6 = algebraMap (RatFunc (ZMod 2)) E RatFunc.X) :
    IsSeparable (RatFunc (ZMod 2)) (a ^ 2) :=
  (mixed_radicals_in_characteristic_two E a h).2.2.1
