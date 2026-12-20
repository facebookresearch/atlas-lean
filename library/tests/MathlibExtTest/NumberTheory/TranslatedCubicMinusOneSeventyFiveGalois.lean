/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TranslatedCubicMinusOneSeventyFiveGalois

open Polynomial MetaMathlibExt

example : Fintype.card ((X ^ 3 + 3 * X ^ 2 - 2 * X + 1 : ℚ[X]).rootSet ℂ) = 3 :=
  translated_cubic_minus_one_seventy_five_galois.2.2.2.2.1
