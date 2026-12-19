/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PadicThreeModFourQuaternaryAnisotropy

open MetaMathlibExt

example (x y z w : ℚ_[3]) (h : x ^ 2 + y ^ 2 + 3 * z ^ 2 + 3 * w ^ 2 = 0) : z = 0 :=
  (padic_three_mod_four_quaternary_anisotropy 3 (by decide) x y z w (by simpa using h)).2.2.1
