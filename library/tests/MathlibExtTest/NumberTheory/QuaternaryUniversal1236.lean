/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternaryUniversal1236

open MetaMathlibExt

example : ∃ x y z t : ℤ, 15 = x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 6 * t ^ 2 :=
  quaternary_universal_1236 15
