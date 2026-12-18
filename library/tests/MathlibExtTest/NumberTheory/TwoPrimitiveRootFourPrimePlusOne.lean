/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoPrimitiveRootFourPrimePlusOne

open MetaMathlibExt

example : orderOf (2 : ZMod 53) = 52 :=
  (two_primitive_root_four_prime_plus_one (p := 53) (q := 13) (by decide) (by decide) rfl).2
