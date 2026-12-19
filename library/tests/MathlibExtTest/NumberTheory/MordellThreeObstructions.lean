/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MordellThreeObstructions

open MetaMathlibExt

example : ¬ ∃ x y : ℤ, y ^ 2 = x ^ 3 + 7 := fun ⟨x, y, h⟩ ↦ mordell_add_seven_ne x y h
example : ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 - 5 := mordell_sub_five_ne
example : ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 + 11 := mordell_add_eleven_ne
