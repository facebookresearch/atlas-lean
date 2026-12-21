/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PellEvenCoordinateSquare

open MetaMathlibExt

example : ∃ a b : ℕ, 0<a ∧ 0<b ∧ a^2=1+3*b^2 ∧ 7=a^2+3*b^2 ∧ 4=2*a*b :=
  (pell_even_coordinate_square_iff (by decide : Nat.Prime 3) (by decide) (by decide)
    (by decide) (by decide)).mp ⟨2,rfl⟩
