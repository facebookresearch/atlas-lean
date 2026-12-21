/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddFiniteLaurentSquareclassRepresentatives

open MetaMathlibExt

example (k : Type*) [Field k] [Fintype k] (hq : Odd (Fintype.card k)) (u : kˣ)
    (hu : ¬ IsSquare (u : k)) :
    Nat.card ((LaurentSeries k)ˣ ⧸ (powMonoidHom (α := (LaurentSeries k)ˣ) 2).range) = 4 :=
  (odd_finite_laurent_squareclass_representatives k hq u hu).2
