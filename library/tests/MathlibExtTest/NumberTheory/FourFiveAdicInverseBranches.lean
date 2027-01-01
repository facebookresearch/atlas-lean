/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourFiveAdicInverseBranches

open MetaMathlibExt

example : conradFiveAdicCubicMap ((132, 403) : ZMod 625 × ZMod 625) = 0 :=
  (four_five_adic_roots_mod_625 _).mpr (Or.inr (Or.inr (Or.inl rfl)))

example : conradFiveAdicCubicMap ((133, 257) : ZMod 625 × ZMod 625) = 0 :=
  (four_five_adic_roots_mod_625 _).mpr (Or.inr (Or.inr (Or.inr rfl)))
