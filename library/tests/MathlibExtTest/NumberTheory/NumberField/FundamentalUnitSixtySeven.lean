/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.FundamentalUnitSixtySeven

open Pell

example (s : Solution₁ 67) (hx : 1 < s.x) : 48842 ≤ s.x := fundamental_epsilon67.x_le_x hx

#print axioms fundamental_epsilon67
#print axioms units_eq_signed_powers_epsilon67
