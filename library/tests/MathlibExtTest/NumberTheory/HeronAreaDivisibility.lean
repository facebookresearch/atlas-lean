/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HeronAreaDivisibility

open MathlibExt.NumberTheory

example : (2 : ℤ) ∣ 13 + 14 + 15 ∧ (6 : ℤ) ∣ 84 :=
  heron_perimeter_area_dvd (a := 13) (b := 14) (c := 15) (K := 84) (by decide)

#print axioms heron_perimeter_area_dvd
