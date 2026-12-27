/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WeightTwentyFourHeckeLinesAtTwoAndThree
meta import MathlibExt.NumberTheory.WeightTwentyFourHeckeLinesAtTwoAndThree

open MetaMathlibExt.ZagierHeckeLines

-- The first coefficients of the two basis forms: q + 696q² + … and q² - 48q³ + ….
#guard A 1 == 1
#guard A 2 == 696
#guard B 2 == 1
#guard B 3 == -48
-- One Hecke coefficient: the coefficient of q in T₂A.
#guard hecke 2 1 A == 696
-- Moduli at a 2-adic and a 3-adic index.
#guard modN 3 == 16
#guard modN 12 == 3
-- A root modulo 2⁷ with two lifts modulo 2⁸.
#guard rootAt (modN 6) 0
#guard lifts 6 0 == 2

#print axioms MetaMathlibExt.simultaneous_hecke_lines_in_weight_twenty_four_at_two_and_three
