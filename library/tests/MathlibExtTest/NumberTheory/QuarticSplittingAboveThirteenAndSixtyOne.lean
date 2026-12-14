/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuarticSplittingAboveThirteenAndSixtyOne

import Mathlib

open MetaMathlibExt

example (y : ZMod 937) : y ^ 2 ≠ 465 ∧ y ^ 2 ≠ 518 :=
  quartic_splitting_above_thirteen_and_sixty_one.2.2.2.2.2.2.2 y
