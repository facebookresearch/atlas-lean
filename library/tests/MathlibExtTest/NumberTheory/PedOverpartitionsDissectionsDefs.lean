/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs

open MetaMathlibExt

-- Chan's matrix: a first-column entry, an entry from the recurrence, and the zero row and
-- column of the natural-number indexing.
example : chanCubicMatrix 2 1 = 2 := by decide
example : chanCubicMatrix 4 2 = 18 := by decide
example : chanCubicMatrix 5 1 = 0 := by decide
example : chanCubicMatrix 0 3 = 0 := by decide
example : chanCubicMatrix 3 0 = 0 := by decide

-- The zeroth coefficient vector is the first unit vector, and the second one starts 3, 81, 729.
example : cubicCoeffVector 0 0 = 1 ∧ cubicCoeffVector 0 4 = 0 := by decide
example : cubicCoeffVector 2 1 = 81 := by decide

-- Both partition functions count the empty overpartition once.
example : pedNineNine 0 + pedNineEighteen 0 = 2 := by
  rw [pedNineNine_zero_and_pedNineEighteen_zero.1, pedNineNine_zero_and_pedNineEighteen_zero.2]
  norm_num
