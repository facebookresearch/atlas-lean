/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentation

open MetaMathlibExt MeasureTheory Set

-- Each cut belongs to the gap on its right. The next step uses the odd insertion rule.
example : mallowsRep (1 / 2) 0 = .M ∧ mallowsRep (1 / 2) 1 = .L := by
  norm_num [mallowsRep, mallowsInterval, mallowsChoose, mallowsChild, mallowsInsert, natPairToReal]

example : mallowsRep (2 / 3) 0 = .R := by
  norm_num [mallowsRep, mallowsInterval, mallowsChoose, mallowsInsert, natPairToReal]

-- The empty factor occurs even for a rational input.
example : wordFactorComplexity (mallowsRep 0) 0 = 1 := wordFactorComplexity_zero _

example : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), Irrational x →
    wordFactorComplexity (mallowsRep x) 2 = 9 := by
  filter_upwards [mallowsRep_ae_factorComplexity] with x hx hi
  exact hx hi 2
