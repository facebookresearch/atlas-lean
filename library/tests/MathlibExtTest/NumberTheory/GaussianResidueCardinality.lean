/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianResidueCardinality

example : Nat.card (GaussianInt ⧸ Ideal.span {(⟨3, 4⟩ : GaussianInt)}) = 25 := by
  exact GaussianInt.card_quotient_span ⟨3, 4⟩
