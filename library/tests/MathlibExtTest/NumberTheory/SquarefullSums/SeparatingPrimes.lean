/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.SeparatingPrimes

/-!
# Separating the radicands 5 and 13
-/

open MathlibExt.NumberTheory.SquarefullSums

example : Rich {q | Split 5 q ∧ ¬Split 13 q} :=
  rich_difference (by decide) (by decide) (by decide) (by decide) (by decide)

example : Rich {q | Split 13 q ∧ ¬Split 5 q} :=
  rich_difference (by decide) (by decide) (by decide) (by decide) (by decide)
