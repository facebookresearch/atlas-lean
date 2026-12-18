/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliThirtySevenUniqueEvenIndex

open MetaMathlibExt

example : (37 : ℤ) ∣ (bernoulli 32).num :=
  (bernoulli_thirty_seven_unique_even_index 16 (by decide) (by decide)).2 rfl
