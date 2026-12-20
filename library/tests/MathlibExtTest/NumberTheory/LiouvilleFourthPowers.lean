/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LiouvilleFourthPowers

open MathlibExt.NumberTheory

example (n : ℕ) : ∃ f : Fin 53 → ℕ, ∑ i, (f i)^4 = 6*n+5 :=
  sum_fifty_three_fourth_powers _

#print axioms liouville_biquadrate_identity
#print axioms sum_fifty_three_fourth_powers
