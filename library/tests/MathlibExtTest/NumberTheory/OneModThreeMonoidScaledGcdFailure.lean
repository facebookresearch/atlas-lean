/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OneModThreeMonoidScaledGcdFailure

open MetaMathlibExt

example (d : oneModThreeMonoid) (h : d ∣ ⟨4, rfl⟩) (h' : d ∣ ⟨10, rfl⟩) : d = 1 :=
  (one_mod_three_monoid_scaled_gcd_failure.1 d).mp ⟨h, h'⟩
