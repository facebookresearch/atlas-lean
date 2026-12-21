/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.WeightOneCuspidalAssembly

open MetaMathlibExt.WeightOneCuspidalAssembly

/-- A prime `p ∤ N` other than `ℓ` does not divide `Nℓ`: `3 ∤ 5 · 2`. -/
example : ¬3 ∣ 5 * 2 :=
  not_dvd_mul_of_ne Nat.prime_three Nat.prime_two (by norm_num) (by norm_num)

/-- The lifting step for finite groups holds. -/
example : MetaMathlibExt.WeightOneLiftOverCompletion.FiniteGroupRepLift := finiteGroupRepLift
