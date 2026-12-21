/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.RegularPowerProfiles

/-! # Conditions on exponents and the zeroth power -/

variable {α : Type*} {L : Language α} (h : L.IsRegular)

example : Language.IsRegular {w : List α | ∀ k : ℕ, ((FreeMonoid.ofList w) ^ k).toList ∈ L} :=
  Cslib.Language.IsRegular.power_profile h {S | ∀ k, k ∈ S}

example : Language.IsRegular {w : List α | Set.Infinite {k : ℕ |
    ((FreeMonoid.ofList w) ^ k).toList ∈ L}} :=
  Cslib.Language.IsRegular.power_profile h {S | S.Infinite}

example : Language.IsRegular {w : List α | Set.Finite {k : ℕ |
    ((FreeMonoid.ofList w) ^ k).toList ∈ L}} :=
  Cslib.Language.IsRegular.power_profile h {S | S.Finite}

example (w : List α) : (∃ k ∈ ({0} : Set ℕ), ((FreeMonoid.ofList w) ^ k).toList ∈ L) ↔ [] ∈ L := by
  simp
