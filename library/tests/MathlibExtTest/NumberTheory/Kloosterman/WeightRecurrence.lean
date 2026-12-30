/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.WeightRecurrence

/-! # The recurrence at the cubic extension of the binary field -/

open MetaMathlibExt.Kloosterman Finset

noncomputable local instance (j : ℕ) : Fintype (GaloisField 2 (j + 1)) :=
  Fintype.ofFinite _

example (ψ : AddChar (ZMod 2) ℂ) (hψ : Function.Injective ψ) :
    let S (j : ℕ) := ∑ x : GaloisField 2 (j + 1), weight ψ 1 1 (orbitPoly (ZMod 2) x)
    S 2 + complete ψ 1 1 * S 1 + 2 * S 0 = 0 := by
  intro S
  have h := weight_recurrence ψ 1 1 (fun j ↦ GaloisField 2 (j + 1)) hψ one_ne_zero
    one_ne_zero (fun j ↦ GaloisField.finrank _ (Nat.succ_ne_zero j)) S (fun _ ↦ rfl)
  simpa using h.2.2 0
