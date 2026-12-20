/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ResidualFamilyZMod

open MetaMathlibExt.ResidualFamily

-- A ring homomorphism from `ZMod 7` to itself is bijective.
example (ψ : ZMod 7 →+* ZMod 7) : Function.Bijective ψ :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  bijective_toZMod ψ
