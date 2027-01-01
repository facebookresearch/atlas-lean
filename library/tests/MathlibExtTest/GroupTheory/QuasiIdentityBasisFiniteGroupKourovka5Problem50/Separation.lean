/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Separation
import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Isotropic
import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Collinear

/-!
# Finite obstruction and refinement tests

The groups of orders 27 and 243 satisfy the same two ambient laws but differ on a quasi-identity.
-/

open MathlibExt.GroupTheory.GroupQuasiIdentityBasis
open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted

private theorem card_heis (n : ℕ) : Nat.card (Heis n) = 3 ^ n * 3 ^ n * 3 := by
  let e : Heis n ≃ ((Fin n → ZMod 3) × (Fin n → ZMod 3)) × ZMod 3 :=
    ⟨fun a => ((a.x, a.y), a.z), fun p => ⟨p.1.1, p.1.2, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

example : Nat.card (Heis 1) = 27 ∧ Nat.card (Heis 2) = 243 := by
  rw [card_heis, card_heis]
  decide

example : Models (↑ambientLaws) (Heis 1) ∧ Models (↑ambientLaws) (Heis 2) ∧
    ∃ q : QuasiIdentity, q.HoldsIn (Heis 1) ∧ ¬ q.HoldsIn (Heis 2) := by
  refine ⟨Heis.models_ambient _, Heis.models_ambient _, ?_⟩
  by_contra! h
  exact Heis.two_not_model_one h
