/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnnularFrobeniusPoints
import Batteries.Tactic.Lint

/-! # Tests for Frobenius on equal-characteristic annular points -/

open MathlibExt.AlgebraicGeometry.AffineAdicSpectra
open MathlibExt.AlgebraicGeometry.EqualCharacteristicCoefficientModels
open MathlibExt.AlgebraicGeometry.EqualCharacteristicFFRingModels
open WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Fintype k]
  (C : ResidueData p k) (S : Base p k C)

-- A basic comparison with t after pullback compares the q-th power of the original coefficient.
example (x : Y p k C S) (a : S.pair.plus) :
    ((annularFrobeniusPoints p k C S).homeomorph x).val.val.relation.vle
      (baseCoefficient p k C S a) (prime p k C S) ↔
    x.val.val.relation.vle (baseCoefficient p k C S (a ^ Nat.card k)) (prime p k C S) := by
  rw [(annularFrobeniusPoints p k C S).normalized]
  change x.val.val.relation.vle (frobenius p k C S (baseCoefficient p k C S a))
    (frobenius p k C S (prime p k C S)) ↔ _
  rw [frobenius_baseCoefficient, frobenius_prime]

-- The inverse homeomorphism pulls back along the inverse ring map, not along Frobenius again.
example (x : Y p k C S) :
    ((annularFrobeniusPoints p k C S).homeomorph.symm x).val.val =
      comap (frobenius p k C S).symm.toRingHom x.val.val := by
  let F := annularFrobeniusPoints p k C S
  obtain ⟨y, rfl⟩ := F.homeomorph.surjective x
  change (F.homeomorph.symm (F.homeomorph y)).val.val = _
  rw [F.homeomorph.symm_apply_apply, F.normalized, ← comap_comp,
    RingEquiv.toRingHom_comp_symm_toRingHom, comap_id]

#print axioms WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels.annularFrobeniusPoints
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.AnnularFrobeniusPoints
