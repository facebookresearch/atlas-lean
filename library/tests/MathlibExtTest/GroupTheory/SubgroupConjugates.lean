/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Fintype.Perm
import MathlibExt.GroupTheory.SubgroupConjugates

/-! The conjugate assigned to a coset, and a cardinality check for a normal subgroup. -/

open scoped Pointwise

namespace SubgroupConjugatesTest

private abbrev S3 := Equiv.Perm (Fin 3)
private def s : S3 := Equiv.swap 0 1
private def g : S3 := Equiv.swap 0 1 * Equiv.swap 1 2
private def H : Subgroup S3 := Subgroup.zpowers s

private theorem s_mem_H : s ∈ H := Subgroup.mem_zpowers s

-- The cycle takes the generator of `H` to a transposition that moves 2.
example : g * s * g⁻¹ ∈
    (H.normalizerCosetsEquivConjugates (QuotientGroup.mk g) : Subgroup S3) := by
  rw [Subgroup.normalizerCosetsEquivConjugates_mk, ← ConjAct.toConjAct_smul]
  exact Subgroup.smul_mem_pointwise_smul s (ConjAct.toConjAct g) H s_mem_H

-- `H` fixes 2, so the cosets of `g` and 1 give different subgroups.
example : (H.normalizerCosetsEquivConjugates (QuotientGroup.mk g) : Subgroup S3) ≠ H := by
  intro h
  have le : H ≤ MulAction.stabilizer S3 (2 : Fin 3) := Subgroup.zpowers_le.mpr (by decide)
  have hs : g * s * g⁻¹ ∈ H := by
    rw [← h, Subgroup.normalizerCosetsEquivConjugates_mk, ← ConjAct.toConjAct_smul]
    exact Subgroup.smul_mem_pointwise_smul s (ConjAct.toConjAct g) H s_mem_H
  exact (by decide : (g * s * g⁻¹) 2 ≠ 2) (MulAction.mem_stabilizer_iff.mp (le hs))

example : Nat.card ((⊤ : Subgroup S3).conjugateSubgroups) = 1 := by
  rw [Nat.card_congr (⊤ : Subgroup S3).normalizerCosetsEquivConjugates.symm,
    Subgroup.normalizer_eq_top (H := (⊤ : Subgroup S3))]
  exact Subgroup.index_top

end SubgroupConjugatesTest
