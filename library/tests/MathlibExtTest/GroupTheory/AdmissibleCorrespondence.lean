/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.AdmissibleCorrespondence

/-! # Regression tests for the correspondence theorem for groups with operators -/

set_option warningAsError true
set_option linter.style.longLine true

/-- Pulling back: the image of an admissible subgroup containing the kernel is admissible. -/
example {A G G' : Type*} [Group A] [Group G] [Group G'] [MulDistribMulAction A G]
    [MulDistribMulAction A G'] (φ : G →*[A] G') (hφ : Function.Surjective φ) (H : Subgroup G)
    (hH : (φ : G →* G').ker ≤ H) (hadm : H.IsAdmissible A) :
    (H.map (φ : G →* G')).IsAdmissible A :=
  (Subgroup.isAdmissible_iff_isAdmissible_map φ hφ H hH).mp hadm

/-- The identity homomorphism: every subgroup contains the trivial kernel. -/
example {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G] (H : Subgroup G) :
    H.IsAdmissible A ↔
      (H.map ((MulDistribMulActionHom.id A : G →*[A] G) : G →* G)).IsAdmissible A :=
  Subgroup.isAdmissible_iff_isAdmissible_map (MulDistribMulActionHom.id A)
    Function.surjective_id H (by
      intro x hx
      have : x = 1 := hx
      rw [this]
      exact H.one_mem)
