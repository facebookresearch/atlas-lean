/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50
import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Heisenberg
import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Nonindependence

/-!
# A finite witness and a consequence of the nonindependence theorem

For the group supplied by the theorem, every basis has a redundant member. The group of order
$27$ realizes the same conclusion. No bound on the arity or size of a putative basis is assumed.
-/

open MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50Wanted
open MathlibExt.GroupTheory.GroupQuasiIdentityBasis
open MathlibExt.GroupTheory.GroupLawsShared
open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted

example : ∃ (G : Type) (_ : Group G) (_ : Finite G), ∀ B : Set QuasiIdentity,
    (∀ q, QuasiIdentityConsequence B q ↔ q.HoldsIn G) →
    ∃ b ∈ B, QuasiIdentityConsequence (B \ {b}) b := by
  classical
  obtain ⟨G, instG, finG, hn⟩ := existsFiniteGroupQuasiIdentitiesNoIndependentBasis_holds
  refine ⟨G, instG, finG, fun B hb => ?_⟩
  by_contra! hi
  exact hn ⟨B, hb, hi⟩

example : Finite (Heis 1) ∧ ¬ HasIndependentQuasiIdentityBasis (Heis 1) :=
  ⟨inferInstance, heisenberg_not_independent⟩
