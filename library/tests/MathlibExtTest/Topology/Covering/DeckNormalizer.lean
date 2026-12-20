/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.DeckNormalizer

open Set

noncomputable section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  [PathConnectedSpace E] [LocallyPathConnectedSpace X]
  (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x})

private abbrev H := (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range
private abbrev N : Subgroup (FundamentalGroup X x) := Subgroup.normalizer (H hp e)

-- The inverse coset acts by lifting the loop itself, not its inverse.
example (γ : N hp e) :
    hp.normalizerQuotientMulEquivDeck e (QuotientGroup.mk γ⁻¹) • (e : E) =
      hp.monodromy (γ : FundamentalGroup X x).asHom e := by
  rw [hp.normalizerQuotientMulEquivDeck_mk_smul]
  change (hp.monodromy ((γ : FundamentalGroup X x)⁻¹⁻¹).asHom e : E) = _
  rw [inv_inv]

-- A self-normalizing image subgroup gives no nonidentity deck transformations.
example (h : N hp e = H hp e) : Subsingleton (deck p) := by
  have : Subsingleton ((N hp e) ⧸ (H hp e).subgroupOf (N hp e)) :=
    QuotientGroup.subsingleton_iff.mpr (Subgroup.subgroupOf_eq_top.mpr h.le)
  exact (hp.normalizerQuotientMulEquivDeck e).toEquiv.symm.subsingleton
