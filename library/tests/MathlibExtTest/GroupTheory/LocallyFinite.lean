/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFinite

@[expose] public section

/-- An involution is an element of order exactly two, by definition. -/
example {G : Type*} [Group G] {g : G} (h : orderOf g = 2) : Group.IsInvolution g := h

/-- Every involution has finite even order. -/
example {G : Type*} [Group G] {g : G} (h : Group.IsInvolution g) : Group.HasEvenOrder g :=
  Group.IsInvolution.hasEvenOrder h

/-- Having even order means finite order together with an even order. -/
example {G : Type*} [Group G] {g : G} (h : Group.HasEvenOrder g) :
    IsOfFinOrder g ∧ Even (orderOf g) := h

/-- Local finiteness pulls back along an injective homomorphism. -/
example {G : Type*} {K : Type*} [Group G] [Group K]
    (hG : Group.IsLocallyFinite G) (f : K →* G) (hf : Function.Injective f) :
    Group.IsLocallyFinite K :=
  Group.IsLocallyFinite.of_injective hG f hf
