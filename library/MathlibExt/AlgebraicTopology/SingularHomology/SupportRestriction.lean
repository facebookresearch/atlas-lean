/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.TopPair
public import MathlibExt.Topology.Category.TopCat.Subspace
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Restriction along an inclusion of supports

The inclusion of complement pairs is independent of the coefficients and grading of the
homology functor applied to it.
-/

open CategoryTheory Set

namespace AlgebraicTopology.SupportRestriction

universe u v

variable {X : TopCat.{u}}

-- The ambient space stays fixed; the complements are included in the opposite direction.
public noncomputable abbrev pair {K L : Set X} (h : K ⊆ L) :
    TopPair.ofSubset (X := X) Lᶜ ⟶ TopPair.ofSubset Kᶜ :=
  TopPair.ofHom (𝟙 X) (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr h)) rfl

public theorem map_comp_apply (F : TopPair.{u} ⥤ AddCommGrpCat.{v}) {J K L : Set X}
    (h : J ⊆ K) (k : K ⊆ L) (x : F.obj (TopPair.ofSubset Lᶜ)) :
    F.map (pair h) (F.map (pair k) x) = F.map (pair (h.trans k)) x :=
  ConcreteCategory.congr_hom (F.map_comp (pair k) (pair h)).symm x

end AlgebraicTopology.SupportRestriction
