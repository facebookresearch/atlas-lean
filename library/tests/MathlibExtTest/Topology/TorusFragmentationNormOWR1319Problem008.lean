/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TorusFragmentationNormOWR1319Problem008

/-!
# Tests for the unbounded fragmentation norm on `Diff₀` of the torus
-/

open MathlibExt.Topology.TorusFragmentationNormOWR1319Problem008Wanted
open scoped Manifold ContDiff

namespace MathlibExtTest.Topology.TorusFragmentationNormOWR1319Problem008

/-- Diffeomorphisms of the torus. -/
private abbrev DiffT :=
  Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞

/-- For every `C` some diffeomorphism isotopic to the identity needs more than `C` factors. -/
private theorem exists_not_product (C : ℕ) :
    ∃ f : DiffT, IsIsotopicToId f ∧ ¬ IsProductOfElementary f C := by
  by_contra! h
  exact torusFragmentationBounded_refuted ⟨C, h⟩

/-- The identity is the empty product. -/
private theorem refl_product (C : ℕ) :
    IsProductOfElementary (Diffeomorph.refl torusModel (Circle × Circle) ∞) C :=
  ⟨[], by simp, by simp, rfl⟩

/-- An elementary diffeomorphism is a product of one factor. -/
private theorem product_of_isElementary {f : DiffT} (hf : IsElementary f) :
    IsProductOfElementary f 1 :=
  ⟨[f], by simp, by simpa using hf, rfl⟩

/-- A product of two elementary diffeomorphisms is a product of at most two factors. -/
private theorem product_of_isElementary_pair {f g : DiffT} (hf : IsElementary f)
    (hg : IsElementary g) : IsProductOfElementary (g.trans f) 2 :=
  ⟨[f, g], by simp, by simp [hf, hg], rfl⟩

/-- Some diffeomorphism isotopic to the identity is neither the identity nor supported in a
disc. -/
example : ∃ f : DiffT, IsIsotopicToId f ∧ f ≠ Diffeomorph.refl _ _ _ ∧ ¬ IsElementary f := by
  obtain ⟨f, hf, h⟩ := exists_not_product 1
  exact ⟨f, hf, fun h' => h (h' ▸ refl_product 1), fun h' => h (product_of_isElementary h')⟩

/-- Some diffeomorphism isotopic to the identity is not a composition of two diffeomorphisms
supported in discs. -/
example : ∃ f : DiffT, IsIsotopicToId f ∧
    ∀ g h : DiffT, IsElementary g → IsElementary h → f ≠ h.trans g := by
  obtain ⟨f, hf, h⟩ := exists_not_product 2
  exact ⟨f, hf, fun g k hg hk h' => h (h' ▸ product_of_isElementary_pair hg hk)⟩

/-- The bound fails for a concrete large constant as well. -/
example : ¬ ∀ f : DiffT, IsIsotopicToId f → IsProductOfElementary f 1000 := fun h =>
  torusFragmentationBounded_refuted ⟨1000, h⟩

end MathlibExtTest.Topology.TorusFragmentationNormOWR1319Problem008
