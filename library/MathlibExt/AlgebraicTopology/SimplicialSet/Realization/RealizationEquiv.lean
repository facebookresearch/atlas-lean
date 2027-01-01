/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.PathLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Maps of simplicial sets realizing to homotopy equivalences

The maps of simplicial sets whose geometric realization is a homotopy equivalence satisfy the
two-out-of-three property, and the monomorphisms among them are the monomorphisms with the left
lifting property against the singular simplicial maps of all Hurewicz fibrations.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MorphismProperty

namespace SSet

/-- The map of simplicial sets `f` realizes to a homotopy equivalence: its geometric realization is
the map underlying a homotopy equivalence. -/
def RealizationEquiv {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv (toTop.obj X) (toTop.obj Y), e.toFun = (toTop.map f).hom

namespace RealizationEquiv

variable {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- A map of simplicial sets which has the left lifting property against the singular simplicial
maps of all Hurewicz fibrations realizes to a homotopy equivalence. -/
lemma of_llp (h : hurewiczSing.llp f) : RealizationEquiv f := by
  obtain ⟨r, D, hr, -⟩ := isStrongRetract_of_llp h
  exact ⟨⟨(toTop.map f).hom, r.hom, by
    rw [show r.hom.comp (toTop.map f).hom = .id _ from ContinuousMap.ext hr], ⟨D.symm⟩⟩, rfl⟩

/-- A monomorphism of simplicial sets which realizes to a homotopy equivalence has the left lifting
property against the singular simplicial maps of all Hurewicz fibrations. -/
lemma llp [Mono f] (h : RealizationEquiv f) : hurewiczSing.llp f :=
  llp_of_mono_of_homotopyEquiv f h.choose h.choose_spec

/-- An isomorphism of simplicial sets realizes to a homotopy equivalence. -/
lemma of_isIso (f : X ⟶ Y) [IsIso f] : RealizationEquiv f :=
  of_llp (MorphismProperty.of_isIso _ f)

/-- If `f` and `g` realize to homotopy equivalences, then so does `f ≫ g`. -/
lemma comp (hf : RealizationEquiv f) (hg : RealizationEquiv g) : RealizationEquiv (f ≫ g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a.trans b, by rw [Functor.map_comp, TopCat.hom_comp, ← ha, ← hb]; rfl⟩

/-- If `f` and `f ≫ g` realize to homotopy equivalences, then so does `g`. -/
lemma of_comp_left (hf : RealizationEquiv f) (hfg : RealizationEquiv (f ≫ g)) :
    RealizationEquiv g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨c, hc⟩ := hfg
  let G := (toTop.map g).hom
  have h : c.toFun = G.comp a.toFun := by rw [hc, ha, Functor.map_comp, TopCat.hom_comp]
  have h1 : G.Homotopic (c.toFun.comp a.invFun) := by
    rw [h, ContinuousMap.comp_assoc]
    simpa using ContinuousMap.Homotopic.comp (.refl G) a.right_inv.symm
  refine ⟨⟨G, a.toFun.comp c.invFun, ?_, ?_⟩, rfl⟩
  · refine (ContinuousMap.Homotopic.comp (.refl _) h1).trans ?_
    rw [ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc c.invFun]
    refine (ContinuousMap.Homotopic.comp (.refl _) (.comp c.left_inv (.refl _))).trans ?_
    simpa using a.right_inv
  · rw [← ContinuousMap.comp_assoc, ← h]
    exact c.right_inv

/-- If `g` and `f ≫ g` realize to homotopy equivalences, then so does `f`. -/
lemma of_comp_right (hg : RealizationEquiv g) (hfg : RealizationEquiv (f ≫ g)) :
    RealizationEquiv f := by
  obtain ⟨b, hb⟩ := hg
  obtain ⟨c, hc⟩ := hfg
  let F := (toTop.map f).hom
  have h : c.toFun = b.toFun.comp F := by rw [hc, hb, Functor.map_comp, TopCat.hom_comp]
  have h1 : F.Homotopic (b.invFun.comp c.toFun) := by
    rw [h, ← ContinuousMap.comp_assoc]
    simpa using ContinuousMap.Homotopic.comp b.left_inv.symm (.refl F)
  refine ⟨⟨F, c.invFun.comp b.toFun, ?_, ?_⟩, rfl⟩
  · rw [ContinuousMap.comp_assoc, ← h]
    exact c.left_inv
  · refine (ContinuousMap.Homotopic.comp h1 (.refl _)).trans ?_
    rw [ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc c.toFun]
    refine (ContinuousMap.Homotopic.comp (.refl _) (.comp c.right_inv (.refl _))).trans ?_
    simpa using b.left_inv

end RealizationEquiv

namespace Subcomplex

variable {E : SSet.{u}}

/-- Let `V`, `A` and `S` be subcomplexes of a simplicial set with `V` contained in `A` and in `S`.
If the inclusions of `V` in `A`, in `S` and in the intersection of `A` and `S` realize to homotopy
equivalences, then so does the inclusion of `V` in the union of `A` and `S`. -/
lemma realizationEquiv_sup {V A S : E.Subcomplex} (hA : V ≤ A) (hS : V ≤ S)
    (h₁ : RealizationEquiv (homOfLE hA)) (h₂ : RealizationEquiv (homOfLE hS))
    (h₃ : RealizationEquiv (homOfLE (le_inf hA hS))) :
    RealizationEquiv (homOfLE (hA.trans (le_sup_left (b := S)))) := by
  have h₄ : RealizationEquiv (homOfLE (inf_le_right : A ⊓ S ≤ S)) := h₃.of_comp_left h₂
  have sq : BicartSq (A ⊓ S) S A (A ⊔ S) := ⟨sup_comm _ _, inf_comm _ _⟩
  exact h₁.comp (.of_llp (MorphismProperty.of_isPushout sq.isPushout.flip h₄.llp))

end Subcomplex

end SSet
