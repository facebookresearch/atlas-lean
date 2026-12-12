/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`Mathlib/Topology/Gluing.lean` (Mathlib):
Repository: https://github.com/leanprover-community/mathlib4
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Copyright (c) 2021 Andrew Yang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Andrew Yang
-/
module

public import Mathlib.CategoryTheory.GlueData
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import MathlibExt.CategoryTheory.GlueData.Basic

/-!
# Effective gluing of ordinary monic gluing data in types

For `D : GlueData (Type w)`, the overlap maps define an equivalence relation on
`Σ i, D.U i`. Its quotient is a gluing colimit. Every selected multicoequalizer is
isomorphic to that quotient, its chart maps are injective, and each prescribed overlap
is the pullback of the two chart maps. Empty chart families are allowed.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.GlueData

open Limits

universe w

variable (D : GlueData (Type w))

/-- For `D : GlueData (Type w)`, chart points `a b : Σ i, D.U i` are related precisely
when there is `x : D.V (a.1, b.1)` with `D.f a.1 b.1 x = a.2` and
`D.f b.1 a.1 (D.t a.1 b.1 x) = b.2`. -/
def typesRelation (a b : Σ i, D.U i) : Prop :=
  ∃ x : D.V (a.1, b.1), D.f a.1 b.1 x = a.2 ∧ D.f b.1 a.1 (D.t a.1 b.1 x) = b.2

/-- For `D : GlueData (Type w)`, `D.typesRelation` on `Σ i, D.U i` is reflexive,
symmetric and transitive. The diagonal isomorphisms, inverse transitions, monic overlap
maps, overlap pullbacks and cocycle laws are those in `D`. -/
theorem typesRelation_equivalence : _root_.Equivalence D.typesRelation := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    refine ⟨inv (D.f a.1 a.1) a.2, IsIso.inv_hom_id_apply (D.f a.1 a.1) a.2, ?_⟩
    simpa only [D.t_id, ConcreteCategory.id_apply] using
      IsIso.inv_hom_id_apply (D.f a.1 a.1) a.2
  · intro a b h
    obtain ⟨x, hx, hy⟩ := h
    refine ⟨D.t a.1 b.1 x, hy, ?_⟩
    exact (congrArg (D.f a.1 b.1) (D.t_inv_apply a.1 b.1 x)).trans hx
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ ⟨x, hx, hxb⟩ ⟨y, hyb, hy⟩
    let p : Types.PullbackObj (D.f j i) (D.f j k) :=
      ⟨⟨D.t i j x, y⟩, hxb.trans hyb.symm⟩
    let z := (Types.pullbackIsoPullback (D.f j i) (D.f j k)).inv p
    have hz₁ := ConcreteCategory.congr_hom
      (Types.pullbackIsoPullback_inv_fst (D.f j i) (D.f j k)) p
    have hz₂ := ConcreteCategory.congr_hom
      (Types.pullbackIsoPullback_inv_snd (D.f j i) (D.f j k)) p
    change pullback.fst (D.f j i) (D.f j k) z = D.t i j x at hz₁
    change pullback.snd (D.f j i) (D.f j k) z = y at hz₂
    let q := pullback.fst (D.f i k) (D.f i j) (D.t' j i k z)
    have h₁ := ConcreteCategory.congr_hom (D.tripleFirst_image i j k) z
    have h₂ := ConcreteCategory.congr_hom (D.tripleSecond_image i j k) z
    change D.f i k q = D.f i j (D.t j i (pullback.fst (D.f j i) (D.f j k) z)) at h₁
    change D.f k i (D.t i k q) =
      D.f k j (D.t j k (pullback.snd (D.f j i) (D.f j k) z)) at h₂
    have hback : D.t j i (pullback.fst (D.f j i) (D.f j k) z) = x :=
      (congrArg (D.t j i) hz₁).trans (D.t_inv_apply i j x)
    exact ⟨q, (h₁.trans (congrArg (D.f i j) hback)).trans hx,
      (h₂.trans (congrArg (fun y ↦ D.f k j (D.t j k y)) hz₂)).trans hy⟩

/-- For `D : GlueData (Type w)`, the setoid on `Σ i, D.U i` whose relation is
`D.typesRelation` and whose equivalence laws are `D.typesRelation_equivalence`. -/
def typesSetoid : Setoid (Σ i, D.U i) where
  r := D.typesRelation
  iseqv := D.typesRelation_equivalence

/-- For `D : GlueData (Type w)`, the type `Quotient D.typesSetoid` of chart points
modulo the prescribed overlap relation. -/
def typesQuotient := Quotient D.typesSetoid

/-- For `D : GlueData (Type w)` and `i : D.J`, the map
`D.U i ⟶ D.typesQuotient` taking `x` to `Quotient.mk D.typesSetoid ⟨i, x⟩`. -/
def typesQuotientChart (i : D.J) : D.U i ⟶ D.typesQuotient :=
  TypeCat.ofHom (fun x ↦ Quotient.mk D.typesSetoid ⟨i, x⟩)

/-- For `D : GlueData (Type w)`, the multicofork on `D.diagram` with vertex
`D.typesQuotient`, legs `D.typesQuotientChart i`, and compatibility equations
`D.f i j ≫ chart i = D.t i j ≫ D.f j i ≫ chart j`. -/
def typesQuotientCocone : Multicofork D.diagram :=
  Multicofork.ofπ D.diagram D.typesQuotient D.typesQuotientChart (by
    rintro ⟨i, j⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact Quotient.sound ⟨x, rfl, rfl⟩)

/-- For `D : GlueData (Type w)` and a compatible multicofork `E : Multicofork D.diagram`,
the map `D.typesQuotient ⟶ E.pt` taking `[⟨i, x⟩]` to `E.π i x`. -/
def typesQuotientDesc (E : Multicofork D.diagram) : D.typesQuotient ⟶ E.pt :=
  TypeCat.ofHom (Quotient.lift (fun a : Σ i, D.U i ↦ E.π a.1 a.2) (by
    intro a b h
    obtain ⟨x, hx, hy⟩ := h
    rw [← hx, ← hy]
    exact ConcreteCategory.congr_hom (E.condition ⟨a.1, b.1⟩) x))

/-- For `D : GlueData (Type w)`, `D.typesQuotientCocone` is colimiting. For each
multicofork `E`, its unique descent map is `D.typesQuotientDesc E`, with
`D.typesQuotientChart i ≫ D.typesQuotientDesc E = E.π i` for every `i`. -/
def typesQuotientCoconeIsColimit : IsColimit D.typesQuotientCocone :=
  Multicofork.IsColimit.mk D.typesQuotientCocone (fun E ↦ D.typesQuotientDesc E)
    (by
      intro E i
      apply ConcreteCategory.hom_ext
      intro x
      rfl)
    (by
      intro E m hm
      apply ConcreteCategory.hom_ext
      intro q
      refine Quotient.inductionOn q ?_
      intro a
      exact ConcreteCategory.congr_hom (hm a.1) a.2)

variable [HasMulticoequalizer D.diagram]

/-- For `D : GlueData (Type w)` and the selected `[HasMulticoequalizer D.diagram]`,
the isomorphism `D.glued ≅ D.typesQuotient` whose hom takes `D.ι i x` to `[⟨i, x⟩]`
and whose inverse takes `[⟨i, x⟩]` to `D.ι i x`. -/
def typesGluedQuotientIso : D.glued ≅ D.typesQuotient :=
  (colimit.isColimit D.diagram.multispan).coconePointUniqueUpToIso
    D.typesQuotientCoconeIsColimit

/-- For `D : GlueData (Type w)`, the selected `[HasMulticoequalizer D.diagram]` and
`i : D.J`, `D.ι i ≫ D.typesGluedQuotientIso.hom = D.typesQuotientChart i`. -/
@[reassoc (attr := simp)]
theorem ι_typesGluedQuotientIso_hom (i : D.J) :
    D.ι i ≫ D.typesGluedQuotientIso.hom = D.typesQuotientChart i :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit D.diagram.multispan)
    D.typesQuotientCoconeIsColimit (.right i)

/-- For `D : GlueData (Type w)`, the selected `[HasMulticoequalizer D.diagram]` and
`i : D.J`, `D.typesQuotientChart i ≫ D.typesGluedQuotientIso.inv = D.ι i`. -/
@[reassoc (attr := simp)]
theorem typesQuotientChart_typesGluedQuotientIso_inv (i : D.J) :
    D.typesQuotientChart i ≫ D.typesGluedQuotientIso.inv = D.ι i := by
  rw [Iso.comp_inv_eq]
  exact (D.ι_typesGluedQuotientIso_hom i).symm

/-- For `D : GlueData (Type w)`, the selected `[HasMulticoequalizer D.diagram]`,
`i j : D.J`, `x : D.U i` and `y : D.U j`, `D.ι i x = D.ι j y` if and only if there is
`z : D.V (i, j)` with `D.f i j z = x` and `D.f j i (D.t i j z) = y`. -/
theorem types_ι_eq_iff_relation (i j : D.J) (x : D.U i) (y : D.U j) :
    D.ι i x = D.ι j y ↔ D.typesRelation ⟨i, x⟩ ⟨j, y⟩ := by
  have hi := ConcreteCategory.congr_hom (D.ι_typesGluedQuotientIso_hom i) x
  have hj := ConcreteCategory.congr_hom (D.ι_typesGluedQuotientIso_hom j) y
  constructor
  · intro h
    have he := congrArg D.typesGluedQuotientIso.hom h
    exact Quotient.exact (hi.symm.trans (he.trans hj))
  · intro h
    have he : D.typesQuotientChart i x = D.typesQuotientChart j y := Quotient.sound h
    exact ((isIso_iff_bijective D.typesGluedQuotientIso.hom).mp inferInstance).1
      (hi.trans (he.trans hj.symm))

/-- For `D : GlueData (Type w)`, the selected `[HasMulticoequalizer D.diagram]` and
`i : D.J`, the canonical chart map `D.ι i : D.U i ⟶ D.glued` is monic. -/
instance types_ι_mono (i : D.J) : Mono (D.ι i) := by
  rw [mono_iff_injective]
  intro x y h
  obtain ⟨z, hx, hy⟩ := (D.types_ι_eq_iff_relation i i x y).mp h
  have hy' : D.f i i z = y := by
    simpa only [D.t_id, ConcreteCategory.id_apply] using hy
  exact hx.symm.trans hy'

/-- For `D : GlueData (Type w)`, the selected `[HasMulticoequalizer D.diagram]` and
`i j : D.J`, the square with legs `D.f i j`, `D.t i j ≫ D.f j i`, `D.ι i` and `D.ι j`
is a pullback. Its vertex is the supplied overlap `D.V (i, j)`. -/
theorem types_overlap_isPullback (i j : D.J) :
    IsPullback (D.f i j) (D.t i j ≫ D.f j i) (D.ι i) (D.ι j) := by
  rw [Types.isPullback_iff]
  refine ⟨(D.vPullbackCone i j).condition, ?_, ?_⟩
  · intro x y h
    exact (injective_of_mono (D.f i j)) h.1
  · intro x y h
    exact (D.types_ι_eq_iff_relation i j x y).mp h

end CategoryTheory.GlueData
