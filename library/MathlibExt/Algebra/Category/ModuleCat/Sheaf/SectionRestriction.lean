/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.FlasqueModules
public import Mathlib.Topology.Separation.Hausdorff

import MathlibExt.AlgebraicGeometry.SchemeModulesEpi

/-!
# Restriction of sections of sheaves of modules

Sections of a sheaf of modules on a topological space can be restricted, glued over two open sets
and compared locally. They lift locally along epimorphisms, and in an exact complex that starts with
a monomorphism a section that maps to zero comes from the first term. In a Hausdorff space, two
compact sets have open neighbourhoods whose intersection lies in a given neighbourhood of their
intersection.
-/

public noncomputable section

universe u

namespace MathlibExt.Algebra.Category.ModuleCat.SectionRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.Algebra.Category.ModuleCat.FlasqueModules

variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}

/-- Restriction of a section of a sheaf of modules to a smaller open set. -/
abbrev res (F : SheafOfModules.{u} R) {V U : Opens X} (h : V ≤ U) (s : F.val.obj (op U)) :
    F.val.obj (op V) :=
  F.val.map (homOfLE h).op s

/-- Open neighbourhoods of two compact sets whose intersection is contained in a given open
neighbourhood of the intersection of the two compact sets. -/
theorem exists_opens_inf_le [T2Space X] {K₁ K₂ : Set X} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) (V₁ V₂ V : Opens X) (hV₁ : K₁ ⊆ V₁) (hV₂ : K₂ ⊆ V₂)
    (hV : K₁ ∩ K₂ ⊆ V) :
    ∃ W₁ W₂ : Opens X, K₁ ⊆ W₁ ∧ K₂ ⊆ W₂ ∧ W₁ ≤ V₁ ∧ W₂ ≤ V₂ ∧ W₁ ⊓ W₂ ≤ V := by
  have hd : Disjoint (K₁ \ V) (K₂ \ V) := by
    rw [Set.disjoint_left]
    exact fun x hx hx' ↦ hx.2 (hV ⟨hx.1, hx'.1⟩)
  obtain ⟨A₁, A₂, hA₁, hA₂, hK₁, hK₂, hA⟩ := SeparatedNhds.of_isCompact_isCompact_isClosed
    (h₁.diff V.2) (h₂.diff V.2) (h₂.diff V.2).isClosed hd
  refine ⟨V₁ ⊓ (⟨A₁, hA₁⟩ ⊔ V), V₂ ⊓ (⟨A₂, hA₂⟩ ⊔ V), fun x hx ↦ ⟨hV₁ hx, ?_⟩,
    fun x hx ↦ ⟨hV₂ hx, ?_⟩, inf_le_left, inf_le_left, ?_⟩
  · by_cases hxV : x ∈ V
    · exact Or.inr hxV
    · exact Or.inl (hK₁ ⟨hx, hxV⟩)
  · by_cases hxV : x ∈ V
    · exact Or.inr hxV
    · exact Or.inl (hK₂ ⟨hx, hxV⟩)
  · rintro x ⟨⟨-, hx₁⟩, -, hx₂⟩
    rcases hx₁ with hx₁ | hx₁
    · rcases hx₂ with hx₂ | hx₂
      · exact (Set.disjoint_left.1 hA hx₁ hx₂).elim
      · exact hx₂
    · exact hx₁

theorem res_res (F : SheafOfModules.{u} R) {W V U : Opens X} (h : W ≤ V) (h' : V ≤ U)
    (s : F.val.obj (op U)) : res F h (res F h' s) = res F (h.trans h') s :=
  congr($(F.val.presheaf.map_comp (homOfLE h').op (homOfLE h).op) s).symm

/-- Sections over two open sets that agree on the intersection come from a section over the
union. -/
theorem exists_glue (F : SheafOfModules.{u} R) (U₁ U₂ : Opens X) (s₁ : F.val.obj (op U₁))
    (s₂ : F.val.obj (op U₂)) (h : res F inf_le_left s₁ = res F inf_le_right s₂) :
    ∃ s : F.val.obj (op (U₁ ⊔ U₂)), res F le_sup_left s = s₁ ∧ res F le_sup_right s = s₂ := by
  let G : TopCat.Sheaf AddCommGrpCat.{u} X := (SheafOfModules.toSheaf R).obj F
  let U (b : Bool) : Opens X := if b then U₁ else U₂
  let sf (b : Bool) : ToType (G.1.obj (op (U b))) :=
    match b with
    | true => s₁
    | false => s₂
  have hsf : TopCat.Presheaf.IsCompatible G.1 U sf := by
    rintro (_ | _) (_ | _)
    · rfl
    · have h' := congrArg (res F (show U₂ ⊓ U₁ ≤ U₁ ⊓ U₂ from le_of_eq (inf_comm _ _))) h
      rw [res_res, res_res] at h'
      exact h'.symm
    · exact h
    · rfl
  obtain ⟨s, hs, -⟩ := G.existsUnique_gluing' U (U₁ ⊔ U₂)
    (fun b ↦ homOfLE (match b with
      | true => le_sup_left
      | false => le_sup_right))
    (sup_le (le_iSup U true) (le_iSup U false)) sf hsf
  exact ⟨s, hs true, hs false⟩

/-- Sections of a sheaf of modules over a union are determined by their restrictions. -/
theorem eq_of_res_eq (F : SheafOfModules.{u} R) (U₁ U₂ : Opens X)
    (s t : F.val.obj (op (U₁ ⊔ U₂))) (h₁ : res F le_sup_left s = res F le_sup_left t)
    (h₂ : res F le_sup_right s = res F le_sup_right t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq₂ ((SheafOfModules.toSheaf R).obj F) (homOfLE le_sup_left)
    (homOfLE le_sup_right) le_rfl s t h₁ h₂

/-- In an exact complex that starts with a monomorphism, a section of the middle term that maps to
zero comes from the first term. -/
theorem exists_eq_of_exact (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.Exact) (hf : Mono S.f)
    (U : Opens X) (s : S.X₂.val.obj (op U)) (hs : S.g.val.app (op U) s = 0) :
    ∃ t : S.X₁.val.obj (op U), S.f.val.app (op U) t = s :=
  have hS' : (S.map (SheafOfModules.toSheaf R)).Exact :=
    hS.map_of_mono_of_preservesKernel (SheafOfModules.toSheaf R) hf inferInstance
  TopCat.Sheaf.sections_exact_of_left_exact hS'
    (inferInstanceAs (Mono ((SheafOfModules.toSheaf R).map S.f))) s hs

/-- A section of the middle term that maps to zero comes from the kernel. -/
theorem exists_eq_of_app_eq_zero (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    (U : Opens X) (s : S.X₂.val.obj (op U)) (hs : S.g.val.app (op U) s = 0) :
    ∃ t : S.X₁.val.obj (op U), S.f.val.app (op U) t = s :=
  exists_eq_of_exact S hS.exact hS.mono_f U s hs

theorem res_add (F : SheafOfModules.{u} R) {V U : Opens X} (h : V ≤ U)
    (s t : F.val.obj (op U)) : res F h (s + t) = res F h s + res F h t :=
  map_add (F.val.map (homOfLE h).op).hom s t

theorem res_sub (F : SheafOfModules.{u} R) {V U : Opens X} (h : V ≤ U)
    (s t : F.val.obj (op U)) : res F h (s - t) = res F h s - res F h t :=
  map_sub (F.val.map (homOfLE h).op).hom s t

theorem res_zero (F : SheafOfModules.{u} R) {V U : Opens X} (h : V ≤ U) :
    res F h (0 : F.val.obj (op U)) = 0 :=
  map_zero (F.val.map (homOfLE h).op).hom

/-- A section that vanishes near every point is zero. -/
theorem eq_zero_of_locally {F : SheafOfModules.{u} R} {U : Opens X} (s : F.val.obj (op U))
    (h : ∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (h : V ≤ U), res F h s = 0) : s = 0 := by
  choose V hxV hV h using h
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf R).obj F)
    (fun x : U ↦ V x.1 x.2) U (fun x ↦ homOfLE (hV x.1 x.2))
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV x hx⟩) s 0 fun x ↦ ?_
  exact (h x.1 x.2).trans (res_zero F (hV x.1 x.2)).symm

/-- Sections lift locally along an epimorphism of sheaves of modules. -/
theorem exists_local_lift {F G : SheafOfModules.{u} R} (φ : F ⟶ G) [Epi φ] {U : Opens X}
    (s : G.val.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (_ : x ∈ V) (h : V ≤ U) (t : F.val.obj (op V)),
      φ.val.app (op V) t = res G h s := by
  have h₁ := SheafOfModules.epi_toSheaf_map_of_epi φ
  have h₂ := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
    ((SheafOfModules.toSheaf R).map φ)).2 h₁
  obtain ⟨V, i, ⟨t, ht⟩, hxV⟩ := h₂.imageSieve_mem s x hx
  exact ⟨V, hxV, i.le, t, ht⟩

/-- Naturality of a morphism of sheaves of modules with respect to restriction. -/
theorem app_res {F G : SheafOfModules.{u} R} (φ : F ⟶ G) {V U : Opens X} (h : V ≤ U)
    (s : F.val.obj (op U)) : φ.val.app (op V) (res F h s) = res G h (φ.val.app (op U) s) :=
  PresheafOfModules.naturality_apply φ.val _ s

end MathlibExt.Algebra.Category.ModuleCat.SectionRestriction
