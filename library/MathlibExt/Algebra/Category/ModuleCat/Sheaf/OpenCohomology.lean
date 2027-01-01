/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.SectionRestriction

import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Cohomology of open sets with values in sheaves of modules

The cohomology of an open set `U` with values in a sheaf of modules is the group of extensions of
the free sheaf of modules on `U` by this sheaf. This file defines restriction maps, the maps induced
by morphisms and the connecting maps, with their compatibilities. A class of positive degree
vanishes near every point. A class that vanishes on two open sets vanishes on their union if an
obstruction on the intersection vanishes.
-/

public noncomputable section

universe w u

namespace MathlibExt.Algebra.Category.ModuleCat.OpenCohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.Algebra.Category.ModuleCat.FlasqueModules
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction

variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X} [HasExt.{w} (SheafOfModules.{u} R)]

/-- The cohomology of an open set with values in a sheaf of modules. -/
abbrev Coh (U : Opens X) (M : SheafOfModules.{u} R) (q : ℕ) : Type w :=
  Abelian.Ext (freeOpen R U) M q

/-- Restriction of cohomology classes to a smaller open set. -/
def restrict {V U : Opens X} (h : V ≤ U) {M : SheafOfModules.{u} R} {q : ℕ} (ξ : Coh U M q) :
    Coh V M q :=
  (Abelian.Ext.mk₀ (freeOpenMap R (homOfLE h))).comp ξ (zero_add q)

/-- The class of degree zero of a section. -/
def ofSection {U : Opens X} {M : SheafOfModules.{u} R} (s : M.val.obj (op U)) : Coh U M 0 :=
  Abelian.Ext.mk₀ ((freeOpenEquiv M U).symm s)

/-- The map on cohomology induced by a morphism. -/
def mapCoh {U : Opens X} {M N : SheafOfModules.{u} R} (φ : M ⟶ N) {q : ℕ} (ξ : Coh U M q) :
    Coh U N q :=
  ξ.comp (Abelian.Ext.mk₀ φ) (add_zero q)

/-- The connecting map of a short exact sequence. -/
def connect {U : Opens X} {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact) {q : ℕ}
    (ξ : Coh U S.X₃ q) : Coh U S.X₁ (q + 1) :=
  ξ.comp hS.extClass rfl

section Basic

omit [HasExt.{w} (SheafOfModules.{u} R)] in
/-- The maps between free sheaves of modules attached to inclusions compose. -/
theorem freeOpenMap_comp {W V U : Opens X} (h' : W ≤ V) (h : V ≤ U) :
    freeOpenMap R (homOfLE h') ≫ freeOpenMap R (homOfLE h) =
      freeOpenMap R (homOfLE (h'.trans h)) := by
  apply (freeOpenEquiv (freeOpen R U) W).injective
  have h₁ {V : Opens X} (h : V ≤ U) : freeOpenEquiv (freeOpen R U) V (freeOpenMap R (homOfLE h)) =
      (freeOpen R U).val.map (homOfLE h).op (freeOpenEquiv (freeOpen R U) U (𝟙 _)) := by
    refine Eq.trans ?_ (freeOpenEquiv_map_comp (homOfLE h) (𝟙 (freeOpen R U)))
    rw [Category.comp_id]
  rw [freeOpenEquiv_map_comp, h₁ h, h₁ (h'.trans h)]
  exact res_res _ h' h _

variable {V U : Opens X} (h : V ≤ U) {M N : SheafOfModules.{u} R} {q : ℕ}

theorem restrict_def (ξ : Coh U M q) : restrict h ξ =
    (Abelian.Ext.mk₀ (freeOpenMap R (homOfLE h))).comp ξ (zero_add q) := by
  rw [restrict]

theorem mapCoh_def (φ : M ⟶ N) (ξ : Coh U M q) :
    mapCoh φ ξ = ξ.comp (Abelian.Ext.mk₀ φ) (add_zero q) := by
  rw [mapCoh]

theorem restrict_add (ξ η : Coh U M q) : restrict h (ξ + η) = restrict h ξ + restrict h η := by
  rw [restrict, restrict, restrict, Abelian.Ext.comp_add]

theorem restrict_sub (ξ η : Coh U M q) : restrict h (ξ - η) = restrict h ξ - restrict h η :=
  map_sub (AddMonoidHom.mk' (restrict h) (restrict_add h)) ξ η

theorem restrict_zero : restrict h (0 : Coh U M q) = 0 := by
  rw [restrict, Abelian.Ext.comp_zero]

theorem restrict_refl (ξ : Coh U M q) : restrict le_rfl ξ = ξ := by
  have h₁ : homOfLE (le_refl U) = 𝟙 U := rfl
  rw [restrict, h₁, freeOpenMap_id, Abelian.Ext.mk₀_id_comp]

theorem restrict_restrict {W : Opens X} (h' : W ≤ V) (ξ : Coh U M q) :
    restrict h' (restrict h ξ) = restrict (h'.trans h) ξ := by
  rw [restrict, restrict, restrict, Abelian.Ext.mk₀_comp_mk₀_assoc, freeOpenMap_comp]

theorem mapCoh_add (φ : M ⟶ N) (ξ η : Coh U M q) :
    mapCoh φ (ξ + η) = mapCoh φ ξ + mapCoh φ η := by
  rw [mapCoh, mapCoh, mapCoh, Abelian.Ext.add_comp]

theorem mapCoh_sub (φ : M ⟶ N) (ξ η : Coh U M q) :
    mapCoh φ (ξ - η) = mapCoh φ ξ - mapCoh φ η :=
  map_sub (AddMonoidHom.mk' (mapCoh φ) (mapCoh_add φ)) ξ η

theorem mapCoh_zero (φ : M ⟶ N) : mapCoh φ (0 : Coh U M q) = 0 := by
  rw [mapCoh, Abelian.Ext.zero_comp]

theorem mapCoh_mapCoh {P : SheafOfModules.{u} R} (φ : M ⟶ N) (ψ : N ⟶ P) (ξ : Coh U M q) :
    mapCoh ψ (mapCoh φ ξ) = mapCoh (φ ≫ ψ) ξ := by
  rw [mapCoh, mapCoh, mapCoh, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]

theorem mapCoh_id (ξ : Coh U M q) : mapCoh (𝟙 M) ξ = ξ := by
  rw [mapCoh, Abelian.Ext.comp_mk₀_id]

theorem mapCoh_add_hom (φ ψ : M ⟶ N) (ξ : Coh U M q) :
    mapCoh (φ + ψ) ξ = mapCoh φ ξ + mapCoh ψ ξ := by
  rw [mapCoh, mapCoh, mapCoh, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]

theorem restrict_mapCoh (φ : M ⟶ N) (ξ : Coh U M q) :
    restrict h (mapCoh φ ξ) = mapCoh φ (restrict h ξ) := by
  rw [restrict, restrict, mapCoh, mapCoh, Abelian.Ext.comp_assoc_of_third_deg_zero]

theorem connect_add {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact)
    (ξ η : Coh U S.X₃ q) : connect hS (ξ + η) = connect hS ξ + connect hS η := by
  rw [connect, connect, connect, Abelian.Ext.add_comp]

theorem connect_sub {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact)
    (ξ η : Coh U S.X₃ q) : connect hS (ξ - η) = connect hS ξ - connect hS η :=
  map_sub (AddMonoidHom.mk' (connect hS) (connect_add hS)) ξ η

theorem connect_zero {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact) :
    connect hS (0 : Coh U S.X₃ q) = 0 := by
  rw [connect, Abelian.Ext.zero_comp]

theorem restrict_connect {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact)
    (ξ : Coh U S.X₃ q) : restrict h (connect hS ξ) = connect hS (restrict h ξ) := by
  rw [restrict, restrict, connect, connect]
  exact (Abelian.Ext.comp_assoc _ _ _ _ _ (by lia)).symm

theorem connect_mapCoh {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact)
    (ξ : Coh U S.X₂ q) : connect hS (mapCoh S.g ξ) = 0 := by
  rw [connect, mapCoh, Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
    Abelian.Ext.comp_zero]

theorem exists_connect_eq {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact)
    (ξ : Coh U S.X₁ (q + 1)) (hξ : mapCoh S.f ξ = 0) : ∃ η : Coh U S.X₃ q, connect hS η = ξ :=
  Abelian.Ext.covariant_sequence_exact₁ _ hS ξ hξ rfl

theorem exists_mapCoh_g_eq {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact)
    (ξ : Coh U S.X₃ q) (hξ : connect hS ξ = 0) : ∃ η : Coh U S.X₂ q, mapCoh S.g η = ξ :=
  Abelian.Ext.covariant_sequence_exact₃ _ hS ξ rfl hξ

theorem restrict_ofSection (s : M.val.obj (op U)) :
    restrict h (ofSection s) = ofSection (res M h s) := by
  rw [restrict, ofSection, ofSection, Abelian.Ext.mk₀_comp_mk₀]
  refine congrArg _ ((freeOpenEquiv M V).injective ?_)
  rw [freeOpenEquiv_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem mapCoh_ofSection (φ : M ⟶ N) (s : M.val.obj (op U)) :
    mapCoh φ (ofSection s) = ofSection (φ.val.app (op U) s) := by
  rw [mapCoh, ofSection, ofSection, Abelian.Ext.mk₀_comp_mk₀]
  refine congrArg _ ((freeOpenEquiv N U).injective ?_)
  rw [freeOpenEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem exists_eq_ofSection (ξ : Coh U M 0) : ∃ s : M.val.obj (op U), ofSection s = ξ := by
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 ξ
  refine ⟨freeOpenEquiv M U f, ?_⟩
  rw [ofSection, Equiv.symm_apply_apply]

theorem ofSection_injective {s t : M.val.obj (op U)}
    (hst : (ofSection s : Coh U M 0) = ofSection t) : s = t := by
  rw [ofSection, ofSection] at hst
  exact (freeOpenEquiv M U).symm.injective ((Abelian.Ext.mk₀_bijective _ _).1 hst)

theorem ofSection_zero : (ofSection (0 : M.val.obj (op U)) : Coh U M 0) = 0 := by
  have h₁ := mapCoh_ofSection (0 : M ⟶ M) (0 : M.val.obj (op U))
  have h₂ : (0 : M ⟶ M).val.app (op U) (0 : M.val.obj (op U)) = 0 := map_zero _
  rw [h₂, mapCoh, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero] at h₁
  exact h₁.symm

/-- The class of a section is additive. -/
theorem ofSection_add (s t : M.val.obj (op U)) :
    (ofSection (s + t) : Coh U M 0) = ofSection s + ofSection t := by
  have h₁ (f : freeOpen R U ⟶ M) : freeOpenEquiv M U f =
      f.val.app (op U) (freeOpenEquiv (freeOpen R U) U (𝟙 _)) := by
    refine Eq.trans ?_ (freeOpenEquiv_comp (𝟙 (freeOpen R U)) f)
    rw [Category.id_comp]
  have h₂ : (freeOpenEquiv M U).symm (s + t) =
      (freeOpenEquiv M U).symm s + (freeOpenEquiv M U).symm t := by
    rw [Equiv.symm_apply_eq, h₁]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (h₁ ((freeOpenEquiv M U).symm s))
      (h₁ ((freeOpenEquiv M U).symm t)))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [ofSection, ofSection, ofSection, h₂, Abelian.Ext.mk₀_add]

theorem ofSection_sub (s t : M.val.obj (op U)) :
    (ofSection (s - t) : Coh U M 0) = ofSection s - ofSection t :=
  map_sub (AddMonoidHom.mk' (fun s : M.val.obj (op U) ↦ (ofSection s : Coh U M 0))
    ofSection_add) s t

/-- The cohomology of a flasque sheaf of modules vanishes in positive degrees. -/
theorem eq_zero_of_isFlasque
    (hM : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj M)) (ξ : Coh U M (q + 1)) :
    ξ = 0 :=
  (subsingleton_ext_freeOpen U q M hM).elim _ _

end Basic

/-! ### Embedding in a flasque sheaf of modules -/

omit [HasExt.{w} (SheafOfModules.{u} R)] in
/-- Every sheaf of modules embeds in a flasque one. -/
theorem exists_flasque_embedding (M : SheafOfModules.{u} R) :
    ∃ (I C : SheafOfModules.{u} R) (f : M ⟶ I) (g : I ⟶ C) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧
        TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj I) :=
  ⟨_, _, _, _, cokernel.condition (Injective.ι M),
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) },
    isFlasque_of_injective (Injective.under M)⟩

/-- A class of positive degree vanishes near every point. -/
theorem exists_restrict_eq_zero {U : Opens X} (q : ℕ) {M : SheafOfModules.{u} R}
    (ξ : Coh U M (q + 1)) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (_ : x ∈ V) (h : V ≤ U), restrict h ξ = 0 := by
  induction q generalizing M with
  | zero =>
    obtain ⟨I, C, f, g, w, hS, hI⟩ := exists_flasque_embedding M
    obtain ⟨η, rfl⟩ := exists_connect_eq hS ξ (eq_zero_of_isFlasque hI _)
    obtain ⟨s, rfl⟩ := exists_eq_ofSection η
    have : Epi g := hS.epi_g
    obtain ⟨V, hxV, hV, t, ht⟩ := exists_local_lift g s x hx
    refine ⟨V, hxV, hV, ?_⟩
    rw [restrict_connect, restrict_ofSection, ← ht, ← mapCoh_ofSection]
    exact connect_mapCoh hS _
  | succ q ih =>
    obtain ⟨I, C, f, g, w, hS, hI⟩ := exists_flasque_embedding M
    obtain ⟨η, rfl⟩ := exists_connect_eq hS ξ (eq_zero_of_isFlasque hI _)
    obtain ⟨V, hxV, hV, hη⟩ := ih η
    exact ⟨V, hxV, hV, by rw [restrict_connect, hη, connect_zero]⟩

/-- Restriction is surjective on the cohomology of a flasque sheaf of modules. -/
theorem restrict_surjective_of_isFlasque {V U : Opens X} (h : V ≤ U) {M : SheafOfModules.{u} R}
    (hM : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj M)) {q : ℕ} (ξ : Coh V M q) :
    ∃ η : Coh U M q, restrict h η = ξ := by
  cases q with
  | zero =>
    obtain ⟨s, rfl⟩ := exists_eq_ofSection ξ
    obtain ⟨t, ht⟩ : ∃ t : M.val.obj (op U), res M h t = s :=
      (AddCommGrpCat.epi_iff_surjective _).1 (hM.epi (homOfLE h).op) s
    exact ⟨ofSection t, by rw [restrict_ofSection, ht]⟩
  | succ q => exact ⟨0, by rw [restrict_zero, eq_zero_of_isFlasque hM ξ]⟩

/-- **Gluing.** A class of positive degree on `A ⊔ B` that vanishes on `A` and on `B` has an
obstruction on `A ⊓ B`; the class vanishes on `A' ⊔ B'` whenever the restriction of the obstruction
to `A' ⊓ B'` is a difference of classes on `A'` and on `B'`. -/
theorem exists_obstruction {A B : Opens X} (q : ℕ) {M : SheafOfModules.{u} R}
    (ξ : Coh (A ⊔ B) M (q + 1)) (hA : restrict le_sup_left ξ = 0)
    (hB : restrict le_sup_right ξ = 0) :
    ∃ η : Coh (A ⊓ B) M q, ∀ (A' B' : Opens X) (hA' : A' ≤ A) (hB' : B' ≤ B) (η₁ : Coh A' M q)
      (η₂ : Coh B' M q),
      restrict (inf_le_inf hA' hB') η = restrict inf_le_left η₁ - restrict inf_le_right η₂ →
        restrict (sup_le_sup hA' hB') ξ = 0 := by
  induction q generalizing M with
  | zero =>
    obtain ⟨I, C, f, g, w, hS, hI⟩ := exists_flasque_embedding M
    obtain ⟨ζ, rfl⟩ := exists_connect_eq hS ξ (eq_zero_of_isFlasque hI _)
    obtain ⟨s, rfl⟩ := exists_eq_ofSection ζ
    -- Lift the section over `A` and over `B`.
    have hlift {D : Opens X} (hD : D ≤ A ⊔ B)
        (h : restrict hD (connect hS (ofSection s)) = 0) :
        ∃ a : I.val.obj (op D), g.val.app (op D) a = res C hD s := by
      rw [restrict_connect, restrict_ofSection] at h
      obtain ⟨e, he⟩ := exists_mapCoh_g_eq hS _ h
      obtain ⟨a, rfl⟩ := exists_eq_ofSection e
      rw [mapCoh_ofSection] at he
      exact ⟨a, ofSection_injective he⟩
    obtain ⟨a, ha⟩ := hlift le_sup_left hA
    obtain ⟨b, hb⟩ := hlift le_sup_right hB
    obtain ⟨m, hm⟩ : ∃ m : M.val.obj (op (A ⊓ B)), f.val.app (op (A ⊓ B)) m =
        res I inf_le_left a - res I inf_le_right b :=
      exists_eq_of_app_eq_zero _ hS (A ⊓ B) (res I inf_le_left a - res I inf_le_right b) (by
        change g.val.app (op (A ⊓ B)) _ = 0
        rw [map_sub, app_res, app_res, ha, hb, res_res, res_res, sub_self])
    refine ⟨ofSection m, fun A' B' hA' hB' η₁ η₂ h ↦ ?_⟩
    obtain ⟨m₁, rfl⟩ := exists_eq_ofSection η₁
    obtain ⟨m₂, rfl⟩ := exists_eq_ofSection η₂
    have h' : res M (inf_le_inf hA' hB') m = res M inf_le_left m₁ - res M inf_le_right m₂ := by
      refine ofSection_injective ?_
      rw [← restrict_ofSection, h, restrict_ofSection, restrict_ofSection, ofSection_sub]
    -- Correct the two lifts and glue them.
    have h₁ : f.val.app (op (A' ⊓ B')) (res M (inf_le_inf hA' hB') m) =
        res I (inf_le_inf hA' hB') (res I inf_le_left a - res I inf_le_right b) := by
      rw [app_res, hm]
    rw [h', map_sub, app_res, app_res, res_sub, res_res, res_res] at h₁
    obtain ⟨e, he, he'⟩ := exists_glue I A' B' (res I hA' a - f.val.app (op A') m₁)
      (res I hB' b - f.val.app (op B') m₂) (by
        rw [res_sub, res_sub, res_res, res_res, sub_eq_sub_iff_sub_eq_sub]
        exact h₁.symm)
    have hfg (D : Opens X) (n : M.val.obj (op D)) :
        g.val.app (op D) (f.val.app (op D) n) = 0 := congr($(w).val.app (op D) n)
    have hs : g.val.app (op (A' ⊔ B')) e = res C (sup_le_sup hA' hB') s := by
      refine eq_of_res_eq C A' B' _ _ ?_ ?_
      · rw [← app_res, he, map_sub, app_res, ha, hfg, sub_zero, res_res, res_res]
      · rw [← app_res, he', map_sub, app_res, hb, hfg, sub_zero, res_res, res_res]
    rw [restrict_connect, restrict_ofSection, ← hs, ← mapCoh_ofSection]
    exact connect_mapCoh hS _
  | succ q ih =>
    obtain ⟨I, C, f, g, w, hS, hI⟩ := exists_flasque_embedding M
    obtain ⟨ζ, rfl⟩ := exists_connect_eq hS ξ (eq_zero_of_isFlasque hI _)
    have hzero {D : Opens X} (hD : D ≤ A ⊔ B) (h : restrict hD (connect hS ζ) = 0) :
        restrict hD ζ = 0 := by
      rw [restrict_connect] at h
      obtain ⟨e, he⟩ := exists_mapCoh_g_eq hS _ h
      rw [← he, eq_zero_of_isFlasque hI e, mapCoh_zero]
    obtain ⟨η, hη⟩ := ih ζ (hzero _ hA) (hzero _ hB)
    refine ⟨connect hS η, fun A' B' hA' hB' η₁ η₂ h ↦ ?_⟩
    obtain ⟨θ₁, rfl⟩ := exists_connect_eq hS η₁ (eq_zero_of_isFlasque hI _)
    obtain ⟨θ₂, rfl⟩ := exists_connect_eq hS η₂ (eq_zero_of_isFlasque hI _)
    rw [restrict_connect, restrict_connect, restrict_connect, ← connect_sub, ← sub_eq_zero,
      ← connect_sub] at h
    obtain ⟨e, he⟩ := exists_mapCoh_g_eq hS _ h
    obtain ⟨e', rfl⟩ := restrict_surjective_of_isFlasque (inf_le_left : A' ⊓ B' ≤ A') hI e
    have h₁ := hη A' B' hA' hB' (θ₁ + mapCoh g e') θ₂ (by
      rw [restrict_add, restrict_mapCoh, he]
      abel)
    rw [restrict_connect, h₁, connect_zero]

end MathlibExt.Algebra.Category.ModuleCat.OpenCohomology
