/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.SectionRestriction
public import MathlibExt.AlgebraicGeometry.AnalyticSkyscraper

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sheaves of functions on the complex points of a scheme

Functions on the complex points are extended by zero outside their domain. A family of functions on
the complex points, indexed by a type `I`, with a local condition that is stable under sums and
under multiplication by holomorphic functions, defines a module over the sheaf of holomorphic
functions. Maps between such families that act on the values at every point define morphisms of
modules.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction
open scoped Manifold ContDiff

variable (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]

/-- A function on the complex points is holomorphic on a set. -/
def HolOn (N : Set (space X)) (f : space X → ℂ) : Prop :=
  ContMDiffOn 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ) ∞ f N

theorem holOn_iff (N : Set (space X)) (f : space X → ℂ) :
    HolOn X d N f ↔ ContMDiffOn 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ) ∞ f N := by
  rw [HolOn]

variable {X d}

/-- The extension by zero of a holomorphic function on an open set. -/
def total {U : Opens (space X)} (a : (holomorphicRingSheaf X d).obj.obj (op U)) (p : space X) : ℂ :=
  open scoped Classical in if h : p ∈ U then valueAt X d p U h a else 0

/-- A family of functions, set to zero outside an open set. -/
def cut {I : Type} (V : Opens (space X)) (c : I → space X → ℂ) (i : I) (p : space X) : ℂ :=
  open scoped Classical in if p ∈ V then c i p else 0

section Total

variable {U V : Opens (space X)}

theorem total_of_mem (a : (holomorphicRingSheaf X d).obj.obj (op U)) {p : space X} (h : p ∈ U) :
    total a p = valueAt X d p U h a := by
  rw [total, dite_eq_left h]

theorem total_of_notMem (a : (holomorphicRingSheaf X d).obj.obj (op U)) {p : space X}
    (h : p ∉ U) : total a p = 0 := by
  rw [total, dite_eq_right h]

theorem cut_of_mem {I : Type} (c : I → space X → ℂ) (i : I) {p : space X} (h : p ∈ V) :
    cut V c i p = c i p := by
  rw [cut, ite_eq_left h]

theorem cut_of_notMem {I : Type} (c : I → space X → ℂ) (i : I) {p : space X} (h : p ∉ V) :
    cut V c i p = 0 := by
  rw [cut, ite_eq_right h]

theorem cut_cut {I : Type} (h : V ≤ U) (c : I → space X → ℂ) : cut V (cut U c) = cut V c := by
  funext i p
  by_cases hp : p ∈ V
  · rw [cut_of_mem _ _ hp, cut_of_mem _ _ hp, cut_of_mem _ _ (h hp)]
  · rw [cut_of_notMem _ _ hp, cut_of_notMem _ _ hp]

theorem cut_eq_self {I : Type} {c : I → space X → ℂ} (h : ∀ i p, p ∉ U → c i p = 0) :
    cut U c = c := by
  funext i p
  by_cases hp : p ∈ U
  · rw [cut_of_mem _ _ hp]
  · rw [cut_of_notMem _ _ hp, h i p hp]

theorem total_map (h : V ≤ U) (a : (holomorphicRingSheaf X d).obj.obj (op U)) {p : space X}
    (hp : p ∈ V) : total ((holomorphicRingSheaf X d).obj.map (homOfLE h).op a) p = total a p := by
  rw [total_of_mem _ hp, total_of_mem _ (h hp), valueAt_map]

/-- A holomorphic function on an open set is holomorphic there. -/
theorem holOn_total (a : (holomorphicRingSheaf X d).obj.obj (op U)) : HolOn X d U (total a) := by
  rw [holOn_iff]
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  have h₁ : (fun q : U ↦ total a q) =
      (show C^∞⟮𝓘(ℂ, CoordinateSpace d), U; 𝓘(ℂ), ℂ⟯ from a) := funext fun q ↦ by
    rw [total_of_mem _ q.2, valueAt_apply]
  refine (contMDiffAt_subtype_iff (I := 𝓘(ℂ, CoordinateSpace d)) (I' := 𝓘(ℂ)) (U := U)
    (f := total a) (x := ⟨p, hp⟩)).1 ?_
  rw [h₁]
  exact ContMDiffMap.contMDiff _ _

/-- A function that is holomorphic on an open set comes from the structure sheaf. -/
theorem exists_section {f : space X → ℂ} (hf : HolOn X d U f) :
    ∃ a : (holomorphicRingSheaf X d).obj.obj (op U), ∀ p ∈ U, total a p = f p := by
  rw [holOn_iff] at hf
  have hsmooth : ContMDiff 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ) ∞ (fun p : U ↦ f p) := fun p ↦
    (contMDiffAt_subtype_iff (I := 𝓘(ℂ, CoordinateSpace d)) (I' := 𝓘(ℂ)) (U := U)
      (f := f) (x := p)).2 ((hf p p.2).contMDiffAt (U.2.mem_nhds p.2))
  let a : (holomorphicRingSheaf X d).obj.obj (op U) :=
    (⟨_, hsmooth⟩ : C^∞⟮𝓘(ℂ, CoordinateSpace d), U; 𝓘(ℂ), ℂ⟯)
  exact ⟨a, fun p hp ↦ (total_of_mem a hp).trans (valueAt_apply X d p U hp a)⟩

end Total

/-- A local condition on families of functions on open sets, stable under sums and under products
with holomorphic functions. Functions are extended by zero. -/
structure LocalFunctions (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d] (I : Type) where
  /-- The families that are allowed on an open set. -/
  pred : Opens (space X) → (I → space X → ℂ) → Prop
  support {U : Opens (space X)} {c : I → space X → ℂ} (h : pred U c) (i : I) (p : space X)
    (hp : p ∉ U) : c i p = 0
  zero (U : Opens (space X)) : pred U 0
  add {U : Opens (space X)} {c c' : I → space X → ℂ} (h : pred U c) (h' : pred U c') :
    pred U (c + c')
  smul {U : Opens (space X)} {c : I → space X → ℂ} (h : pred U c)
    (a : (holomorphicRingSheaf X d).obj.obj (op U)) : pred U fun i p ↦ total a p * c i p
  restr {U V : Opens (space X)} (hV : V ≤ U) {c : I → space X → ℂ} (h : pred U c) :
    pred V (cut V c)
  glue {U : Opens (space X)} {c : I → space X → ℂ} (h : ∀ i p, p ∉ U → c i p = 0)
    (h' : ∀ p ∈ U, ∃ V : Opens (space X), p ∈ V ∧ V ≤ U ∧ pred V (cut V c)) : pred U c

namespace LocalFunctions

variable {I I' : Type} (D : LocalFunctions X d I) (D' : LocalFunctions X d I')

/-- The group of allowed families on an open set. -/
def sections (U : Opens (space X)) : AddSubgroup (I → space X → ℂ) where
  carrier := {c | D.pred U c}
  zero_mem' := D.zero U
  add_mem' := D.add
  neg_mem' {c} h := by
    have h₁ := D.smul h (-1)
    have h₂ : (fun i p ↦ total (-1 : (holomorphicRingSheaf X d).obj.obj (op U)) p * c i p) =
        -c := by
      funext i p
      by_cases hp : p ∈ U
      · rw [total_of_mem _ hp, map_neg, map_one, neg_one_mul]
        rfl
      · rw [total_of_notMem _ hp, zero_mul]
        change 0 = -c i p
        rw [D.support h i p hp, neg_zero]
    rw [h₂] at h₁
    exact h₁

/-- The presheaf of allowed families. -/
def presheafAb : TopCat.Presheaf Ab.{0} (space X) where
  obj U := AddCommGrpCat.of (D.sections U.unop)
  map {U V} i := AddCommGrpCat.ofHom
    { toFun c := ⟨cut V.unop c.1, D.restr i.unop.le c.2⟩
      map_zero' := Subtype.ext (by
        funext i p
        by_cases hp : p ∈ V.unop
        · exact cut_of_mem _ _ hp
        · exact cut_of_notMem _ _ hp)
      map_add' c c' := Subtype.ext (by
        funext i p
        by_cases hp : p ∈ V.unop
        · exact (cut_of_mem _ _ hp).trans (congrArg₂ (· + ·) (cut_of_mem c.1 i hp).symm
            (cut_of_mem c'.1 i hp).symm)
        · exact (cut_of_notMem _ _ hp).trans ((add_zero (0 : ℂ)).symm.trans
            (congrArg₂ (· + ·) (cut_of_notMem c.1 i hp).symm (cut_of_notMem c'.1 i hp).symm))) }
  map_id U := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c : D.sections U.unop ↦
    Subtype.ext (cut_eq_self fun i p hp ↦ D.support c.2 i p hp))
  map_comp {U V W} i j := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c : D.sections U.unop ↦
    Subtype.ext (cut_cut j.unop.le c.1).symm)

/-- The action of holomorphic functions on the allowed families. -/
@[reducible]
def moduleSections (U : (Opens (space X))ᵒᵖ) :
    Module ((holomorphicRingSheaf X d).obj.obj U) (D.sections U.unop) where
  smul a c := ⟨fun i p ↦ total a p * c.1 i p, D.smul c.2 a⟩
  one_smul c := Subtype.ext (by
    funext i p
    change total (1 : (holomorphicRingSheaf X d).obj.obj U) p * c.1 i p = c.1 i p
    by_cases hp : p ∈ U.unop
    · rw [total_of_mem _ hp, map_one, one_mul]
    · rw [D.support c.2 i p hp, mul_zero])
  mul_smul a b c := Subtype.ext (by
    funext i p
    change total (a * b) p * c.1 i p = total a p * (total b p * c.1 i p)
    by_cases hp : p ∈ U.unop
    · rw [total_of_mem _ hp, total_of_mem _ hp, total_of_mem _ hp, map_mul, mul_assoc]
    · rw [D.support c.2 i p hp, mul_zero, mul_zero, mul_zero])
  smul_zero a := Subtype.ext (funext fun i ↦ funext fun p ↦ mul_zero _)
  smul_add a c c' := Subtype.ext (funext fun i ↦ funext fun p ↦ mul_add _ _ _)
  add_smul a b c := Subtype.ext (by
    funext i p
    change total (a + b) p * c.1 i p = total a p * c.1 i p + total b p * c.1 i p
    by_cases hp : p ∈ U.unop
    · rw [total_of_mem _ hp, total_of_mem _ hp, total_of_mem _ hp, map_add, add_mul]
    · rw [D.support c.2 i p hp, mul_zero, mul_zero, mul_zero, add_zero])
  zero_smul c := Subtype.ext (by
    funext i p
    change total (0 : (holomorphicRingSheaf X d).obj.obj U) p * c.1 i p = 0
    by_cases hp : p ∈ U.unop
    · rw [total_of_mem _ hp, map_zero, zero_mul]
    · rw [D.support c.2 i p hp, mul_zero])

/-- The presheaf of modules of allowed families. -/
def presheaf : PresheafOfModules.{0} (holomorphicRingSheaf X d).obj :=
  @PresheafOfModules.ofPresheaf _ _ (holomorphicRingSheaf X d).obj D.presheafAb
    (fun U ↦ D.moduleSections U) (fun U V i a c ↦ Subtype.ext (by
      funext j p
      change cut V.unop (fun i p ↦ total a p * c.1 i p) j p =
        total ((holomorphicRingSheaf X d).obj.map i a) p * cut V.unop c.1 j p
      by_cases hp : p ∈ V.unop
      · rw [cut_of_mem _ _ hp, cut_of_mem _ _ hp]
        exact congrArg (· * c.1 j p) (total_map i.unop.le a hp).symm
      · rw [cut_of_notMem _ _ hp, cut_of_notMem _ _ hp, mul_zero]))

theorem isSheaf_presheafAb : TopCat.Presheaf.IsSheaf D.presheafAb := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab)]
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun ι U s hs ↦ ?_
  let s' (k : ι) : D.sections (U k) := s k
  have hs' (k l : ι) (i : I) (p : space X) (hk : p ∈ U k) (hl : p ∈ U l) :
      (s' k).1 i p = (s' l).1 i p := by
    have h₁ : cut (U k ⊓ U l) (s' k).1 = cut (U k ⊓ U l) (s' l).1 := congrArg Subtype.val (hs k l)
    have h₂ := congrFun (congrFun h₁ i) p
    have hp : p ∈ U k ⊓ U l := ⟨hk, hl⟩
    rwa [cut_of_mem _ _ hp, cut_of_mem _ _ hp] at h₂
  let c (i : I) (p : space X) : ℂ :=
    open scoped Classical in if h : p ∈ iSup U then (s' (Opens.mem_iSup.1 h).choose).1 i p else 0
  have hc (k : ι) (i : I) (p : space X) (hp : p ∈ U k) : c i p = (s' k).1 i p := by
    have h : p ∈ iSup U := Opens.mem_iSup.2 ⟨k, hp⟩
    exact (dite_eq_left h).trans (hs' _ _ _ _ (Opens.mem_iSup.1 h).choose_spec hp)
  have hc₀ (i : I) (p : space X) (hp : p ∉ iSup U) : c i p = 0 := dite_eq_right hp
  have hcut (k : ι) : cut (U k) c = (s' k).1 := by
    funext i p
    by_cases hp : p ∈ U k
    · rw [cut_of_mem _ _ hp, hc k i p hp]
    · rw [cut_of_notMem _ _ hp, D.support (s' k).2 i p hp]
  have hpred : D.pred (iSup U) c := D.glue hc₀ fun p hp ↦ by
    obtain ⟨k, hk⟩ := Opens.mem_iSup.1 hp
    exact ⟨U k, hk, le_iSup U k, by rw [hcut]; exact (s' k).2⟩
  refine ⟨(⟨c, hpred⟩ : D.sections (iSup U)), fun k ↦ Subtype.ext (hcut k), fun t ht ↦ ?_⟩
  refine Subtype.ext (funext fun i ↦ funext fun p ↦ ?_)
  by_cases hp : p ∈ iSup U
  · obtain ⟨k, hk⟩ := Opens.mem_iSup.1 hp
    have h₁ : cut (U k) (show D.sections (iSup U) from t).1 = (s' k).1 :=
      congrArg Subtype.val (ht k)
    have h₂ := congrFun (congrFun h₁ i) p
    rw [cut_of_mem _ _ hk] at h₂
    exact h₂.trans (hc k i p hk).symm
  · exact (D.support (show D.sections (iSup U) from t).2 i p hp).trans (hc₀ i p hp).symm

/-- The module over the holomorphic functions of the allowed families. -/
def sheaf : AnalyticModules X d where
  val := D.presheaf
  isSheaf := D.isSheaf_presheafAb

variable {D D'} {U V : Opens (space X)}

/-- The family of functions of a section. -/
def fam (s : D.sheaf.val.obj (op U)) : I → space X → ℂ :=
  (show D.sections U from s).1

/-- The section of an allowed family. -/
def ofFam (c : I → space X → ℂ) (hc : D.pred U c) : D.sheaf.val.obj (op U) :=
  (⟨c, hc⟩ : D.sections U)

theorem fam_pred (s : D.sheaf.val.obj (op U)) : D.pred U (fam s) :=
  (show D.sections U from s).2

theorem fam_ofFam (c : I → space X → ℂ) (hc : D.pred U c) : fam (ofFam c hc) = c := by
  exact rfl

theorem fam_injective {s t : D.sheaf.val.obj (op U)} (h : fam s = fam t) : s = t :=
  Subtype.ext h

theorem fam_res (h : V ≤ U) (s : D.sheaf.val.obj (op U)) :
    fam (res D.sheaf h s) = cut V (fam s) := by
  exact rfl

theorem fam_zero : fam (0 : D.sheaf.val.obj (op U)) = 0 := by
  exact rfl

theorem fam_add (s t : D.sheaf.val.obj (op U)) : fam (s + t) = fam s + fam t := by
  exact rfl

theorem fam_sub (s t : D.sheaf.val.obj (op U)) : fam (s - t) = fam s - fam t := by
  exact rfl

theorem fam_smul (a : (holomorphicRingSheaf X d).obj.obj (op U)) (s : D.sheaf.val.obj (op U)) :
    fam (a • s) = fun i p ↦ total a p * fam s i p := by
  exact rfl

variable (D D') in
/-- The morphism of modules attached to a map that acts on the values at every point and is linear
on the values of allowed families. -/
def hom (t : space X → (I → ℂ) → I' → ℂ) (h₀ : ∀ p, t p 0 = 0)
    (hadd : ∀ (U : Opens (space X)) (c c' : I → space X → ℂ), D.pred U c → D.pred U c' →
      ∀ p ∈ U, t p (fun i ↦ c i p + c' i p) = t p (fun i ↦ c i p) + t p fun i ↦ c' i p)
    (hsmul : ∀ (U : Opens (space X)) (c : I → space X → ℂ), D.pred U c → ∀ p ∈ U, ∀ r : ℂ,
      t p (fun i ↦ r * c i p) = r • t p fun i ↦ c i p)
    (hpred : ∀ (U : Opens (space X)) (c : I → space X → ℂ), D.pred U c →
      D'.pred U fun i' p ↦ t p (fun i ↦ c i p) i') : D.sheaf ⟶ D'.sheaf where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun c := (⟨fun i' p ↦ t p (fun i ↦ c.1 i p) i', hpred _ _ c.2⟩ : D'.sections U.unop)
          map_zero' := Subtype.ext (funext fun i' ↦ funext fun p ↦ congrFun (h₀ p) i')
          map_add' c c' := Subtype.ext (funext fun i' ↦ funext fun p ↦ by
            by_cases hp : p ∈ U.unop
            · exact congrFun (hadd _ _ _ c.2 c'.2 p hp) i'
            · let c₁ : D.sections U.unop := c
              let c₂ : D.sections U.unop := c'
              have h₁ (c : D.sections U.unop) : (fun i ↦ c.1 i p) = 0 :=
                funext fun i ↦ D.support c.2 i p hp
              change t p (fun i ↦ (c₁ + c₂).1 i p) i' =
                t p (fun i ↦ c₁.1 i p) i' + t p (fun i ↦ c₂.1 i p) i'
              rw [h₁, h₁, h₁, h₀]
              exact (add_zero (0 : ℂ)).symm) }
      naturality U V i := by
        ext c
        refine Subtype.ext (funext fun i' ↦ funext fun p ↦ ?_)
        change t p (fun i ↦ cut V.unop c.1 i p) i' =
          cut V.unop (fun i' p ↦ t p (fun i ↦ c.1 i p) i') i' p
        by_cases hp : p ∈ V.unop
        · rw [cut_of_mem _ _ hp]
          simp only [cut_of_mem _ _ hp]
        · rw [cut_of_notMem _ _ hp]
          simp only [cut_of_notMem _ _ hp]
          exact congrFun (h₀ p) i' }
    fun U a c ↦ Subtype.ext (funext fun i' ↦ funext fun p ↦ by
      let c' : D.sections U.unop := c
      change t p (fun i ↦ total a p * c'.1 i p) i' = total a p * t p (fun i ↦ c'.1 i p) i'
      by_cases hp : p ∈ U.unop
      · exact congrFun (hsmul _ _ c'.2 p hp _) i'
      · have h₁ : (fun i ↦ total a p * c'.1 i p) = 0 := funext fun i ↦ by
          rw [D.support c'.2 i p hp, mul_zero]
          rfl
        have h₂ : (fun i ↦ c'.1 i p) = 0 := funext fun i ↦ D.support c'.2 i p hp
        rw [h₁, h₂, h₀]
        exact (mul_zero _).symm)

theorem fam_hom (t : space X → (I → ℂ) → I' → ℂ) (h₀ hadd hsmul hpred)
    (s : D.sheaf.val.obj (op U)) :
    fam ((hom D D' t h₀ hadd hsmul hpred).val.app (op U) s) =
      fun i' p ↦ t p (fun i ↦ fam s i p) i' := by
  exact rfl

end LocalFunctions

end MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
