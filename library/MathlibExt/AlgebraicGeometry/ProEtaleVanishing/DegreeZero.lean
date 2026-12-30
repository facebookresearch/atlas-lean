/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.AffineCovers
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Bockstein

/-!
# Continuity in degree zero

A continuous function to a finite discrete group on a cofiltered limit of affine objects of the
pro-étale site comes from a finite stage, uniquely up to passing to a further stage.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe w u v

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

section H0

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max w v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{max w v})]

-- The class of degree zero of a section.
noncomputable def classOf (F : Sheaf J AddCommGrpCat.{max w v}) (U : C) (s : F.obj.obj (op U)) :
    Ext.{w} ((freeSheaf.{w} J).obj U) F 0 :=
  Ext.mk₀ ((freeSheafHomEquiv.{w} J U F).symm s)

theorem bijective_classOf (F : Sheaf J AddCommGrpCat.{max w v}) (U : C) :
    Function.Bijective (classOf J F U) :=
  (Ext.mk₀_bijective _ _).comp (freeSheafHomEquiv.{w} J U F).symm.bijective

theorem res_classOf (F : Sheaf J AddCommGrpCat.{max w v}) {U V : C} (f : U ⟶ V)
    (s : F.obj.obj (op V)) :
    res.{w} J F f (classOf J F V s) = classOf J F U (F.obj.map f.op s) := by
  rw [res, pull_apply, classOf, classOf, Ext.mk₀_comp_mk₀]
  congr 1
  apply (freeSheafHomEquiv.{w} J U F).injective
  rw [freeSheafHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem classOf_eq_zero_iff (F : Sheaf J AddCommGrpCat.{max w v}) (U : C) (s : F.obj.obj (op U)) :
    classOf J F U s = 0 ↔ s = 0 := by
  have h : classOf J F U 0 = 0 := by
    rw [classOf, ← freeSheafHomEquiv_zero.{w} J U F, Equiv.symm_apply_apply, Ext.mk₀_zero]
  rw [← h]
  exact (bijective_classOf J F U).1.eq_iff

end H0

variable {X : Scheme.{u}}

-- The continuous function underlying a section of `contSheaf X A`.
def toFun {A : Type} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] {U : X.ProEt}
    (s : (contSheaf X A).obj.obj (op U)) : C((toScheme X).obj U, A) := s.down

-- The section of `contSheaf X A` given by a continuous function.
def ofFun {A : Type} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] {U : X.ProEt}
    (s : C((toScheme X).obj U, A)) : (contSheaf X A).obj.obj (op U) := ⟨s⟩

section Common

variable {I : Type u} [Category.{u} I] [IsCofiltered I]

-- Finitely many conditions that hold at some stage and persist hold at a common stage.
theorem exists_common_stage {ι : Type*} [Finite ι] {i : I} (P : ι → ∀ j : I, (j ⟶ i) → Prop)
    (hP : ∀ a j f, P a j f → ∀ (k : I) (g : k ⟶ j), P a k (g ≫ f)) (h : ∀ a, ∃ j f, P a j f) :
    ∃ (j : I) (f : j ⟶ i), ∀ a, P a j f := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ t : Finset ι, ∃ (j : I) (f : j ⟶ i), ∀ a ∈ t, P a j f by
    obtain ⟨j, f, hf⟩ := H Finset.univ
    exact ⟨j, f, fun a ↦ hf a (Finset.mem_univ a)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 i, by simp⟩
  | insert a t ha ih =>
    obtain ⟨j, f, hf⟩ := ih
    obtain ⟨k, g, hg⟩ := h a
    obtain ⟨l, u, v, huv⟩ := IsCofiltered.cospan f g
    refine ⟨l, u ≫ f, fun b hb ↦ ?_⟩
    obtain rfl | hb := Finset.mem_insert.1 hb
    · rw [huv]
      exact hP _ _ _ hg _ _
    · exact hP _ _ _ (hf b hb) _ _

-- A finite family of objects of a cofiltered category receives maps from one object.
theorem exists_common_source {ι : Type*} [Finite ι] (i : ι → I) :
    ∃ j : I, ∀ a, Nonempty (j ⟶ i a) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  exact ⟨j, fun a ↦ hj (Finset.mem_image_of_mem i (Finset.mem_univ a))⟩

end Common

section Schemes

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) [∀ i, IsAffine (D.obj i)]
  (c : Cone D) (hc : IsLimit c)

include hc

omit [Finite A] in
-- A continuous function on a finite stage that is constant on the limit is so at a later stage.
theorem exists_stage_eq (i : I) (s : C(D.obj i, A)) (a : A) (h : ∀ x, s (c.π.app i x) = a) :
    ∃ (j : I) (f : j ⟶ i), ∀ x, s (D.map f x) = a := by
  let U : (D.obj i).Opens := ⟨s ⁻¹' {a}ᶜ, (isOpen_discrete _).preimage s.continuous⟩
  have hUc : IsCompact (U : Set (D.obj i)) :=
    ((isClosed_discrete ({a}ᶜ : Set A)).preimage s.continuous).isCompact
  obtain ⟨j, f, hf⟩ := exists_map_preimage_le_map_preimage D c hc (U := U) (V := ⊥) hUc
    fun x hx ↦ hx (h x)
  refine ⟨j, f, fun x ↦ ?_⟩
  by_contra hx
  exact hf (show x ∈ D.map f ⁻¹ᵁ U from hx)

omit [TopologicalSpace A] [DiscreteTopology A] in
-- Finitely many quasi-compact opens with disjoint preimages in the limit have disjoint preimages at
-- a finite stage.
theorem exists_stage_disjoint (i : I) (V : A → (D.obj i).Opens)
    (hV : ∀ a, IsCompact (V a : Set (D.obj i)))
    (h : ∀ (x : c.pt) a b, c.π.app i x ∈ V a → c.π.app i x ∈ V b → a = b) :
    ∃ (j : I) (f : j ⟶ i), ∀ (x : D.obj j) a b, D.map f x ∈ V a → D.map f x ∈ V b → a = b := by
  have key : ∃ (j : I) (f : j ⟶ i), ∀ p : A × A, p.1 ≠ p.2 →
      D.map f ⁻¹ᵁ (V p.1 ⊓ V p.2) ≤ ⊥ := by
    refine exists_common_stage (P := fun (p : A × A) j f ↦ p.1 ≠ p.2 → D.map f ⁻¹ᵁ (V p.1 ⊓ V p.2)
      ≤ ⊥)
      (fun p j f h k g hp ↦ ?_) fun p ↦ ?_
    · rw [Functor.map_comp, Scheme.Hom.comp_preimage]
      exact Scheme.Hom.preimage_mono (D.map g) (h hp)
    · by_cases hp : p.1 = p.2
      · exact ⟨i, 𝟙 i, fun h ↦ (h hp).elim⟩
      · have hcp : IsCompact ((V p.1 : Set (D.obj i)) ∩ (V p.2 : Set (D.obj i))) :=
          QuasiSeparatedSpace.inter_isCompact _ _ (V p.1).2 (hV p.1) (V p.2).2 (hV p.2)
        obtain ⟨j, f, hf⟩ := exists_map_preimage_le_map_preimage D c hc (U := V p.1 ⊓ V p.2)
          (V := ⊥) hcp fun x hx ↦ hp (h x _ _ hx.1 hx.2)
        exact ⟨j, f, fun _ ↦ hf⟩
  obtain ⟨j, f, hf⟩ := key
  refine ⟨j, f, fun x a b ha hb ↦ ?_⟩
  by_contra hab
  exact hf (a, b) hab (show x ∈ _ from ⟨ha, hb⟩)

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] in
-- Opens whose preimages cover the limit have preimages covering a finite stage.
theorem exists_stage_cover (i : I) (V : A → (D.obj i).Opens)
    (h : ∀ x : c.pt, ∃ a, c.π.app i x ∈ V a) :
    ∃ (j : I) (f : j ⟶ i), ∀ x : D.obj j, ∃ a, D.map f x ∈ V a := by
  obtain ⟨j, f, hf⟩ := exists_map_eq_top D c hc (⨆ a, V a) (top_le_iff.1 fun x _ ↦ by
    change c.π.app i x ∈ ⨆ a, V a
    rw [TopologicalSpace.Opens.mem_iSup]
    exact h x)
  refine ⟨j, f, fun x ↦ ?_⟩
  have h1 : x ∈ D.map f ⁻¹ᵁ (⨆ a, V a) := by rw [hf]; trivial
  have h2 : D.map f x ∈ ⨆ a, V a := h1
  rwa [TopologicalSpace.Opens.mem_iSup] at h2

-- A continuous function on the limit comes from a finite stage.
theorem exists_stage_lift (σ : C(c.pt, A)) :
    ∃ (j : I) (τ : C(D.obj j, A)), ∀ x, τ (c.π.app j x) = σ x := by
  have hcA : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  let U : A → c.pt.Opens := fun a ↦ ⟨σ ⁻¹' {a}, (isOpen_discrete _).preimage σ.continuous⟩
  have hU : ∀ a, IsCompact (U a : Set c.pt) := fun a ↦
    ((isClosed_discrete ({a} : Set A)).preimage σ.continuous).isCompact
  -- the level sets come from one stage
  choose i₁ V₁ hV₁ hV₁U using fun a ↦ exists_preimage_eq D c hc (U a) (hU a)
  obtain ⟨i, hi⟩ := exists_common_source i₁
  let V : A → (D.obj i).Opens := fun a ↦ D.map (hi a).some ⁻¹ᵁ V₁ a
  have hV : ∀ a, IsCompact (V a : Set (D.obj i)) := fun a ↦
    QuasiCompact.isCompact_preimage (f := D.map (hi a).some) _ (V₁ a).2 (hV₁ a)
  have hVU : ∀ a, c.π.app i ⁻¹ᵁ V a = U a := fun a ↦ by
    rw [← hV₁U a, ← c.w (hi a).some, Scheme.Hom.comp_preimage]
  have hmem : ∀ x a, c.π.app i x ∈ V a ↔ σ x = a := fun x a ↦ by
    change x ∈ c.π.app i ⁻¹ᵁ V a ↔ _
    rw [hVU]
    exact Iff.rfl
  obtain ⟨j₁, f₁, hf₁⟩ := exists_stage_disjoint D c hc i V hV fun x a b ha hb ↦
    ((hmem x a).1 ha).symm.trans ((hmem x b).1 hb)
  obtain ⟨j₂, f₂, hf₂⟩ := exists_stage_cover D c hc i V fun x ↦ ⟨σ x, (hmem x _).2 rfl⟩
  obtain ⟨j, g₁, g₂, hg⟩ := IsCofiltered.cospan f₁ f₂
  have hW₁ : ∀ x : D.obj j, ∃ a, D.map (g₁ ≫ f₁) x ∈ V a := fun x ↦ by
    obtain ⟨a, ha⟩ := hf₂ (D.map g₂ x)
    refine ⟨a, ?_⟩
    rwa [hg, Functor.map_comp, Scheme.Hom.comp_apply]
  have hW₂ : ∀ (x : D.obj j) a b, D.map (g₁ ≫ f₁) x ∈ V a → D.map (g₁ ≫ f₁) x ∈ V b → a = b := by
    intro x a b ha hb
    rw [Functor.map_comp, Scheme.Hom.comp_apply] at ha hb
    exact hf₁ _ a b ha hb
  choose τ hτ using hW₁
  have hτc : Continuous τ := by
    rw [continuous_discrete_rng]
    intro a
    have h1 : τ ⁻¹' {a} = (D.map (g₁ ≫ f₁) ⁻¹ᵁ V a : (D.obj j).Opens) := by
      ext x
      exact ⟨fun h ↦ by have := hτ x; rwa [show τ x = a from h] at this,
        fun h ↦ hW₂ x _ _ (hτ x) h⟩
    rw [h1]
    exact (D.map (g₁ ≫ f₁) ⁻¹ᵁ V a).2
  refine ⟨j, ⟨τ, hτc⟩, fun x ↦ hW₂ _ _ _ (hτ _) ?_⟩
  rw [← Scheme.Hom.comp_apply, c.w]
  exact (hmem x _).2 rfl

end Schemes

section Limits

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [AddCommGroup A]
  [IsTopologicalAddGroup A]
  {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ X.ProEt)
  (hD : ∀ i, IsAffine (D.obj i).left) (c : Cone D) (hc : IsLimit c)

include hD hc

-- Continuity in degree zero.
theorem continuousAt_zero : ContinuousAt.{u + 1} (ProEt.topology X) (contSheaf X A) 0 c := by
  have hA : ∀ i, IsAffine ((D ⋙ toScheme X).obj i) := hD
  obtain ⟨hc'⟩ := nonempty_isLimit_mapCone D hD hc
  refine ⟨fun i y hy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := (bijective_classOf.{u + 1} (ProEt.topology X) (contSheaf X A) _).2 y
    have hy1 : res.{u + 1} (ProEt.topology X) (contSheaf X A) (leg c i)
        (classOf.{u + 1} _ (contSheaf X A) _ s) = 0 := hy
    rw [res_classOf, classOf_eq_zero_iff] at hy1
    obtain ⟨j, f, hf⟩ := exists_stage_eq (D ⋙ toScheme X) _ hc' i (toFun s) 0 fun x ↦
      congrArg (fun t : (contSheaf X A).obj.obj (op c.pt) ↦ toFun t x) hy1
    refine ⟨j, f, ?_⟩
    change res.{u + 1} (ProEt.topology X) (contSheaf X A) (D.map f) (classOf.{u + 1} _ _ _ s) = 0
    rw [res_classOf, classOf_eq_zero_iff]
    exact congrArg ULift.up (ContinuousMap.ext hf)
  · obtain ⟨s, rfl⟩ := (bijective_classOf.{u + 1} (ProEt.topology X) (contSheaf X A) _).2 y
    obtain ⟨j, τ, hτ⟩ := exists_stage_lift (D ⋙ toScheme X) _ hc' (toFun s)
    refine ⟨j, classOf.{u + 1} _ (contSheaf X A) _ (ofFun τ), ?_⟩
    change res.{u + 1} (ProEt.topology X) (contSheaf X A) (leg c j) (classOf.{u + 1} _ _ _ _) = _
    rw [res_classOf]
    congr 1
    exact congrArg ULift.up (ContinuousMap.ext hτ)

end Limits

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
