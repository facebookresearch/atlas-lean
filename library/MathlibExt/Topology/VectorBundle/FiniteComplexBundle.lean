/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Constructions

/-! # Geometric finite-rank complex vector bundles -/

@[expose] public section

open Function Set Topology

namespace ComplexTopologicalKTheory

universe u v

-- A family of complex vector spaces with a topology on its total space.
@[nolint docBlame] structure BundleFamily (X : Type u) [TopologicalSpace X] where
  /-- The vector space over each point. -/
  fibre : X → ModuleCat.{0} ℂ
  /-- The topology on the disjoint union of the fibres. -/
  topology : TopologicalSpace (Σ x : X, fibre x)
  /-- The projection to the base is continuous. -/
  continuous_proj : @Continuous (Σ x : X, fibre x) X topology inferInstance Sigma.fst

namespace BundleFamily

variable {X : Type u} [TopologicalSpace X]

-- The tagged disjoint union is equipped with the bundle's specified topology.
@[nolint docBlame] abbrev Total (E : BundleFamily X) := Σ x : X, E.fibre x

instance (E : BundleFamily X) : TopologicalSpace E.Total := E.topology

-- A chart uses a finite-dimensional model on an open set, not on the entire base.
@[nolint docBlame] structure Chart (E : BundleFamily X) where
  /-- The chart's domain in the base. -/
  domain : Set X
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The local model vector space. -/
  model : Type
  /-- The local model is a normed additive group. -/
  [normed : NormedAddCommGroup model]
  /-- The local model is a complex normed space. -/
  [space : NormedSpace ℂ model]
  /-- The local model has finite dimension. -/
  finite : Module.Finite ℂ model
  /-- A linear parametrization of each fibre in the domain. -/
  linear : ∀ x : domain, model ≃ₗ[ℂ] E.fibre x
  /-- The parametrization is a homeomorphism onto its open image in the total space. -/
  openEmbedding : IsOpenEmbedding (fun p : domain × model ↦ (⟨p.1, linear p.1 p.2⟩ : E.Total))

attribute [instance] Chart.normed Chart.space

-- The map into the total space in a chosen chart.
@[nolint docBlame] def Chart.toTotal {E : BundleFamily X} (c : Chart E)
    (p : c.domain × c.model) : E.Total :=
  ⟨p.1, c.linear p.1 p.2⟩

lemma Chart.range_toTotal {E : BundleFamily X} (c : Chart E) :
    range c.toTotal = Sigma.fst ⁻¹' c.domain := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    exact a.1.2
  · intro hp
    refine ⟨(⟨p.1, hp⟩, (c.linear ⟨p.1, hp⟩).symm p.2), ?_⟩
    change Sigma.mk p.1 ((c.linear ⟨p.1, hp⟩) ((c.linear ⟨p.1, hp⟩).symm p.2)) = p
    rw [LinearEquiv.apply_symm_apply]

-- Fibrewise linear isomorphisms must be homeomorphisms on the total spaces.
@[nolint docBlame] structure Iso (E F : BundleFamily X) where
  /-- The linear isomorphism in each fibre. -/
  linear : ∀ x, E.fibre x ≃ₗ[ℂ] F.fibre x
  /-- The forward map of total spaces is continuous. -/
  continuous_toFun : Continuous (fun p : E.Total ↦ (⟨p.1, linear p.1 p.2⟩ : F.Total))
  /-- The inverse map of total spaces is continuous. -/
  continuous_invFun : Continuous (fun p : F.Total ↦ (⟨p.1, (linear p.1).symm p.2⟩ : E.Total))

-- The total-space maps of the isomorphism retain the same base point.
@[nolint docBlame] def Iso.toTotal {E F : BundleFamily X} (h : Iso E F)
    (p : E.Total) : F.Total := ⟨p.1, h.linear p.1 p.2⟩

@[nolint docBlame] def Iso.refl (E : BundleFamily X) : Iso E E where
  linear _ := LinearEquiv.refl _ _
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[nolint docBlame] def Iso.symm {E F : BundleFamily X} (h : Iso E F) : Iso F E where
  linear x := (h.linear x).symm
  continuous_toFun := h.continuous_invFun
  continuous_invFun := h.continuous_toFun

@[nolint docBlame] def Iso.trans {E F G : BundleFamily X} (h : Iso E F)
    (k : Iso F G) : Iso E G where
  linear x := (h.linear x).trans (k.linear x)
  continuous_toFun := k.continuous_toFun.comp h.continuous_toFun
  continuous_invFun := h.continuous_invFun.comp k.continuous_invFun

-- Both projections from the sum's total space preserve the same base point.
@[nolint docBlame] def sumPair (E F : BundleFamily X) :
    (Σ x : X, (E.fibre x × F.fibre x)) → E.Total × F.Total :=
  fun p ↦ (⟨p.1, p.2.1⟩, ⟨p.1, p.2.2⟩)

@[nolint docBlame] def sum (E F : BundleFamily X) : BundleFamily X where
  fibre x := ModuleCat.of ℂ (E.fibre x × F.fibre x)
  topology := TopologicalSpace.induced (sumPair E F) inferInstance
  continuous_proj := by
    let _ := TopologicalSpace.induced (sumPair E F) inferInstance
    have h : Continuous (sumPair E F) := continuous_induced_dom
    exact E.continuous_proj.comp (continuous_fst.comp h)

lemma continuous_sum_iff {Y : Type v} [TopologicalSpace Y] {E F : BundleFamily X}
    {f : Y → (sum E F).Total} :
    Continuous f ↔ Continuous (fun y ↦ (⟨(f y).1, (f y).2.1⟩ : E.Total)) ∧
      Continuous (fun y ↦ (⟨(f y).1, (f y).2.2⟩ : F.Total)) := by
  exact (continuous_induced_rng (f := sumPair E F) (g := f)).trans continuous_prodMk

lemma continuous_sum_fst (E F : BundleFamily X) :
    Continuous (fun p : (sum E F).Total ↦ (⟨p.1, p.2.1⟩ : E.Total)) :=
  (continuous_sum_iff.mp continuous_id).1

lemma continuous_sum_snd (E F : BundleFamily X) :
    Continuous (fun p : (sum E F).Total ↦ (⟨p.1, p.2.2⟩ : F.Total)) :=
  (continuous_sum_iff.mp continuous_id).2

-- The chart for a direct sum is the product chart over the common open domain.
noncomputable def Chart.sum {E F : BundleFamily X} (c : Chart E) (d : Chart F) :
    Chart (sum E F) where
  domain := c.domain ∩ d.domain
  isOpen_domain := c.isOpen_domain.inter d.isOpen_domain
  model := c.model × d.model
  finite := by
    let _ : Module.Finite ℂ c.model := c.finite
    let _ : Module.Finite ℂ d.model := d.finite
    infer_instance
  linear x := (c.linear ⟨x, x.2.1⟩).prodCongr (d.linear ⟨x, x.2.2⟩)
  openEmbedding := by
    let S := c.domain ∩ d.domain
    let map (p : S × (c.model × d.model)) : (BundleFamily.sum E F).Total :=
      ⟨p.1, (c.linear ⟨p.1, p.1.2.1⟩ p.2.1, d.linear ⟨p.1, p.1.2.2⟩ p.2.2)⟩
    change IsOpenEmbedding map
    let diag (p : S × (c.model × d.model)) : (c.domain × c.model) × (d.domain × d.model) :=
      ((⟨p.1, p.1.2.1⟩, p.2.1), (⟨p.1, p.1.2.2⟩, p.2.2))
    have hdiag : IsEmbedding diag := by
      let forget (p : (c.domain × c.model) × (d.domain × d.model)) :
          X × (c.model × d.model) := (p.1.1, p.1.2, p.2.2)
      have h₁ : Continuous (fun p : S × (c.model × d.model) ↦ (p.1 : X)) :=
        continuous_subtype_val.comp continuous_fst
      have h₂ : Continuous (fun p : S × (c.model × d.model) ↦ p.2.1) :=
        continuous_fst.comp continuous_snd
      have h₃ : Continuous (fun p : S × (c.model × d.model) ↦ p.2.2) :=
        continuous_snd.comp continuous_snd
      apply IsEmbedding.of_comp (g := forget)
      · exact ((h₁.subtype_mk (fun p ↦ p.1.2.1)).prodMk h₂).prodMk
          ((h₁.subtype_mk (fun p ↦ p.1.2.2)).prodMk h₃)
      · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
      · exact IsEmbedding.subtypeVal.prodMap IsEmbedding.id
    let pair (p : (BundleFamily.sum E F).Total) : E.Total × F.Total := sumPair E F p
    have hpair : IsEmbedding pair := by
      change @IsEmbedding _ _ (TopologicalSpace.induced (sumPair E F) _) _ (sumPair E F)
      apply IsEmbedding.induced
      rintro ⟨x, a, b⟩ ⟨y, s, t⟩ h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      cases h₁
      cases h₂
      rfl
    refine ⟨(hpair.of_comp_iff).mp ((c.openEmbedding.isEmbedding.prodMap
      d.openEmbedding.isEmbedding).comp hdiag), ?_⟩
    have hr : range map = Sigma.fst ⁻¹' S := by
      ext p
      constructor
      · rintro ⟨a, rfl⟩
        exact a.1.2
      · intro hp
        refine ⟨(⟨p.1, hp⟩, (c.linear ⟨p.1, hp.1⟩).symm p.2.1,
          (d.linear ⟨p.1, hp.2⟩).symm p.2.2), ?_⟩
        change Sigma.mk p.1 ((c.linear ⟨p.1, hp.1⟩) ((c.linear ⟨p.1, hp.1⟩).symm p.2.1),
          (d.linear ⟨p.1, hp.2⟩) ((d.linear ⟨p.1, hp.2⟩).symm p.2.2)) = p
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        cases p
        rfl
    rw [hr]
    exact (c.isOpen_domain.inter d.isOpen_domain).preimage (BundleFamily.sum E F).continuous_proj

-- The pullback is the fibre product of the total space and the new base over the old base.
@[nolint docBlame] def pullbackPair {Y : Type v} [TopologicalSpace Y] (E : BundleFamily X)
    (f : C(Y, X)) : (Σ y : Y, E.fibre (f y)) → Y × E.Total :=
  fun p ↦ (p.1, ⟨f p.1, p.2⟩)

@[nolint docBlame] def pullback {Y : Type v} [TopologicalSpace Y] (E : BundleFamily X)
    (f : C(Y, X)) : BundleFamily Y where
  fibre y := E.fibre (f y)
  topology := TopologicalSpace.induced (E.pullbackPair f) inferInstance
  continuous_proj := by
    let _ := TopologicalSpace.induced (E.pullbackPair f) inferInstance
    have h : Continuous (E.pullbackPair f) := continuous_induced_dom
    exact continuous_fst.comp h

lemma continuous_pullback_iff {Y : Type v} {Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {E : BundleFamily X} {f : C(Y, X)} {g : Z → (E.pullback f).Total} :
    Continuous g ↔ Continuous (fun z ↦ (g z).1) ∧
      Continuous (fun z ↦ (⟨f (g z).1, (g z).2⟩ : E.Total)) :=
  (continuous_induced_rng (f := E.pullbackPair f) (g := g)).trans continuous_prodMk

noncomputable def Chart.pullback {Y : Type v} [TopologicalSpace Y] {E : BundleFamily X}
    (c : Chart E) (f : C(Y, X)) : Chart (E.pullback f) where
  domain := f ⁻¹' c.domain
  isOpen_domain := c.isOpen_domain.preimage f.continuous
  model := c.model
  finite := c.finite
  linear y := c.linear ⟨f y, y.2⟩
  openEmbedding := by
    let S := f ⁻¹' c.domain
    let map (p : S × c.model) : (E.pullback f).Total :=
      ⟨p.1, c.linear ⟨f p.1, p.1.2⟩ p.2⟩
    change IsOpenEmbedding map
    let pair (p : (E.pullback f).Total) : Y × E.Total := E.pullbackPair f p
    have hpair : IsEmbedding pair := by
      change @IsEmbedding _ _ (TopologicalSpace.induced (E.pullbackPair f) _) _ (E.pullbackPair f)
      apply IsEmbedding.induced
      rintro ⟨x, a⟩ ⟨y, b⟩ h
      cases congrArg Prod.fst h
      cases congrArg Prod.snd h
      rfl
    let diag (p : S × c.model) : Y × (c.domain × c.model) :=
      (p.1, ⟨f p.1, p.1.2⟩, p.2)
    have hd : IsEmbedding diag := by
      let forget (p : Y × (c.domain × c.model)) : Y × c.model := (p.1, p.2.2)
      have hv : Continuous (fun p : S × c.model ↦ (p.1 : Y)) :=
        continuous_subtype_val.comp continuous_fst
      apply IsEmbedding.of_comp (g := forget)
      · exact hv.prodMk (((f.continuous.comp hv).subtype_mk (fun p ↦ p.1.2)).prodMk continuous_snd)
      · exact continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      · exact IsEmbedding.subtypeVal.prodMap IsEmbedding.id
    refine ⟨hpair.of_comp_iff.mp
      ((IsEmbedding.id.prodMap c.openEmbedding.isEmbedding).comp hd), ?_⟩
    have hr : range map = Sigma.fst ⁻¹' S := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        exact q.1.2
      · intro hp
        refine ⟨(⟨p.1, hp⟩, (c.linear ⟨f p.1, hp⟩).symm p.2), ?_⟩
        change Sigma.mk p.1 (c.linear ⟨f p.1, hp⟩ ((c.linear ⟨f p.1, hp⟩).symm p.2)) = p
        exact Sigma.ext rfl (heq_of_eq ((c.linear ⟨f p.1, hp⟩).apply_symm_apply p.2))
    rw [hr]
    exact (c.isOpen_domain.preimage f.continuous).preimage (E.pullback f).continuous_proj

@[nolint docBlame] def Iso.pullback {Y : Type v} [TopologicalSpace Y] {E F : BundleFamily X}
    (h : Iso E F) (f : C(Y, X)) : Iso (E.pullback f) (F.pullback f) where
  linear y := h.linear (f y)
  continuous_toFun := continuous_pullback_iff.mpr
    ⟨(E.pullback f).continuous_proj, h.continuous_toFun.comp
      (continuous_pullback_iff.mp continuous_id).2⟩
  continuous_invFun := continuous_pullback_iff.mpr
    ⟨(F.pullback f).continuous_proj, h.continuous_invFun.comp
      (continuous_pullback_iff.mp continuous_id).2⟩

end BundleFamily

/-- **Finite-rank complex vector bundle.** A family of complex vector spaces over a topological
space has a topology on its total space and a continuous projection. Each base point has an open
neighbourhood on which the total space is homeomorphic to the product with a finite-dimensional
complex vector space, linearly on every fibre. The local model can vary between neighbourhoods.

Source: [A. Hatcher, *Vector Bundles and K-Theory* (v2.2, §2.1, p. 39)][hatcher2017vbkt]. -/
structure FiniteComplexBundle (X : Type u) [TopologicalSpace X] extends BundleFamily X where
  /-- Every base point is covered by a finite-dimensional local linear chart. -/
  locally_trivial : ∀ x : X, ∃ c : toBundleFamily.Chart, x ∈ c.domain

end ComplexTopologicalKTheory
