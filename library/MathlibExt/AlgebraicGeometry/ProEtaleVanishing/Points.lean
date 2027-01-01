/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Continuity

/-!
# Points of objects étale over a scheme over a field

Transcendence degrees of residue fields, objects étale over the base with quasi-compact underlying
scheme, and restriction of cohomology classes along open subschemes.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian
open TopologicalSpace

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- The terminal object of the pro-étale site.
abbrev terminalObj (S : Scheme.{u}) : S.ProEt := ProEt.mk (𝟙 S)

-- The morphism to the terminal object.
noncomputable def toTerminal {S : Scheme.{u}} (U : S.ProEt) : U ⟶ terminalObj S :=
  MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial

theorem toScheme_toTerminal {S : Scheme.{u}} (U : S.ProEt) :
    (toScheme S).map (toTerminal U) = U.hom := rfl

section Points


variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

-- The map from `k` to the residue field at a point of an object of the pro-étale site.
noncomputable def toResidue (U : X.left.ProEt) (z : (toScheme X.left).obj U) :
    k →+* ((toScheme X.left).obj U).residueField z :=
  (((toScheme X.left).obj U).evaluation ⊤ z trivial).hom.comp
    (((show (toScheme X.left).obj U ⟶ X.left from U.hom) ≫ X.hom).appTop.hom.comp
      (Scheme.ΓSpecIso (.of k)).inv.hom)

-- The transcendence degree over `k` of the residue field at a point.
noncomputable def trdegAt (U : X.left.ProEt) (z : (toScheme X.left).obj U) : Cardinal.{u} :=
  letI := (toResidue X U z).toAlgebra
  Algebra.trdeg k (((toScheme X.left).obj U).residueField z)

-- Objects étale over `X` with quasi-compact underlying scheme.
def Good (U : X.left.ProEt) : Prop :=
  Etale (show (toScheme X.left).obj U ⟶ X.left from U.hom) ∧ CompactSpace ((toScheme X.left).obj U)

variable (ℓ : ℕ) [Fact ℓ.Prime]

-- Cohomology with coefficients `ℤ/ℓ` of an object of the pro-étale site.
abbrev HH (U : X.left.ProEt) (m : ℕ) : Type (u + 1) :=
  Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology X.left)).obj U) (contSheaf X.left (ZMod ℓ)) m

-- Restriction of cohomology classes.
noncomputable abbrev resH {U V : X.left.ProEt} (f : U ⟶ V) {m : ℕ} (x : HH X ℓ V m) : HH X ℓ U m :=
  res.{u + 1} (ProEt.topology X.left) (contSheaf X.left (ZMod ℓ)) f x

-- Two maps to `W` with the same composite to `U` agree near every point not lying over the open `O`
-- of `U`.
def OffDiagIn {U W : X.left.ProEt} (g : W ⟶ U) (O : ((toScheme X.left).obj U).Opens) : Prop :=
  ∀ {Z : X.left.ProEt} (f₁ f₂ : Z ⟶ W), f₁ ≫ g = f₂ ≫ g → ∀ z : (toScheme X.left).obj Z,
    (toScheme X.left).map (f₁ ≫ g) z ∈ O ∨
      ∃ V : ((toScheme X.left).obj Z).Opens, z ∈ V ∧ restrictι Z V ≫ f₁ = restrictι Z V ≫ f₂

-- Classes of degree `m` with `2 * d < m + e` vanish on an open subset whose complement consists of
-- points of transcendence degree `< e`.
def VanishAway (d e : ℕ) : Prop :=
  ∀ (U : X.left.ProEt), Good X U → ∀ (m : ℕ), 2 * d < m + e → ∀ x : HH X ℓ U m,
    ∃ O : ((toScheme X.left).obj U).Opens, resH X ℓ (restrictι U O) x = 0 ∧
      ∀ z, z ∉ O → trdegAt X U z < e

section Glue

variable {X ℓ}

theorem noetherianSpace_of_good [LocallyOfFiniteType X.hom] {U : X.left.ProEt} (hU : Good X U) :
    NoetherianSpace ((toScheme X.left).obj U) := by
  have h1 := hU.1
  have h2 := hU.2
  have : LocallyOfFiniteType ((show (toScheme X.left).obj U ⟶ X.left from U.hom) ≫ X.hom) :=
    inferInstance
  have : IsLocallyNoetherian ((toScheme X.left).obj U) :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((show (toScheme X.left).obj U ⟶ X.left from U.hom) ≫ X.hom)
  have : AlgebraicGeometry.IsNoetherian ((toScheme X.left).obj U) := ⟨⟩
  exact IsNoetherian.noetherianSpace

theorem compactSpace_of_isOpenEmbedding {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [NoetherianSpace B] {e : A → B} (he : Topology.IsOpenEmbedding e) : CompactSpace A := by
  refine ⟨(he.isInducing.isCompact_iff).2 ?_⟩
  exact NoetherianSpace.isCompact _

theorem good_restrict [LocallyOfFiniteType X.hom] {U : X.left.ProEt} (hU : Good X U)
    (O : ((toScheme X.left).obj U).Opens) : Good X (restrictObj U O) := by
  have h1 := hU.1
  have := noetherianSpace_of_good hU
  refine ⟨inferInstanceAs (Etale (O.ι ≫ (show (toScheme X.left).obj U ⟶ X.left from U.hom))), ?_⟩
  exact compactSpace_of_isOpenEmbedding O.ι.isOpenEmbedding

theorem isOpenImmersion_pullback_snd {U W : X.left.ProEt} (O : ((toScheme X.left).obj U).Opens)
    (g : W ⟶ U) : IsOpenImmersion ((toScheme X.left).map (pullback.snd (restrictι U O) g)) := by
  have h := (IsPullback.of_hasPullback (restrictι U O) g).map (toScheme X.left)
  have hO : IsOpenImmersion ((toScheme X.left).map (restrictι U O)) :=
    inferInstanceAs (IsOpenImmersion O.ι)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h hO

theorem good_pullback [LocallyOfFiniteType X.hom] {U W : X.left.ProEt}
    (hW : Good X W) (O : ((toScheme X.left).obj U).Opens) (g : W ⟶ U) :
    Good X (pullback (restrictι U O) g) := by
  have h1 := hW.1
  have := noetherianSpace_of_good hW
  have h2 := isOpenImmersion_pullback_snd O g
  have h3 : (show (toScheme X.left).obj (pullback (restrictι U O) g) ⟶ X.left from
      (pullback (restrictι U O) g).hom) = (toScheme X.left).map (pullback.snd (restrictι U O) g) ≫
        (show (toScheme X.left).obj W ⟶ X.left from W.hom) :=
    (Over.w ((ProEt.forget X.left).map (pullback.snd (restrictι U O) g))).symm
  refine ⟨?_, compactSpace_of_isOpenEmbedding
    ((toScheme X.left).map (pullback.snd (restrictι U O) g)).isOpenEmbedding⟩
  rw [h3]
  infer_instance

theorem toResidue_map {U W : X.left.ProEt} (g : W ⟶ U) (w : (toScheme X.left).obj W) :
    (((toScheme X.left).map g).residueFieldMap w).hom.comp
      (toResidue X U ((toScheme X.left).map g w)) = toResidue X W w := by
  have hw : (toScheme X.left).map g ≫ U.hom = W.hom := Over.w ((ProEt.forget X.left).map g)
  have h2 : (U.hom ≫ X.hom).appTop ≫ ((toScheme X.left).map g).appTop =
      (W.hom ≫ X.hom).appTop := by
    refine (Scheme.Hom.comp_appTop ((toScheme X.left).map g) (U.hom ≫ X.hom)).symm.trans ?_
    exact congrArg Scheme.Hom.appTop ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ X.hom) hw))
  ext c
  simp only [toResidue, RingHom.comp_apply]
  rw [Scheme.evaluation_naturality_apply]
  congr 1
  exact congrArg (fun t ↦ t.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) h2

theorem trdegAt_eq_of_bijective {U W : X.left.ProEt} (g : W ⟶ U) (w : (toScheme X.left).obj W)
    (h : Function.Bijective (((toScheme X.left).map g).residueFieldMap w)) :
    trdegAt X W w = trdegAt X U ((toScheme X.left).map g w) := by
  let _ := (toResidue X U ((toScheme X.left).map g w)).toAlgebra
  let _ := (toResidue X W w).toAlgebra
  let e : ((toScheme X.left).obj U).residueField ((toScheme X.left).map g w) ≃ₐ[k]
      ((toScheme X.left).obj W).residueField w :=
    { RingEquiv.ofBijective (((toScheme X.left).map g).residueFieldMap w).hom h with
      commutes' := fun c ↦ RingHom.congr_fun (toResidue_map g w) c }
  exact e.trdeg_eq.symm

theorem trdegAt_restrict {W : X.left.ProEt} (W' : ((toScheme X.left).obj W).Opens)
    (w : (toScheme X.left).obj (restrictObj W W')) :
    trdegAt X (restrictObj W W') w = trdegAt X W ((toScheme X.left).map (restrictι W W') w) := by
  refine trdegAt_eq_of_bijective (restrictι W W') w ?_
  have : IsIso (((toScheme X.left).map (restrictι W W')).residueFieldMap w) :=
    inferInstanceAs (IsIso (W'.ι.residueFieldMap w))
  exact (ConcreteCategory.bijective_of_isIso _)

theorem trdegAt_pullback_snd {U W : X.left.ProEt} (O : ((toScheme X.left).obj U).Opens)
    (g : W ⟶ U) (p : (toScheme X.left).obj (pullback (restrictι U O) g)) :
    trdegAt X (pullback (restrictι U O) g) p =
      trdegAt X W ((toScheme X.left).map (pullback.snd (restrictι U O) g) p) := by
  refine trdegAt_eq_of_bijective _ p ?_
  have := isOpenImmersion_pullback_snd O g
  exact (ConcreteCategory.bijective_of_isIso _)

theorem resH_eq_zero_of_isEmpty {U V : X.left.ProEt} (f : U ⟶ V)
    (hU : IsEmpty ((toScheme X.left).obj U)) {m : ℕ} (x : HH X ℓ V m) : resH X ℓ f x = 0 := by
  have hU' : IsEmpty U.left := hU
  have h1 : 𝟙 ((freeSheaf.{u + 1} (ProEt.topology X.left)).obj U) = 0 := by
    apply (freeSheafHomEquiv.{u + 1} _ U _).injective
    rw [freeSheafHomEquiv_zero]
    exact section_eq_zero.{u + 1} _ _ ⊥ (ProEt.bot_mem_topology U) _ fun _ _ h ↦ h.elim
  have h2 : resH X ℓ f x = pull (𝟙 _) (resH X ℓ f x) := (pull_id _).symm
  rw [h2, h1, pull_zero_map]

theorem trdegAt_comp {U V W : X.left.ProEt} (f : W ⟶ V) (g : V ⟶ U) (w : (toScheme X.left).obj W)
    (hf : trdegAt X W w = trdegAt X V ((toScheme X.left).map f w))
    (hg : trdegAt X V ((toScheme X.left).map f w) =
      trdegAt X U ((toScheme X.left).map g ((toScheme X.left).map f w))) :
    trdegAt X W w = trdegAt X U ((toScheme X.left).map (f ≫ g) w) := by
  rw [hf, hg, Functor.map_comp, Scheme.Hom.comp_apply]

theorem isOpenEmbedding_pullback_snd {U W : X.left.ProEt} (O : ((toScheme X.left).obj U).Opens)
    (g : W ⟶ U) : Topology.IsOpenEmbedding
      ((toScheme X.left).map (pullback.snd (restrictι U O) g)) := by
  have := isOpenImmersion_pullback_snd O g
  exact Scheme.Hom.isOpenEmbedding _

theorem map_pullback_snd_mem {U W : X.left.ProEt} (O : ((toScheme X.left).obj U).Opens)
    (g : W ⟶ U) (p : (toScheme X.left).obj (pullback (restrictι U O) g)) :
    (toScheme X.left).map g ((toScheme X.left).map (pullback.snd (restrictι U O) g) p) ∈ O := by
  have h := congrArg (fun t ↦ (toScheme X.left).map t p)
    (pullback.condition (f := restrictι U O) (g := g))
  simp only [Functor.map_comp, Scheme.Hom.comp_apply] at h
  rw [← h]
  exact ((toScheme X.left).map (pullback.fst (restrictι U O) g) p).2

theorem resH_eq_zero_of_range_subset {Y V : X.left.ProEt} (P : ((toScheme X.left).obj Y).Opens)
    {m : ℕ} {y : HH X ℓ Y m} (hy : resH X ℓ (restrictι Y P) y = 0) (f : V ⟶ Y)
    (hf : Set.range ((toScheme X.left).map f) ⊆ P) : resH X ℓ f y = 0 := by
  have hr : Set.range ((toScheme X.left).map f) ⊆ Set.range P.ι := by
    rw [Scheme.Opens.range_ι]
    exact hf
  let l₀ := IsOpenImmersion.lift P.ι ((toScheme X.left).map f) hr
  have hl₀ : l₀ ≫ P.ι = (toScheme X.left).map f := IsOpenImmersion.lift_fac _ _ _
  let l : V ⟶ restrictObj Y P := MorphismProperty.Over.homMk l₀ (by
    change l₀ ≫ P.ι ≫ (show (toScheme X.left).obj Y ⟶ X.left from Y.hom) = V.hom
    rw [← Category.assoc, hl₀]
    exact Over.w ((ProEt.forget X.left).map f)) trivial
  have hl : l ≫ restrictι Y P = f := by
    apply (toScheme X.left).map_injective
    rw [Functor.map_comp]
    exact hl₀
  rw [← hl, resH, res_comp]
  exact (congrArg _ hy).trans (map_zero _)

theorem eq_zero_of_resH_top {U : X.left.ProEt} {m : ℕ} (x : HH X ℓ U m)
    (h : resH X ℓ (restrictι U ⊤) x = 0) : x = 0 := by
  have h1 := resH_eq_zero_of_range_subset ⊤ h (𝟙 U) (fun _ _ ↦ trivial)
  rwa [resH, res_id] at h1

end Glue

end Points

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
