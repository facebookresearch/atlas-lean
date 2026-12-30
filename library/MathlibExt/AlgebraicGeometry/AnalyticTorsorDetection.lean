/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.AnalyticMeromorphicCoordinates
import MathlibExt.AlgebraicGeometry.AnalyticAdicDiamondification
import MathlibExt.RingTheory.Smooth.TatePoints

/-!
# Functions on analytic spaces and the tests that trivialize a torsor

Let `G` be a nontrivial smooth affine group scheme with geometrically connected fibre over a field
`E`, whose points satisfy descent on the étale sites of `E`-spaces and whose torsors are preserved
by pullback.

* `section_eq_zero_of_torsor_tests`: a global function on an `E`-space `W` is zero if it restricts
  to zero on every test `T → W` over which a given `G`-bundle on `W` has a section.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticTorsorDetection

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite Topology
open _root_.AlgebraicGeometry
open _root_.MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open AnalyticTateAdicModels AnalyticAdicDiamondification AnalyticGroupTorsorSites
open AnalyticBundlePrestackModels AnalyticMeromorphicCoordinates
open scoped MonObj

/-! ### Points of an affine group over a ring -/

section AffineGroup

variable {E : Type} [Field E] {G : Over (Spec (.of E))} [IsAffine G.left] {R : CommRingCat.{0}}
  {σ : CommRingCat.of E ⟶ R}

variable (G) in
private def scalars : CommRingCat.of E ⟶ Γ(G.left, ⊤) :=
  Spec.preimage (G.left.isoSpec.inv ≫ G.hom)

private def toRingHom (g : Over.mk (Spec.map σ) ⟶ G) : Γ(G.left, ⊤) ⟶ R :=
  Spec.preimage (g.left ≫ G.left.isoSpec.hom)

private theorem scalars_toRingHom (g : Over.mk (Spec.map σ) ⟶ G) :
    scalars G ≫ toRingHom g = σ := by
  apply Spec.map_injective
  rw [Spec.map_comp, scalars, toRingHom, Spec.map_preimage, Spec.map_preimage, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact Over.w g

private theorem toRingHom_injective :
    Function.Injective (toRingHom : (Over.mk (Spec.map σ) ⟶ G) → _) := by
  intro g g' h
  apply Over.OverMorphism.ext
  rw [← cancel_mono G.left.isoSpec.hom]
  exact Spec.preimage_injective h

private theorem exists_toRingHom_eq (φ : Γ(G.left, ⊤) ⟶ R) (h : scalars G ≫ φ = σ) :
    ∃ g : Over.mk (Spec.map σ) ⟶ G, toRingHom g = φ := by
  refine ⟨Over.homMk (Spec.map φ ≫ G.left.isoSpec.inv) ?_, ?_⟩
  · change (Spec.map φ ≫ G.left.isoSpec.inv) ≫ G.hom = Spec.map σ
    rw [← h, Spec.map_comp, scalars, Spec.map_preimage, Category.assoc]
  · apply Spec.map_injective
    rw [toRingHom, Spec.map_preimage]
    change (Spec.map φ ≫ G.left.isoSpec.inv) ≫ G.left.isoSpec.hom = Spec.map φ
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

-- Restriction of points along a ring map `ψ`, through any map of tests given by `ψ`.
private theorem toRingHom_comp {R' : CommRingCat.{0}} {σ' : CommRingCat.of E ⟶ R'} (ψ : R ⟶ R')
    (u : Over.mk (Spec.map σ') ⟶ Over.mk (Spec.map σ)) (hu : u.left = Spec.map ψ)
    (g : Over.mk (Spec.map σ) ⟶ G) : toRingHom (u ≫ g) = toRingHom g ≫ ψ := by
  apply Spec.map_injective
  rw [Spec.map_comp, toRingHom, toRingHom, Spec.map_preimage, Spec.map_preimage, Over.comp_left,
    hu, Category.assoc]

variable [GrpObj G]

variable (G) in
private def counit : Γ(G.left, ⊤) ⟶ .of E :=
  toRingHom (1 : Over.mk (Spec.map (𝟙 (.of E))) ⟶ G)

private theorem toRingHom_one : toRingHom (1 : Over.mk (Spec.map σ) ⟶ G) = counit G ≫ σ := by
  let u : Over.mk (Spec.map σ) ⟶ Over.mk (Spec.map (𝟙 (CommRingCat.of E))) :=
    Over.homMk (Spec.map σ) (by simp)
  rw [counit, ← toRingHom_comp σ u rfl, MonObj.comp_one]

private theorem subsingleton_points (h : RingHom.ker (counit G).hom = ⊥)
    (X : Over (Spec (.of E))) : Subsingleton (X ⟶ G) := by
  have hid : counit G ≫ scalars G = 𝟙 _ := by
    ext o
    have hs : scalars G ≫ counit G = 𝟙 _ := scalars_toRingHom _
    have ho : scalars G (counit G o) - o ∈ RingHom.ker (counit G).hom := by
      change counit G (scalars G (counit G o) - o) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun k ↦ k (counit G o)) hs
    rw [h, Ideal.mem_bot, sub_eq_zero] at ho
    exact ho
  have key (g : X ⟶ G) :
      g.left = X.hom ≫ Spec.map (counit G) ≫ G.left.isoSpec.inv := by
    have h₁ : G.hom ≫ Spec.map (counit G) = G.left.isoSpec.hom := by
      rw [← Iso.inv_comp_eq_id, ← Category.assoc, ← Spec.map_preimage (G.left.isoSpec.inv ≫ G.hom),
        ← Spec.map_comp]
      exact (congrArg Spec.map hid).trans (Spec.map_id _)
    rw [← Over.w g, Category.assoc, reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
  exact ⟨fun g g' ↦ Over.OverMorphism.ext ((key g).trans (key g').symm)⟩

private theorem isBounded_definition {B : Type} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] (D : PairOfDefinition B) (U : Set B) (hU : U ∈ 𝓝 (0 : B)) :
    ∃ V ∈ 𝓝 (0 : B), ∀ v ∈ V, ∀ b ∈ D.ring, v * b ∈ U := by
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.1 D.adic
  obtain ⟨k, hk⟩ := hbasis (Subtype.val ⁻¹' U)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  refine ⟨Subtype.val '' ((D.ideal ^ k : Ideal D.ring) : Set D.ring),
    (D.open_ring.isOpenMap_subtype_val _ (hopen k)).mem_nhds ⟨0, (D.ideal ^ k).zero_mem, rfl⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ b hb
  exact hk ((D.ideal ^ k).mul_mem_right ⟨b, hb⟩ hc)

-- In a Tate pair over the base field, a nontrivial connected smooth affine group has a nontrivial
-- point congruent to the neutral one modulo any given nonzero ideal.
private theorem exists_point_ne_one [Smooth G.hom] [GeometricallyConnected G.hom]
    (hG : RingHom.ker (counit G).hom ≠ ⊥) {p : ℕ} (Q : TatePair p) (σ : CommRingCat.of E ⟶ Q.ring)
    (K : Ideal Q.ring) (hK : K ≠ ⊥) :
    ∃ g : Over.mk (Spec.map σ) ⟶ G, g ≠ 1 ∧
      ∀ o, toRingHom g o - toRingHom (1 : Over.mk (Spec.map σ) ⟶ G) o ∈ K := by
  let := (scalars G).hom.toAlgebra
  let := σ.hom.toAlgebra
  have : Algebra.Smooth E Γ(G.left, ⊤) := by
    have h : Smooth (Spec.map (scalars G)) := by
      rw [scalars, Spec.map_preimage]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h
  have : PreconnectedSpace (PrimeSpectrum Γ(G.left, ⊤)) := by
    have : ConnectedSpace G.left :=
      GeometricallyConnected.connectedSpace_of_subsingleton (f := G.hom)
    have : ConnectedSpace (Spec Γ(G.left, ⊤)) :=
      G.left.isoSpec.hom.homeomorph.connectedSpace_iff.1 this
    exact this.toPreconnectedSpace
  let ε : Γ(G.left, ⊤) →ₐ[E] E :=
    { (counit G).hom with
      commutes' := fun e ↦ congrArg (fun k : CommRingCat.of E ⟶ .of E ↦ k e)
        (scalars_toRingHom (1 : Over.mk (Spec.map (𝟙 (.of E))) ⟶ G)) }
  obtain ⟨φ, hφ, hφK⟩ := Algebra.Smooth.exists_algHom_ne_of_ideal_ne_bot Q.definition.open_ring
    (isBounded_definition Q.definition) Q.parameter.isUnit Q.parameter_nilpotent ε hG K hK
  obtain ⟨g, hg⟩ := exists_toRingHom_eq (CommRingCat.ofHom φ.toRingHom)
    (CommRingCat.hom_ext (RingHom.ext fun e ↦ φ.commutes e))
  refine ⟨g, ?_, fun o ↦ ?_⟩
  · rintro rfl
    apply hφ
    ext o
    exact (congrArg (fun k ↦ k o) (hg.symm.trans toRingHom_one))
  · rw [hg, toRingHom_one]
    exact hφK o

end AffineGroup

/-! ### Points and functions on analytic spaces -/

variable {p : ℕ} {E : Type} [Field E] {G : Over (Spec (.of E))} [GrpObj G]
  {H : ∀ V : ESpace p E, GroupDescent p E G V}

private def constantPoint {V : ESpace p E} (g : (pointGroups p E G).obj (op V)) :
    ⊤_ Sheaf (topology p E V) (Type 0) ⟶
      groupSets (topology p E V) (groupSheaf p E G V (H V)) where
  hom :=
    { app := fun T ↦ TypeCat.ofHom fun _ ↦ (pointGroups p E G).map T.unop.hom.op g
      naturality := fun T U f ↦ by
        ext
        have h : f.unop.left ≫ T.unop.hom = U.unop.hom := Over.w f.unop
        change (pointGroups p E G).map U.unop.hom.op g =
          (pointGroups p E G).map f.unop.left.op ((pointGroups p E G).map T.unop.hom.op g)
        rw [← h, op_comp, CategoryTheory.Functor.map_comp]
        rfl }

-- Two points of the group over a space agree if they agree on every test over which a given bundle
-- has a section.
private theorem point_ext {V : ESpace p E} (N : Bundles p E G H V)
    {g g' : (pointGroups p E G).obj (op V)}
    (h : ∀ T : Site p E V, Nonempty (((forgetBundles p E G H V).obj N).obj.obj (op T)) →
      (pointGroups p E G).map T.hom.op g = (pointGroups p E G).map T.hom.op g') : g = g' := by
  have : Epi (terminal.from N.of.obj.sheaf) := N.of.property.1
  have he : constantPoint (H := H) g = constantPoint g' := by
    rw [← cancel_epi (terminal.from N.of.obj.sheaf)]
    apply Sheaf.hom_ext
    ext T n
    exact h T.unop ⟨n⟩
  let I : Site p E V := Over.mk (𝟙 V)
  let t : (⊤_ Sheaf (topology p E V) (Type 0)).obj.obj (op I) :=
    (terminal.from (Sheaf.terminal (topology p E V) Types.isTerminalPUnit.{0})).hom.app (op I)
      PUnit.unit
  have h₁ := congrArg (fun k : ⊤_ Sheaf (topology p E V) (Type 0) ⟶
    groupSets (topology p E V) (groupSheaf p E G V (H V)) ↦ k.hom.app (op I) t) he
  change (pointGroups p E G).map (𝟙 V).op g = (pointGroups p E G).map (𝟙 V).op g' at h₁
  rwa [op_id, CategoryTheory.Functor.map_id] at h₁

private def chartSpace {W : ESpace p E} {Q : TatePair p} (M : AffinoidModel p Q)
    (f : M.valued ⟶ W.left.obj) : ESpace p E :=
  CostructuredArrow.mk (Y := affineObject p M)
    ((globalRings p).rightOp.map (ObjectProperty.homMk f : affineObject p M ⟶ W.left) ≫ W.hom)

private def chartMap {W : ESpace p E} {Q : TatePair p} (M : AffinoidModel p Q)
    (f : M.valued ⟶ W.left.obj) : chartSpace M f ⟶ W :=
  CostructuredArrow.homMk (ObjectProperty.homMk f) rfl

private theorem chart_section_eq_zero [IsAffine G.left] [Smooth G.hom]
    [GeometricallyConnected G.hom] (hG : RingHom.ker (counit G).hom ≠ ⊥) {W : ESpace p E}
    {Q : TatePair p} (M : AffinoidModel p Q) (f : M.valued ⟶ W.left.obj)
    (N : Bundles p E G H (chartSpace M f)) (x : SectionRing p E (chartSpace M f))
    (hx : ∀ T : Site p E (chartSpace M f),
      Nonempty (((forgetBundles p E G H _).obj N).obj.obj (op T)) → sectionMap p E T.hom x = 0) :
    x = 0 := by
  let γ : Q.ring ⟶ SectionRing p E (chartSpace M f) :=
    CommRingCat.ofHom M.globalRing.toRingHom
  let K : Ideal Q.ring := ⨅ T : {T : Site p E (chartSpace M f) //
    Nonempty (((forgetBundles p E G H _).obj N).obj.obj (op T))},
      RingHom.ker ((sectionMap p E T.1.hom).comp γ.hom)
  by_contra hne
  have hK : K ≠ ⊥ := by
    intro hK
    have : M.globalRing.symm x ∈ K := by
      refine Ideal.mem_iInf.2 fun T ↦ ?_
      change sectionMap p E T.1.hom (M.globalRing (M.globalRing.symm x)) = 0
      rw [RingEquiv.apply_symm_apply]
      exact hx T.1 T.2
    rw [hK, Ideal.mem_bot] at this
    exact hne (by simpa using this)
  let σ : CommRingCat.of E ⟶ Q.ring :=
    (chartSpace M f).hom.unop ≫ CommRingCat.ofHom M.globalRing.symm.toRingHom
  have hσ : σ ≫ γ = (chartSpace M f).hom.unop := by
    ext e
    exact M.globalRing.apply_symm_apply _
  obtain ⟨g, hg, hgK⟩ := exists_point_ne_one hG Q σ K hK
  let u : Over.mk (Spec.map (chartSpace M f).hom.unop) ⟶ Over.mk (Spec.map σ) :=
    Over.homMk (Spec.map γ) (by
      change Spec.map γ ≫ Spec.map σ = Spec.map (chartSpace M f).hom.unop
      rw [← Spec.map_comp, hσ])
  have key : u ≫ g = u ≫ 1 := by
    refine point_ext (G := G) N (g := u ≫ g) (g' := u ≫ 1) fun T hT ↦ ?_
    let ρ : SectionRing p E (chartSpace M f) ⟶ SectionRing p E T.left :=
      (globalRings p).map T.hom.left.op
    let v : Over.mk (Spec.map T.left.hom.unop) ⟶ Over.mk (Spec.map (chartSpace M f).hom.unop) :=
      (affineTests p E).map T.hom
    change v ≫ u ≫ g = v ≫ u ≫ 1
    apply toRingHom_injective
    rw [toRingHom_comp ρ v rfl, toRingHom_comp ρ v rfl, toRingHom_comp γ u rfl,
      toRingHom_comp γ u rfl]
    ext o
    have h := Ideal.mem_iInf.1 (hgK o) ⟨T, hT⟩
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h
    exact h
  apply hg
  apply toRingHom_injective
  ext o
  apply M.globalRing.injective
  have h := congrArg toRingHom key
  rw [toRingHom_comp γ u rfl, toRingHom_comp γ u rfl] at h
  exact congrArg (fun k ↦ k o) h

/-- **Functions are detected by the tests that trivialize a torsor.** Let `E` be a field and `G` a
smooth affine group scheme over `E` with geometrically connected fibre that has two distinct points
with values in some `E`-scheme. Suppose (`H`) that for every `E`-space `V` (an analytic adic space
with a ring map from `E` to its global functions) the points of `G` over the spectra of global
functions form a sheaf on the big étale site of `V`, and (`P`) that pullback along maps of
`E`-spaces preserves `G`-torsors. Let `W` be an `E`-space, `N` a `G`-torsor on its big étale site,
and `x` a global function on `W`. If `x` restricts to zero on every `E`-space over `W` on which `N`
has a section, then `x = 0`. -/
theorem section_eq_zero_of_torsor_tests [IsAffineHom G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom] (P : PullbackPreservation p E G H)
    (hG : ∃ X : Over (Spec (.of E)), Nontrivial (X ⟶ G)) {W : ESpace p E}
    (N : Bundles p E G H W) (x : SectionRing p E W)
    (hx : ∀ T : Site p E W,
      Nonempty (((forgetBundles p E G H W).obj N).obj.obj (op T)) → sectionMap p E T.hom x = 0) :
    x = 0 := by
  have : IsAffine G.left := isAffine_of_isAffineHom G.hom
  have hε : RingHom.ker (counit G).hom ≠ ⊥ := by
    intro h
    obtain ⟨X, hX⟩ := hG
    exact not_subsingleton_iff_nontrivial.2 hX (subsingleton_points h X)
  obtain ⟨I, Q, M, f, -, hstalk, -, -, hcov⟩ := W.left.property
  refine TopCat.Presheaf.section_ext W.left.obj.space.sheaf ⊤ x 0 fun w hw ↦ ?_
  obtain ⟨i, y, rfl⟩ := hcov w
  have hy : sectionMap p E (chartMap (M i) (f i)) x = 0 := by
    refine chart_section_eq_zero hε (M i) (f i)
      ((bundlePullback p E G H P (chartMap (M i) (f i))).obj N) _ fun T hT ↦ ?_
    have h := hx ((Over.map (chartMap (M i) (f i))).obj T) hT
    have hc : (globalRings p).map (T.hom ≫ chartMap (M i) (f i)).left.op =
        (globalRings p).map (chartMap (M i) (f i)).left.op ≫ (globalRings p).map T.hom.left.op := by
      rw [← CategoryTheory.Functor.map_comp]
      rfl
    exact (congrArg (fun k ↦ k x) hc).symm.trans h
  have := hstalk i y
  apply (ConcreteCategory.bijective_of_isIso ((f i).val.stalkMap y)).1
  rw [map_zero, map_zero]
  refine (LocallyRingedSpace.stalkMap_germ_apply (f i).val ⊤ y trivial x).trans ?_
  have h₀ : (f i).val.c.app (op ⊤) x = 0 := hy
  rw [h₀, map_zero]

end MathlibExt.AlgebraicGeometry.AnalyticTorsorDetection
