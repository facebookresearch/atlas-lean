/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletion
import MathlibExt.AlgebraicGeometry.AffinoidTorsorAlgebraization
import MathlibExt.AlgebraicGeometry.AnalyticTorsorDetection
import MathlibExt.AlgebraicGeometry.FpqcTorsorMorphisms

/-!
# Maps of finite-pole torsors

Let `G` be a smooth affine group scheme with geometrically connected fibre over a field `E`, and let
`Q` be a pole chart of a Cartier divisor in an `E`-space, with parameter `t`. A `G`-bundle on the
space gives, through an algebraization on `Q`, an fpqc `G`-torsor over the spectrum of the
finite-pole ring `Γ(Q)[1/t]` (`finitePoleActions`).

* `finitePoleActions_hom_ext`: if `Γ(Q)[1/t]` injects into the functions on the puncture of `Q`, two
  equivariant maps of such torsors are equal as soon as they agree on the finite-pole test of every
  `E`-space over the puncture.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates AffinoidTorsorAlgebraizationModels CompletedTorsorSourceFrames
open MeromorphicCoefficientCompletion AnalyticTorsorDetection FpqcTorsorMorphisms
open WantedExt.AlgebraicGeometry.AffinoidTorsorAlgebraization

section Slices

variable {J : Type*} [Category J]

private def overOfEq {X Y : J} {a b : X ⟶ Y} (h : a = b) : Over.mk a ⟶ Over.mk b :=
  Over.homMk (𝟙 X) (by simp [h])

-- For a monomorphism `f : S ⟶ T`, a map from `Y` to `W` over `S`, given over `T`.
private def overLift {S T : J} (f : S ⟶ T) [Mono f] {Y W : Over S} {V : Over T}
    (e : (Over.map f).obj W = V) (w : Y.left ⟶ V.left) (h : w ≫ V.hom = Y.hom ≫ f) : Y ⟶ W :=
  Over.homMk (w ≫ (eqToHom e.symm).left) (by
    subst e
    rw [← cancel_mono f, ← h]
    simp)

end Slices

variable {p : ℕ} {E : Type} [Field E] {G : Over (Spec (.of E))} [GrpObj G]
  {H : ∀ V : ESpace p E, GroupDescent p E G V} {P : PullbackPreservation p E G H}
  {X D : ESpace p E} {d : D ⟶ X} {U : Puncture p E d} {Q : PoleChart p E d U}

instance finitePoleBaseMap_mono : Mono (finitePoleBaseMap p E d U Q) := by
  refine @Over.mono_of_mono_left _ _ _ _ _ _ ?_
  change Mono (Spec.map (CommRingCat.ofHom
    (algebraMap (SectionRing p E Q.space) (Localization.Away Q.parameter))))
  infer_instance

variable (Q) in
-- The scalars of the finite-pole ring, and its map to the functions on a test of the puncture.
private abbrev poleScalars : CommRingCat.of E ⟶ .of (meromorphicTest p E d U Q) :=
  CommRingCat.ofHom (algebraMap E (meromorphicTest p E d U Q))

variable (h : IsUnit (sectionMap p E Q.puncture.map Q.parameter))

private def poleValue (Z : Site p E Q.puncture.space) :
    .of (meromorphicTest p E d U Q) ⟶ (globalRings p).obj (op Z.left.left) :=
  CommRingCat.ofHom ((sectionMap p E Z.hom).comp (puncturedMap p E d U Q h))

private theorem poleScalars_comp_poleValue (Z : Site p E Q.puncture.space) :
    poleScalars Q ≫ poleValue h Z = Z.left.hom.unop := by
  ext e
  change sectionMap p E Z.hom (puncturedMap p E d U Q h
    (algebraMap (SectionRing p E Q.space) (MeromorphicRing p E d U Q)
      (coefficients p E Q.space e))) = coefficients p E Z.left e
  rw [puncturedMap_coefficients]
  exact (congrArg (sectionMap p E Z.hom)
    (DFunLike.congr_fun (sectionMap_coefficients p E Q.puncture.map) e)).trans
      (DFunLike.congr_fun (sectionMap_coefficients p E Z.hom) e)

private theorem algebraMap_comp_poleValue (Z : Site p E Q.puncture.space) :
    CommRingCat.ofHom (algebraMap (SectionRing p E Q.space) (MeromorphicRing p E d U Q)) ≫
      poleValue h Z = (globalRings p).map (Z.hom ≫ Q.puncture.map).left.op := by
  have hc : (globalRings p).map (Z.hom ≫ Q.puncture.map).left.op =
      (globalRings p).map Q.puncture.map.left.op ≫ (globalRings p).map Z.hom.left.op := by
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  rw [hc]
  ext a
  exact congrArg (sectionMap p E Z.hom) (puncturedMap_coefficients p E d U Q h a)

private def toAffineTest (Z : Site p E Q.puncture.space) :
    (affineTest (poleScalars Q) (poleValue h Z)).left ⟶ (affineTests p E).obj Z.left :=
  overOfEq ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (poleScalars_comp_poleValue h Z)))

private theorem toAffineTest_comp (Z : Site p E Q.puncture.space) :
    toAffineTest h Z ≫
        ((coefficientTests p E Q.space).obj (Over.mk (Z.hom ≫ Q.puncture.map))).hom =
      (affineTest (poleScalars Q) (poleValue h Z)).hom ≫ finitePoleBaseMap p E d U Q := by
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ Spec.map ((globalRings p).map (Z.hom ≫ Q.puncture.map).left.op) =
    Spec.map (poleValue h Z) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (SectionRing p E Q.space) (MeromorphicRing p E d U Q)))
  rw [Category.id_comp, ← Spec.map_comp, algebraMap_comp_poleValue]

-- The spectrum of the functions on a test of the puncture maps to its finite-pole test.
private def toPoleTest (Z : Site p E Q.puncture.space) (W : FinitePoleTest p E d U Q Z) :
    affineTest (poleScalars Q) (poleValue h Z) ⟶ W.test :=
  overLift (finitePoleBaseMap p E d U Q) W.coefficients (toAffineTest h Z) (toAffineTest_comp h Z)

private theorem nonempty_poleTest {A : Algebraization p E G H Q.space} (N : Bundles p E G H X)
    (Z : Site p E Q.puncture.space) (W : FinitePoleTest p E d U Q Z)
    (hn : Nonempty (((forgetBundles p E G H _).obj ((bundlePullback p E G H P Q.puncture.map).obj
      ((bundlePullback p E G H P Q.map).obj N))).obj.obj (op Z))) :
    Nonempty (((finitePoleActions p E G H P d U Q A).obj N).sheaf.obj.obj (op W.test)) := by
  obtain ⟨n⟩ := hn
  let N' := (bundlePullback p E G H P Q.map).obj N
  let y := (A.comparison N').inv.app (op (Over.mk (Z.hom ≫ Q.puncture.map))) (ULift.up n)
  exact ⟨((algebraicForget p E G Q.space).obj (A.functor.obj N')).obj.map
    (eqToHom W.coefficients).op y⟩

/-- **Maps of finite-pole torsors are detected on the puncture.** Let $p$ be a natural number, $E$ a
field, and $G$ a smooth affine group scheme over $E$ with geometrically connected fibre. Suppose
(`H`) that on every $E$-space the points of $G$ over the spectra of global functions form a sheaf,
and (`P`) that pullback along maps of $E$-spaces preserves $G$-torsors. Let $d : D \to X$ be a map
of $E$-spaces with a puncture `U`, and `Q` a pole chart at `U` whose parameter $t$ is a unit on the
puncture of the chart, such that the finite-pole ring $\Gamma(Q)[1/t]$ injects into the functions
on that puncture. Let `A` be an algebraization of $G$-torsors on `Q`, and $N$, $N'$ two $G$-bundles
on $X$. If two equivariant maps between the fpqc $G$-torsors that $N$ and $N'$ give over the
spectrum of $\Gamma(Q)[1/t]$ agree on a finite-pole test (`FinitePoleTest`) of every $E$-space over
the puncture, then they are equal. -/
theorem finitePoleActions_hom_ext (p : ℕ) (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
    [IsAffineHom G.hom] [Smooth G.hom] [GeometricallyConnected G.hom]
    (H : ∀ V : ESpace p E, GroupDescent p E G V) (P : PullbackPreservation p E G H)
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d) (Q : PoleChart p E d U)
    (A : Algebraization p E G H Q.space)
    (h : IsUnit (sectionMap p E Q.puncture.map Q.parameter))
    (hi : Function.Injective (puncturedMap p E d U Q h)) {N N' : Bundles p E G H X}
    (tests : ∀ Z : Site p E Q.puncture.space, FinitePoleTest p E d U Q Z)
    (a b : (finitePoleActions p E G H P d U Q A).obj N ⟶
      (finitePoleActions p E G H P d U Q A).obj N')
    (hab : ∀ Z, a.val.hom.app (op (tests Z).test) = b.val.hom.app (op (tests Z).test)) :
    a = b := by
  have torsor (N : Bundles p E G H X) :
      IsTorsor _ _ ((finitePoleActions p E G H P d U Q A).obj N) :=
    fpqcRestrictionPreservesTorsors E G (finitePoleBaseMap p E d U Q) _
      (A.functor.obj ((bundlePullback p E G H P Q.map).obj N)).of.property
  by_cases hG : ∃ S : Over (Spec (.of E)), Nontrivial (S ⟶ G)
  · let N₀ := (bundlePullback p E G H P Q.puncture.map).obj
      ((bundlePullback p E G H P Q.map).obj N)
    refine hom_ext_of_injective_tests (α := poleScalars Q) (torsor N) (torsor N') a b
      (κ := {Z : Site p E Q.puncture.space //
        Nonempty (((forgetBundles p E G H _).obj N₀).obj.obj (op Z))})
      (fun Z ↦ (globalRings p).obj (op Z.1.left.left)) (fun Z ↦ poleValue h Z.1)
      (fun x hx ↦ ?_) ?_
    · apply hi
      rw [map_zero]
      exact section_eq_zero_of_torsor_tests P hG N₀ _ fun Z hZ ↦ hx ⟨Z, hZ⟩
    · rintro ⟨Z, hZ⟩
      obtain ⟨y⟩ := nonempty_poleTest N Z (tests Z) hZ
      let u := (toPoleTest h Z (tests Z)).op
      refine ⟨((finitePoleActions p E G H P d U Q A).obj N).sheaf.obj.map u y, ?_⟩
      have ha := congrArg (fun k ↦ k y) (a.val.hom.naturality u)
      have hb := congrArg (fun k ↦ k y) (b.val.hom.naturality u)
      have hab' := congrArg (fun k ↦
        ((finitePoleActions p E G H P d U Q A).obj N').sheaf.obj.map u (k y)) (hab Z)
      exact ha.trans (hab'.trans hb.symm)
  · -- if `G` is trivial, each torsor has at most one section over every test
    apply Subtype.ext
    apply Sheaf.hom_ext
    ext Y y
    have : Subsingleton (Y.unop.left ⟶ G) :=
      not_nontrivial_iff_subsingleton.1 fun h ↦ hG ⟨_, h⟩
    let N₁ := (finitePoleActions p E G H P d U Q A).obj N'
    have : IsIso (actionPair _ _ N₁) := (torsor N').2
    obtain ⟨⟨z, g⟩, hz⟩ := (ConcreteCategory.bijective_of_isIso ((actionPair _ _ N₁).app Y)).2
      (a.val.hom.app Y y, b.val.hom.app Y y)
    obtain ⟨rfl, hz⟩ := Prod.ext_iff.1 hz
    have hg : g = 1 := ULift.down_injective (α := Y.unop.left ⟶ G) (Subsingleton.elim _ _)
    rw [hg] at hz
    exact (N₁.unit Y _).symm.trans hz

end MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletion
