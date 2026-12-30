/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CompletedTorsorSourceFrames
public import MathlibExt.AlgebraicGeometry.ReductiveGroupSchemeModels
public import MathlibExt.AlgebraicGeometry.AnalyticProObjectSites
import Mathlib.CategoryTheory.Limits.Final.Type

/-!
# Algebraization of an integral frame

Given an algebraization comparison that is equivariant on every analytic test and an integral
frame on a pole chart, the algebraic torsor over the chart's coefficient scheme admits a
trivialization whose restriction to every analytic test agrees with the given frame.

## References

* [L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*
  (§§III.3 and VI.1)][fargues-scholze-geometrization-v4] (not read; unverified).
-/

set_option autoImplicit false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittDiscTorsorModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open MathlibExt.CategoryTheory.SheafTorsorGroupoids

universe u v w

section Action

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}

private def orbitEquiv (X : Action J G) (h : IsTorsor J G X) (T : Cᵒᵖ) (s : X.sheaf.obj.obj T) :
    (groupSets J G).obj.obj T ≃ X.sheaf.obj.obj T := by
  have hpair : IsIso (actionPair J G X) := h.2
  have hb : Function.Bijective (fun z : X.sheaf.obj.obj T × (groupSets J G).obj.obj T ↦
      (z.1, X.action.app T z)) := (asIso ((actionPair J G X).app T)).toEquiv.bijective
  refine Equiv.ofBijective (fun g ↦ X.action.app T (s, g)) ⟨?_, ?_⟩
  · intro a b hab
    exact congrArg Prod.snd (@hb.1 (s, a) (s, b) (Prod.ext rfl hab))
  · intro x
    obtain ⟨⟨y, g⟩, hy⟩ := hb.2 (s, x)
    change (y, X.action.app T (y, g)) = (s, x) at hy
    obtain rfl : y = s := congrArg Prod.fst hy
    exact ⟨g, congrArg Prod.snd hy⟩

private def equivariantIso {X Y : Action J G} (i : X.sheaf.obj ≅ Y.sheaf.obj)
    (he : ∀ T x g, i.hom.app T (X.action.app T (x, g)) = Y.action.app T (i.hom.app T x, g)) :
    X ≅ Y where
  hom := ⟨⟨i.hom⟩, he⟩
  inv := ⟨⟨i.inv⟩, by
    intro T y g
    apply (i.app T).toEquiv.symm_apply_eq.mpr
    change Y.action.app T (y, g) = i.hom.app T (X.action.app T (i.inv.app T y, g))
    rw [he]
    exact congrArg (fun z ↦ Y.action.app T (z, g)) ((i.app T).toEquiv.apply_symm_apply y).symm⟩
  hom_inv_id := Subtype.ext (Sheaf.hom_ext i.hom_inv_id)
  inv_hom_id := Subtype.ext (Sheaf.hom_ext i.inv_hom_id)

private def orbitIso (X : Action J G) (h : IsTorsor J G X) (s : X.sheaf.obj.sections) :
    (groupSets J G).obj ≅ X.sheaf.obj :=
  NatIso.ofComponents (fun T ↦ (orbitEquiv X h T (s.val T)).toIso) (by
    intro T U k
    ext g
    have hn := congrArg (fun a ↦ a (s.val T, g)) (X.action.naturality k)
    change X.action.app U (X.sheaf.obj.map k (s.val T), (groupSets J G).obj.map k g) = _ at hn
    rwa [s.property k] at hn)

end Action

open _root_.AlgebraicGeometry

/-- An equivariant trivialization on a family of tests extends to the whole torsor when the
family sends its terminal object to a terminal object of the coefficient site. -/
public def frameOfTestIso {E : Type} [CommRing E] {G : Over (Spec (.of E))} [GrpObj G]
    {V : Over (Spec (.of E))} {C : Type*} [Category* C] (K : C ⥤ Over V)
    {t : C} (ht : IsTerminal t) (hk : IsTerminal (K.obj t))
    (X : Action (topology E V) (groupSheaf E G V)) (h : IsTorsor _ _ X)
    (e : K.op ⋙ X.sheaf.obj ≅ K.op ⋙ (regularAction E G V).sheaf.obj)
    (he : ∀ T x g, e.hom.app (op T) (X.action.app (op (K.obj T)) (x, g)) =
      (regularAction E G V).action.app (op (K.obj T)) (e.hom.app (op T) x, g)) :
    { i : X ≅ regularAction E G V // ∀ T x, i.hom.val.hom.app (op (K.obj T)) x =
      e.hom.app (op T) x } := by
  let unit (T : Cᵒᵖ) : (groupSheaf E G V).obj.obj (K.op.obj T) := 1
  let unitSection : (K.op ⋙ X.sheaf.obj).sections := ⟨fun T ↦ e.inv.app T (unit T), by
    intro T U k
    have hn := congrArg (fun a ↦ a (unit T)) (e.inv.naturality k)
    change e.inv.app U (((groupSheaf E G V).obj.map (K.op.map k)).hom 1) = _ at hn
    rw [map_one] at hn
    exact hn.symm⟩
  have hC : HasTerminal C := ht.hasTerminal
  have hK : PreservesLimit (Functor.empty.{0} C) K :=
    preservesLimit_of_preserves_limit_cone ht ((isLimitMapConeEmptyConeEquiv K t).symm hk)
  let restrict := K.op.sectionsEquivOfInitial X.sheaf.obj
  let s := restrict.symm unitSection
  have hrestrict (T : C) : s.val (op (K.obj T)) = unitSection.val (op T) :=
    congrArg (fun z : (K.op ⋙ X.sheaf.obj).sections ↦ z.val (op T))
      (restrict.apply_symm_apply unitSection)
  let i : regularAction E G V ≅ X := equivariantIso (orbitIso X h s)
    (fun T x g ↦ (X.associative T (s.val T) x g).symm)
  refine ⟨i.symm, ?_⟩
  intro T x
  apply (orbitEquiv X h _ (s.val _)).symm_apply_eq.mpr
  apply (e.app (op T)).toEquiv.injective
  change e.hom.app (op T) x = e.hom.app (op T)
    (X.action.app (op (K.obj T)) (s.val _, e.hom.app (op T) x))
  refine Eq.trans ?_ (he T (s.val _) (e.hom.app (op T) x)).symm
  have hs : e.hom.app (op T) (s.val (op (K.obj T))) = unit (op T) :=
    (congrArg (fun z ↦ e.hom.app (op T) z) (hrestrict T)).trans
      ((e.app (op T)).toEquiv.apply_symm_apply (unit (op T)))
  let g : (groupSheaf E G V).obj.obj (op (K.obj T)) := e.hom.app (op T) x
  exact (one_mul g).symm.trans (congrArg (fun a ↦ a * g) hs.symm)

end MathlibExt.AlgebraicGeometry.WittDiscTorsorModels

end

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open MathlibExt.CategoryTheory.SheafTorsorGroupoids MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates AffinoidTorsorAlgebraizationModels
open CompletedTorsorSourceFrames AnalyticProObjectSites

-- Primality, reductivity and strong Noetherianity describe the geometric setting. Once the
-- all-test algebraization is given, the torsor argument does not use these hypotheses.
set_option linter.unusedVariables false in
/-- Algebraization of an integral frame: for a prime $p$, a reductive group scheme $G$ over a field
$E$ with torsor descent `H` and pullback preservation `P` on $E$-spaces, a map $d : D \to X$ of
$E$-spaces with a puncture `U`, a pole chart `Q` at `U` whose whole chart is strongly Noetherian, an
algebraization `A` of $G$-bundles on `Q`, a $G$-bundle $N$ on $X$ and an integral frame `f` of $N$
over `Q`: an isomorphism from the algebraized torsor of $N$ restricted to `Q` (over the spectrum of
the chart's coefficient ring) to the trivial torsor, which on every analytic test of `Q` agrees with
`f` through the comparison of `A`. -/
public def algebraizedIntegralFrame (p : ℕ) [Fact p.Prime]
    (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
    [ReductiveGroupSchemeModels.IsReductive (Spec (.of E)) G]
    (H : ∀ V : ESpace p E, GroupDescent p E G V)
    (P : PullbackPreservation p E G H)
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d)
    (Q : PoleChart p E d U)
    (hQ : IsStronglyNoetherian p (wholePoleChart p E d U Q).pair)
    (A : Algebraization p E G H Q.space)
    (N : Bundles p E G H X) (f : IntegralFrame p E G H d U Q N) :
    AlgebraizedFrame p E G H P d U Q A N f := by
  let M := (bundlePullback p E G H P Q.map).obj N
  let V := coefficientScheme p E Q.space
  let K := coefficientTests p E Q.space
  let Y := (WittDiscTorsorModels.torsorActions E G V).obj (A.functor.obj M)
  let a := (forgetAction _ _ ⋙ sheafToPresheaf _ _).mapIso f
  let e : K.op ⋙ Y.sheaf.obj ≅ K.op ⋙ (WittDiscTorsorModels.regularAction E G V).sheaf.obj :=
    A.comparison M ≪≫ Functor.isoWhiskerRight a uliftFunctor.{1, 0}
  have ht : IsTerminal (K.obj (Over.mk (𝟙 Q.space))) := by
    change IsTerminal (Over.mk ((affineTests p E).map (𝟙 Q.space)))
    rw [(affineTests p E).map_id]
    exact Over.mkIdTerminal
  let frame := WittDiscTorsorModels.frameOfTestIso K Over.mkIdTerminal ht Y
    (A.functor.obj M).of.property e (by
      intro T x g
      let coord (y : (analyticPresheaf p E G H Q.space M).obj (op T)) :=
        ULift.up.{1} (f.hom.val.hom.app (op T) y.down)
      exact (congrArg coord (A.action M T x g.down)).trans
        (congrArg ULift.up (f.hom.property (op T) _ g.down)))
  exact ⟨frame.val, frame.property⟩

attribute [nolint unusedArguments] algebraizedIntegralFrame

end WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion
