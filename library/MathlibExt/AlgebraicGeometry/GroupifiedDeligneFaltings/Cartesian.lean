/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.PullbackTests

/-!
# Identity and composition of pullbacks of fractional realizations

For a Deligne–Faltings structure on the small étale site of a scheme, pullback of fraction lines
respects identity maps and composition. The comparisons are the identity and composition
isomorphisms of module pullback.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open DeligneFaltingsSheaves ParabolicSheafCategories Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
universe u
namespace FractionDescent
variable {X Y Z : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)
variable {S T W : X.Etale} {v : Groupification (A.obj.obj (op S))}

/-- The pullback identity comparison returns the original local section. -/
lemma pull_id_elem (M : X.Modules) {V : X.Opens} (x : Γ(M, V)) :
    ((pullbackId X).hom.app M).app V (localPullback (𝟙 X) _ _ x) = x := by
  have e := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction (𝟙 X)) (pullbackId
    X).hom M
  rw [conjugateEquiv_pullbackId_hom] at e
  exact (congrArg (fun k ↦ k.app V x) e).symm

/-- The inverse pullback compositor sends a section pulled back along the composite to its iterated
pullback. -/
lemma pull_comp_elem (f : Y ⟶ X) (g : Z ⟶ Y) (M : X.Modules) {V : X.Opens} (x : Γ(M, V)) :
    ((pullbackComp g f).inv.app M).app _ (localPullback (g ≫ f) _ _ x) = localPullback g _ _
      (localPullback f _ _ x) := by
  have e := unit_conjugateEquiv ((pullbackPushforwardAdjunction f).comp
    (pullbackPushforwardAdjunction g))
    (pullbackPushforwardAdjunction (g ≫ f)) (pullbackComp g f).inv M
  rw [conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at e
  exact (congrArg (fun k ↦ k.app V x) e).symm

/-- Identity reindexing on a positive section agrees with transport of its label. -/
lemma reindexed_id {a : A.obj.obj (op S)} {V : S.left.Opens} (x : Γ((E.chart S).module a, V)) :
    transport (E.chart S) (ConcreteCategory.congr_hom (A.obj.map_id (op S)) a) (reindexed E
      (𝟙 S) x) = x := by
  have e := congrArg (fun m : (Scheme.Modules.pullback (𝟙 S.left)).obj ((E.chart S).module a) ⟶ _
    ↦ m.app V (localPullback (𝟙 S.left) _ _ x)) (E.identity S a)
  exact e.trans (pull_id_elem _ x)

/-- Reindexing a positive section twice agrees with reindexing along the composite. -/
lemma reindexed_comp (f : T ⟶ S) (g : W ⟶ T) {a : A.obj.obj (op S)} {V : S.left.Opens}
    (x : Γ((E.chart S).module a, V)) :
    transport (E.chart W) (mapComposition A f g a) (reindexed E (g ≫ f) x) = reindexed E g
      (reindexed E f x) := by
  let h := mapComposition A f g a
  let L := (E.chart S).module a
  let q := localPullback (g ≫ f).left _ _ x
  have coc := congrArg (fun m : (Scheme.Modules.pullback (g ≫ f).left).obj L ⟶ _ ↦ m.app _ q)
    (E.composition f g a)
  have step := (congrArg (((Scheme.Modules.pullback g.left).map (E.reindex f a).hom).app _)
    (pull_comp_elem f.left g.left L x)).trans (pull_map g.left (E.reindex f a).hom (localPullback
      f.left _ _ x))
  have after : reindexed E (g ≫ f) x = transport (E.chart W) h.symm (reindexed E g (reindexed E f
    x)) :=
    coc.trans (congrArg (fun z ↦ transport (E.chart W) h.symm ((E.reindex g _).hom.app _ z)) step)
  exact (congrArg (transport (E.chart W) h) after).trans (untransport (E.chart W) h.symm _)

/-- The pullback identity comparison realizes the identity on the groupified weights. -/
lemma Tracks.pull_id {r : Rep v} (H : Realization (E.chart S) r) :
    Tracks (H.pullback E (𝟙 S)) H ((pullbackId S.left).hom.app H.line) := by
  let h := ConcreteCategory.congr_hom (A.obj.map_id (op S))
  apply Tracks.by_pull E (𝟙 S) H H (h r.num) (h r.den) _ (.leaf H.line) (.leaf _)
  intro V x b
  have ev := congrArg₂ H.act (pull_id_elem H.line x) (reindexed_id E b)
  exact (congrArg tag ev).trans ((congrArg tag (reindexed_id E (H.act x b)).symm).trans
    (tag_transport _ _))

/-- The pullback compositor realizes the equality of iterated and composite restrictions of
weights. -/
lemma Tracks.pull_comp (f : T ⟶ S) (g : W ⟶ T) {r : Rep v} (H : Realization (E.chart S) r) :
    Tracks (H.pullback E (g ≫ f)) ((H.pullback E f).pullback E g) ((pullbackComp g.left
      f.left).inv.app H.line) := by
  apply Tracks.by_pull E (g ≫ f) H ((H.pullback E f).pullback E g) (mapComposition A f g r.num)
    (mapComposition A f g r.den) _ (.leaf H.line) (.leaf _)
  intro V x d
  have eq₁ := congrArg₂ ((H.pullback E f).pullback E g).act (pull_comp_elem f.left g.left H.line
    x) (reindexed_comp E f g d)
  have eq₂ := (act_pull E g (H.pullback E f) (localPullback f.left _ _ x) (reindexed E f
    d)).trans
    (congrArg (reindexed E g) (act_pull E f H x d))
  exact (congrArg tag (eq₁.trans eq₂)).trans ((congrArg tag (reindexed_comp E f g (H.act x
    d)).symm).trans (tag_transport _ _))

end FractionDescent
end
