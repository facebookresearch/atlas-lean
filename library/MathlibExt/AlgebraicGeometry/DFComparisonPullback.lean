/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DenominatorRootStacks
import MathlibExt.AlgebraicGeometry.DFComparisonEntries

/-!
# Pulling back a Deligne–Faltings comparison

Assume `HasInverseImage` for every scheme morphism and fix native Deligne–Faltings
inverse-image functors `I`. Let `h` be a monoidal cartesian comparison of structures `P` and
`Q` along a map `k : M ⟶ N` of sheaves of commutative monoids on the small étale site of `Z`.
For `f : Y ⟶ Z`, let `p` and `q` be the pullback data supplied by `I` for `P` and `Q`.

Pulling back entries along the base-change projections defines `projectionMap p q`.
The adjoint transpose of `graph h ≫ projectionMap p q` maps the pullback of `M` into the
sheaf of entries for the pulled-back structures. Its projections are the identity and the
pullback of `k`. This yields a comparison along the pullback of `k` whose entry at each
generator is the pullback of the corresponding entry of `h`.
-/

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves
open MathlibExt.AlgebraicGeometry.DenominatorRootFamilies
open MathlibExt.AlgebraicGeometry.DenominatorRootStacks
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsInverseImages

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace MathlibExt.AlgebraicGeometry.DFComparison

open _root_.AlgebraicGeometry.Scheme.Modules

variable {Y Z : Scheme.{u}} {f : Y ⟶ Z} [HasInverseImage f]
  {M N : DeligneFaltingsSheaves.MonoidSheaf Z} {P : Structure M} {Q : Structure N}
  (p : PullbackData P f) (q : PullbackData Q f)

private def project (U : Z.Etale) : Transport (projection f U) (generator f M U)
    (P.chart U) (p.pulled.chart ((etaleBaseChange f).obj U)) where
  tensor := p.tensorPullback U
  cmp := p.comparison U
  section_eq := p.section_eq U
  unit := p.unit U
  mul := p.multiplication U

private abbrev onEntries (U : Z.Etale) :
    At P Q U →* At p.pulled q.pulled ((etaleBaseChange f).obj U) :=
  (project p U).map (project q U)

private lemma onEntries_sq (U : Z.Etale) (x : At P Q U) :
    (p.comparison U x.fst).hom ≫ (onEntries p q U x).iso.hom =
      (pullback (projection f U)).map x.iso.hom ≫ (q.comparison U x.snd).hom :=
  Transport.square (project p U) (project q U) x

variable {U V : Z.Etale} (a : V ⟶ U)

private def projectionSquare (f : Y ⟶ Z) :
    pullback a.left ⋙ pullback (projection f V) ≅
      pullback (projection f U) ⋙ pullback ((etaleBaseChange f).map a).left :=
  pullbackComp (projection f V) a.left ≪≫
    eqToIso (congrArg pullback (projection_naturality f a).symm) ≪≫
      (pullbackComp ((etaleBaseChange f).map a).left (projection f U)).symm

private lemma cartesian (x : M.obj.obj (op U)) :
    (pullback (projection f V)).map (P.reindex a x).hom ≫ (p.comparison V (M.obj.map a.op x)).hom =
    (projectionSquare a f).hom.app ((P.chart U).module x) ≫
      (pullback ((etaleBaseChange f).map a).left).map (p.comparison U x).hom ≫
      (p.pulled.reindex ((etaleBaseChange f).map a) (generator f M U x)).hom ≫
      eqToHom (congrArg (p.pulled.chart ((etaleBaseChange f).obj V)).module
        (generator_naturality f M a x)) := by
  rw [p.cartesian]
  simp only [projectionSquare, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, NatTrans.comp_app,
    eqToHom_app, Category.assoc]

private lemma onEntries_res (x : At P Q U) :
    res p.pulled q.pulled ((etaleBaseChange f).map a) (onEntries p q U x) =
      onEntries p q V (res P Q a x) := by
  let g := (etaleBaseChange f).map a
  let y := onEntries p q U x
  let z := res P Q a x
  apply Entry.ext (generator_naturality f M a x.fst) (generator_naturality f N a x.snd)
  rw [← cancel_epi (p.pulled.reindex g y.fst).hom, ← Category.assoc, res_iso, Category.assoc,
    ← cancel_epi ((pullback g.left).map (p.comparison U x.fst).hom), ← Category.assoc,
    ← Functor.map_comp, onEntries_sq, Functor.map_comp, Category.assoc]
  rw [← cancel_epi ((projectionSquare a f).hom.app ((P.chart U).module x.fst))]
  have n := (projectionSquare a f).hom.naturality x.iso.hom
  simp only [Functor.comp_map] at n
  rw [← Category.assoc, ← n, Category.assoc]
  have h := cartesian p a x.fst
  have k := cartesian q a x.snd
  erw [← k]
  have h' := congrArg (· ≫ (onEntries p q V z).iso.hom) h
  simp only [Category.assoc] at h'
  erw [← h']
  erw [onEntries_sq p q V z]
  rw [← Category.assoc, ← Functor.map_comp, ← res_iso, Functor.map_comp, Category.assoc]
  rfl

private abbrev direct (f : Y ⟶ Z) [HasInverseImage f] :=
  (etaleBaseChange f).sheafPushforwardContinuous CommMonCat.{u}
    Z.smallEtaleTopology Y.smallEtaleTopology

private def projectionMap : sheaf P Q ⟶ (direct f).obj (sheaf p.pulled q.pulled) where
  hom := {
    app := fun U => CommMonCat.ofHom (onEntries p q U.unop)
    naturality := by
      intro U V a
      apply ConcreteCategory.hom_ext
      exact fun x => (onEntries_res p q a.unop x).symm }

variable {k : M ⟶ N} (h : ComparisonAlong k P Q)

private lemma transpose :
    ∃ c : ComparisonAlong ((monoidPullback f).map k) p.pulled q.pulled,
      ∀ (U : Z.Etale) (a : M.obj.obj (op U)),
        entry c ((etaleBaseChange f).obj U) (generator f M U a) =
          onEntries p q U (entry h U a) := by
  let T := sheaf p.pulled q.pulled
  let b : M ⟶ (direct f).obj T := graph h ≫ projectionMap p q
  let s := ((adjunction f).homEquiv M T).symm b
  have hs : (adjunction f).homEquiv M T s = b := ((adjunction f).homEquiv M T).apply_symm_apply b
  have left : s ≫ fst p.pulled q.pulled = 𝟙 _ := by
    apply ((adjunction f).homEquiv M _).injective
    rw [Adjunction.homEquiv_naturality_right, hs, Adjunction.homEquiv_unit,
      CategoryTheory.Functor.map_id]
    refine Eq.trans ?_ (Category.comp_id ((adjunction f).unit.app M)).symm
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have right : s ≫ snd p.pulled q.pulled = (monoidPullback f).map k := by
    apply ((adjunction f).homEquiv M _).injective
    rw [Adjunction.homEquiv_naturality_right, hs, Adjunction.homEquiv_unit]
    refine Eq.trans ?_ ((adjunction f).unit.naturality k)
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  obtain ⟨c, hc⟩ := exists_comparison _ s left right
  refine ⟨c, fun U a => (hc _ _).trans ?_⟩
  rw [Adjunction.homEquiv_unit] at hs
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) hs) (op U)) a

end MathlibExt.AlgebraicGeometry.DFComparison

open MathlibExt.AlgebraicGeometry.DFComparison

/-- Pull actual monoidal/cartesian DF comparisons along the fixed native functors. -/
public def dfComparisonPullback
    [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
    (I : NativeDFImages.{u}) (Y Z : Scheme.{u}) (f : Y ⟶ Z)
    (M N : DeligneFaltingsSheaves.MonoidSheaf Z) (k : M ⟶ N)
    (P : Structure M) (Q : Structure N) (h : ComparisonAlong k P Q) :
    PullbackComparison I f k P Q h := by
  apply Classical.choice
  let p := (I Y Z f M).object P
  let q := (I Y Z f N).object Q
  obtain ⟨c, hc⟩ := DFComparison.transpose p q h
  refine ⟨⟨c, fun U a => congrArg Entry.snd (hc U a), fun U a => ?_⟩⟩
  have w := Entry.square (hc U a)
  rw [eqToHom_refl, Category.id_comp] at w
  exact (onEntries_sq p q U (entry h U a)).symm.trans
    (congrArg ((p.comparison U a).hom ≫ ·) w.symm)
