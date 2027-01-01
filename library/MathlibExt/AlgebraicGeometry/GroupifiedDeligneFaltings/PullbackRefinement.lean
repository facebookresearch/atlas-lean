/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ProductSections
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.PullbackSections
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Comparison

/-!
# Clearing a denominator after étale pullback

For a Deligne–Faltings structure on the small étale site, clearing a fraction after refinement
and pullback agrees with clearing it after pullback and the reindexed refinement.
-/

@[expose] public noncomputable section
open CategoryTheory Opposite Algebra AlgebraicGeometry
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts DeligneFaltingsCategories DeligneFaltingsSheaves
open ParabolicSheafCategories
open Scheme.Modules
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)
variable {S T : X.Etale} (f : T ⟶ S) {V : S.left.Opens}

/-- Reindexing commutes with transport along equality of positive labels. -/
lemma reindexed_transport {a b : A.obj.obj (op S)} (h : a = b) (x : Γ((E.chart S).module a, V)) :
    reindexed E f (transport _ h x) = transport (E.chart T) (congrArg (A.obj.map f.op) h)
      (reindexed E f x) := by
  cases h; rfl

/-- Positive chart reindexing preserves multiplication of local sections. -/
lemma reindexed_mul {a b : A.obj.obj (op S)} (x : Γ((E.chart S).module a, V)) (y : Γ((E.chart
    S).module b, V)) :
    reindexed E f (mulElem _ x y) = push (map_mul (A.obj.map f.op).hom a b).symm (reindexed E f x)
      (reindexed E f y) := by
  let L := (E.chart S).module a
  let M := (E.chart S).module b
  let z := localPullback f.left _ _ (localTensor _ _ _ x y)
  have h := congrArg (fun m : (Scheme.Modules.pullback f.left).obj (moduleTensor S.left L M) ⟶ _ ↦
    m.app _ z)
    (E.reindex_multiplication f a b)
  have lhs := congrArg ((E.reindex f (a * b)).hom.app _) (pull_map f.left ((E.chart
    S).multiplication a b).hom (localTensor _ _ _ x y))
  have rhs := (congrArg ((tensorMap (E.reindex f a).hom (E.reindex f b).hom).app _)
    (pull_tensor f.left (E.tensorPullback f) x y)).trans (tensorMap_elem _ _ _ _)
  refine lhs.symm.trans (h.trans ?_)
  exact congrArg (fun z ↦ transport (E.chart T) (map_mul (A.obj.map f.op).hom a b).symm
    (((E.chart T).multiplication _ _).hom.app _ z)) rhs

/-- Reindexing a transported product agrees with multiplying the reindexed factors. -/
lemma reindexed_push {a b c : A.obj.obj (op S)} (h : a * b = c) (x : Γ((E.chart S).module a, V))
    (y : Γ((E.chart S).module b, V)) (h' : A.obj.map f.op a * A.obj.map f.op b = A.obj.map f.op c) :
    reindexed E f (push h x y) = push h' (reindexed E f x) (reindexed E f y) := by
  cases h; exact reindexed_mul E f x y

/-- Send the label and both equations of a fraction refinement through a monoid map. -/
def mapArrow {P Q : CommMonCat.{u}} (k : P →* Q) {w : Groupification P} {r s : Rep w} (i : r ⟶ s) :
    mapRep k r ⟶ mapRep k s where
  factor := k i.factor
  num := (map_mul k _ _).symm.trans (congrArg k i.num)
  den := (map_mul k _ _).symm.trans (congrArg k i.den)

variable {w : Groupification (A.obj.obj (op S))} {r s : Rep w}

/-- Maps out of a pulled-back tensor with reindexed denominator are determined by
local sections before pullback. -/
lemma pullDen_detect {L : S.left.Modules} {b : A.obj.obj (op S)} {M : T.left.Modules}
    (l : Probes L) (d : Probes ((E.chart S).module b))
    {a c : moduleTensor T.left ((Scheme.Modules.pullback f.left).obj L) ((E.chart T).module
      (A.obj.map f.op b)) ⟶ M}
    (h : ∀ U (x : l.args U) (y : d.args U),
      a.app _ (localTensor _ _ _ (localPullback f.left _ _ (l.readout x)) (reindexed E f
        (d.readout y))) =
      c.app _ (localTensor _ _ _ (localPullback f.left _ _ (l.readout x)) (reindexed E f
        (d.readout y)))) : a = c := by
  let e := pullDen E f L b
  apply (cancel_epi e.hom).mp
  apply (l.pair d).detect_pull f.left
  rintro U ⟨x, y⟩
  have input := (congrArg (fun s ↦ e.hom.app _ (localPullback f.left _ _ s)) (l.pair_readout d x
    y)).trans
    (pullDen_elem E f (l.readout x) (d.readout y))
  exact (congrArg (a.app _) input).trans ((h U x y).trans (congrArg (c.app _) input.symm))

/-- Reindexing a refinement agrees with refining the reindexed clearing morphism. -/
lemma pull_along_clear (H : Realization (E.chart S) r) (i : r ⟶ s) :
    ((H.pullback E f).along (mapArrow (A.obj.map f.op).hom i)).clear.hom =
      ((H.along i).pullback E f).clear.hom := by
  let j := mapArrow (A.obj.map f.op).hom i
  apply pullDen_detect (b := s.den) E f (Probes.leaf H.line) (factorProbe (D := E.chart S) i.den)
  rintro U x ⟨d, z⟩
  erw [Probes.leaf_readout, factor_read]
  change ((H.pullback E f).along j).act (localPullback f.left _ _ x) (reindexed E f (push i.den d
    z)) =
    ((H.along i).pullback E f).act (localPullback f.left _ _ x) (reindexed E f (push i.den d z))
  have moved := reindexed_push E f i.den d z j.den
  refine (congrArg (((H.pullback E f).along j).act (localPullback f.left _ _ x)) moved).trans ?_
  refine ((H.pullback E f).act_along j (localPullback f.left _ _ x) (reindexed E f d) (reindexed E
    f z)).trans ?_
  refine (congrArg (fun y ↦ push j.num y (reindexed E f z)) (act_pull E f H x d)).trans ?_
  refine (reindexed_push E f i.num (H.act x d) z j.num).symm.trans ?_
  exact (congrArg (reindexed E f) (H.act_along i x d z).symm).trans (act_pull E f (H.along i) x
    (push i.den d z)).symm

end FractionDescent
end
