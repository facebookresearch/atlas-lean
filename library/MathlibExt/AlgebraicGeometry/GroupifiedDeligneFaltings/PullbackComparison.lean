/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.PullbackRefinement
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ProductComparison

/-!
# Étale pullback of comparisons of fractional lines

For a Deligne–Faltings structure on a monoid sheaf on the small étale site, module pullback along
any site arrow sends normalized comparisons of fraction realizations to normalized comparisons in
the target chart.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open DeligneFaltingsSheaves ParabolicSheafCategories Scheme.Modules
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)
variable {S T : X.Etale} (f : T ⟶ S) {w v : Groupification (A.obj.obj (op S))}

private lemma pull_clear_same {r : Rep w} (H K : Realization (E.chart S) r) (a : H.line ⟶ K.line)
    (h : tensorMap a (𝟙 ((E.chart S).module r.den)) ≫ K.clear.hom = H.clear.hom) :
    tensorMap ((Scheme.Modules.pullback f.left).map a) (𝟙 ((E.chart T).module (A.obj.map f.op
      r.den))) ≫
      (K.pullback E f).clear.hom = (H.pullback E f).clear.hom := by
  apply pullDen_detect E f (b := r.den) (.leaf H.line) (.leaf ((E.chart S).module r.den))
  intro U x d
  let x' := (Probes.leaf H.line).readout (U := U) x
  let d' := (Probes.leaf ((E.chart S).module r.den)).readout (U := U) d
  have hm := tensorMap_elem ((Scheme.Modules.pullback f.left).map a) (𝟙 ((E.chart T).module
    (A.obj.map f.op r.den)))
    (localPullback f.left _ _ x') (reindexed E f d')
  have hp := congrArg (fun s ↦ localTensor _ _ _ s (reindexed E f d')) (pull_map f.left a x')
  refine (congrArg ((K.pullback E f).clear.hom.app _) (hm.trans hp)).trans ?_
  exact (act_pull E f K (a.app U x') d').trans ((congrArg (reindexed E f) (act_of_clear h x'
    d')).trans (act_pull E f H x' d').symm)

/-- Pullback of a normalized comparison is normalized for the reindexed fractions. -/
lemma Tracks.pull {r : Rep v} {s : Rep w} {H : Realization (E.chart S) r} {K : Realization
    (E.chart S) s}
    {a : H.line ⟶ K.line} (h : Tracks H K a) :
    Tracks (H.pullback E f) (K.pullback E f) ((Scheme.Modules.pullback f.left).map a) := by
  have heq := h.choose
  cases heq
  let i := IsFiltered.leftToMax r s
  let j := IsFiltered.rightToMax r s
  let ρ := (A.obj.map f.op).hom
  apply Tracks.of_common (H.pullback E f) (K.pullback E f) (mapArrow ρ i) (mapArrow ρ j)
  have h' := pull_clear_same E f (H.along i) (K.along j) a (h.clear i j)
  exact (congrArg (tensorMap ((Scheme.Modules.pullback f.left).map a) (𝟙 _) ≫ ·) (pull_along_clear
    E f K j)).trans
    (h'.trans (pull_along_clear E f H i).symm)

end FractionDescent
end
