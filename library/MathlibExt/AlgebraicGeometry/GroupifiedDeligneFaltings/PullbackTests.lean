/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.PullbackComparison
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Samples

/-!
# Detecting a cartesian comparison on positive local inputs

For a Deligne–Faltings structure on the small étale site, normalized comparisons from a
pulled-back realization with matching labels can be tested on generating sections before
pullback. Positive reindexing and the tensor pullback comparison pass this test.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open DeligneFaltingsSheaves ParabolicSheafCategories Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)
variable {S T : X.Etale} (f : T ⟶ S) {v : Groupification (A.obj.obj (op S))} {w : Groupification
  (A.obj.obj (op T))}

/-- Test a comparison out of a pullback on generating sections before pulling back. -/
lemma Tracks.by_pull {r : Rep v} {s : Rep w} (H : Realization (E.chart S) r) (K : Realization
    (E.chart T) s)
    (hn : A.obj.map f.op r.num = s.num) (hd : A.obj.map f.op r.den = s.den)
    (m : (Scheme.Modules.pullback f.left).obj H.line ⟶ K.line) (l : Samples H.line)
    (d : Samples ((E.chart S).module r.den)) (h : ∀ (U : S.left.Opens) (x : l.probes.args U)
      (a : d.probes.args U),
      tag (K.act (m.app _ (localPullback f.left _ _ (l.value x))) (transport (E.chart T) hd
        (reindexed E f (d.value a)))) =
      tag (reindexed E f (H.act (l.value x) (d.value a)))) : Tracks (H.pullback E f) K m := by
  apply Tracks.of_labels (H.pullback E f) K hn hd m
  apply pullDen_detect E f (b := r.den) l.probes d.probes
  intro U x a
  rw [l.correct, d.correct]
  let px := localPullback f.left _ _ (l.value x)
  let da := reindexed E f (d.value a)
  have p := act_pull E f H (l.value x) (d.value a)
  have q := (h U x a).trans (tag_transport hn (reindexed E f (H.act (l.value x) (d.value a)))).symm
  exact (congrArg (K.clear.hom.app _) (tensorMap_elem m (eqToHom (congrArg (E.chart T).module hd))
    px da)).trans
    ((tag_injective q).trans (congrArg (transport (E.chart T) hn) p.symm))

/-- The reindexing supplied by the chart is the comparison for a positive fraction. -/
lemma Tracks.pull_pos (a : A.obj.obj (op S)) :
    Tracks ((posReal (E.chart S) a).pullback E f) (posReal (E.chart T) (A.obj.map f.op a))
      (E.reindex f a).hom := by
  apply Tracks.by_pull E f (posReal (E.chart S) a) (posReal (E.chart T) (A.obj.map f.op a)) rfl
    (map_one (A.obj.map f.op).hom) (E.reindex f a).hom (.leaf _) (.leaf _)
  intro U x d
  change Γ((E.chart S).module a, U) at x
  change Γ((E.chart S).module 1, U) at d
  let ρ := (A.obj.map f.op).hom
  let p := reindexed E f x
  let b := reindexed E f d
  have h' : ρ a * ρ 1 = ρ a := by rw [map_one, mul_one]
  have h := reindexed_push E f (mul_one a) x d h'
  refine (tag_pos_act (D := E.chart T) (ρ a) p (transport _ ρ.map_one b)).trans ?_
  exact (congrArg (tag p * ·) (tag_transport ρ.map_one b)).trans
    ((tag_push h' p b).symm.trans (congrArg tag h.symm))

/-- The supplied tensor pullback comparison is the normalized map between product realizations. -/
lemma Tracks.pull_product {v' : Groupification (A.obj.obj (op S))} {r : Rep v} {s : Rep v'}
    (H : Realization (E.chart S) r) (K : Realization (E.chart S) s) :
    Tracks ((H.prod (E.chart S) K).pullback E f) ((H.pullback E f).prod (E.chart T) (K.pullback E
      f))
      ((E.tensorPullback f).comparison H.line K.line).hom := by
  let ρ := (A.obj.map f.op).hom
  let m := ((E.tensorPullback f).comparison H.line K.line).hom
  apply Tracks.by_pull E f (H.prod (E.chart S) K) ((H.pullback E f).prod (E.chart T) (K.pullback E
    f))
    (map_mul ρ _ _) (map_mul ρ _ _) m ((Samples.leaf H.line).pair (.leaf K.line))
    ((Samples.leaf ((E.chart S).module r.den)).prod (.leaf ((E.chart S).module s.den)))
  rintro U ⟨x, y⟩ ⟨d, e⟩
  have hd : transport (E.chart T) (map_mul ρ r.den s.den) (reindexed E f (mulElem _ d e)) =
      mulElem (E.chart T) (reindexed E f d) (reindexed E f e) :=
    (congrArg (transport (E.chart T) (map_mul ρ _ _)) (reindexed_mul E f d e)).trans (untransport
      _ _ _)
  let L := H.pullback E f
  let M := K.pullback E f
  have h₁ := (congrArg₂ (L.prod (E.chart T) M).act (pull_tensor f.left (E.tensorPullback f) x y)
    hd).trans
    (L.act_prod M (localPullback f.left _ _ x) (localPullback f.left _ _ y) (reindexed E f
      d) (reindexed E f e))
  have h₂ := congrArg₂ (mulElem (E.chart T)) (act_pull E f H x d) (act_pull E f K y e)
  have h₃ := (congrArg (reindexed E f) (H.act_prod K x y d e)).trans (reindexed_mul E f (H.act x
    d) (K.act y e))
  exact (congrArg tag (h₁.trans h₂)).trans
    ((tag_transport (map_mul ρ _ _).symm _).symm.trans (congrArg tag h₃.symm))

end FractionDescent
end
