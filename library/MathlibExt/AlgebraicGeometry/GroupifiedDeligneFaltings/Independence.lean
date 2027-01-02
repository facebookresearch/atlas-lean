/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Probes

/-!
# Independence of the denominator-clearing comparison

For two realizations of the same groupification weight in a Deligne–Faltings chart, the
comparison obtained by clearing their denominators is independent of the common refinement and
composes through any third realization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Algebra AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories Scheme.Modules
open scoped TensorProduct
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
noncomputable section
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {D : DeligneFaltingsChart X P}
variable {w : Groupification P}

private def pushIso {a b c : P} (h : a * b = c) : moduleTensor X (D.module a) (D.module b) ≅
    D.module c :=
  D.multiplication a b ≪≫ eqToIso (congrArg D.module h)

private def twoDen {r s t : Rep w} (f : r ⟶ s) (g : s ⟶ t) :=
  let d := Probes.leaf (D.module r.den)
  let a := Probes.leaf (D.module f.factor)
  let b := Probes.leaf (D.module g.factor)
  (((d.pair a).post (pushIso (D := D) f.den)).pair b).post (pushIso (D := D) g.den)

/-- Successive stabilizations yield the same clearing morphism as the composite stabilization. -/
lemma Realization.clear_along_comp {r s t : Rep w} (H : Realization D r) (f : r ⟶ s) (g : s ⟶ t) :
    ((H.along f).along g).clear.hom = (H.along (f ≫ g)).clear.hom := by
  let tests := (Probes.leaf H.line).pair (twoDen (D := D) f g)
  apply tests.detect
  rintro U ⟨x, ⟨⟨b, y⟩, z⟩⟩
  have h : tests.readout (U := U) (x, ((b, y), z)) = localTensor _ _ _ x (push g.den (push f.den b
    y) z) := by
    dsimp only [tests, twoDen]
    erw [Probes.pair_readout, Probes.leaf_readout, Probes.post_readout, Probes.pair_readout,
      Probes.post_readout, Probes.pair_readout, Probes.leaf_readout, Probes.leaf_readout,
      Probes.leaf_readout]
    rfl
  erw [h]
  exact H.act_along_comp f g x b y z

/-- A morphism intertwining two clearing maps still intertwines them after refinement. -/
lemma Realization.compat_along {r s : Rep w} (H K : Realization D r) (a : H.line ⟶ K.line)
    (ha : tensorMap a (𝟙 (D.module r.den)) ≫ K.clear.hom = H.clear.hom) (i : r ⟶ s) :
    tensorMap a (𝟙 (D.module s.den)) ≫ (K.along i).clear.hom = (H.along i).clear.hom := by
  let e := NativeTensorComparisons.tensorIso (Iso.refl H.line) (pushIso (D := D) i.den)
  apply (cancel_epi e.hom).mp
  apply right_pair_ext
  intro U x d z
  have he : e.hom.app U (localTensor _ _ _ x (localTensor _ _ _ d z)) = localTensor _ _ _ x
    (push i.den d z) :=
    (tensorMap_elem (𝟙 H.line) _ x (localTensor _ _ _ d z)).trans rfl
  have step : (tensorMap a (𝟙 (D.module s.den))).app U (localTensor _ _ _ x (push (D := D) i.den d
    z)) =
      localTensor _ _ _ (a.app U x) (push (D := D) i.den d z) := tensorMap_elem _ _ _ _
  have ha' := congrArg (fun m : moduleTensor X H.line (D.module r.den) ⟶ D.module r.num ↦ m.app U
    (localTensor _ _ _ x d)) ha
  change K.clear.hom.app U ((tensorMap a (𝟙 (D.module r.den))).app U (localTensor _ _ _ x d))
    = H.act x d
    at ha'
  erw [tensorMap_elem, Hom.id_app, ConcreteCategory.id_apply] at ha'
  change K.act (a.app U x) d = H.act x d at ha'
  change (K.along i).clear.hom.app U ((tensorMap a _).app U (e.hom.app U _)) = (H.along
    i).clear.hom.app U (e.hom.app U _)
  erw [he, step]
  exact (K.act_along i (a.app U x) d z).trans ((congrArg (fun y ↦ push i.num y z) ha').trans
    (H.act_along i x d z).symm)

/-- Passing to a further common refinement does not change the comparison. -/
lemma Realization.compareAt_post {r s t m : Rep w} (H : Realization D r) (K : Realization D s)
    (i : r ⟶ t) (j : s ⟶ t) (p : t ⟶ m) : (H.compareAt K i j).hom = (H.compareAt K (i ≫ p) (j
      ≫ p)).hom := by
  apply Realization.compareAt_unique
  let a : H.line ⟶ K.line := (H.compareAt K i j).hom
  have hbase : tensorMap a (𝟙 (D.module t.den)) ≫ (K.along j).clear.hom = (H.along i).clear.hom :=
    H.compareAt_spec K i j
  change tensorMap a (𝟙 (D.module m.den)) ≫ (K.along (j ≫ p)).clear.hom = _
  generalize a = b at hbase ⊢
  have extend := (H.along i).compat_along (K.along j) b (by exact hbase) p
  exact ((congrArg (tensorMap b (𝟙 (D.module m.den)) ≫ ·) (K.clear_along_comp j p)).symm.trans
    (extend.trans (H.clear_along_comp i p)))

/-- The comparison does not depend on the common refinement, even for noncancellative monoids. -/
lemma Realization.compareAt_independent {r s t m : Rep w} (H : Realization D r) (K : Realization D
    s)
    (i : r ⟶ t) (j : s ⟶ t) (i' : r ⟶ m) (j' : s ⟶ m) :
    (H.compareAt K i j).hom = (H.compareAt K i' j').hom := by
  obtain ⟨_, a, b, hi, hj⟩ := IsFiltered.bowtie i i' j j'
  rw [H.compareAt_post K i j a, H.compareAt_post K i' j' b, hi, hj]

/-- Comparison through a third realization agrees with direct comparison. -/
lemma Realization.compare_trans {r s t : Rep w} (H : Realization D r) (K : Realization D s)
    (L : Realization D t) :
    (H.compare K).hom ≫ (K.compare L).hom = (H.compare L).hom := by
  let m := IsFiltered.max (IsFiltered.max r s) t
  let i : r ⟶ m := IsFiltered.leftToMax _ _ ≫ IsFiltered.leftToMax _ _
  let j : s ⟶ m := IsFiltered.rightToMax _ _ ≫ IsFiltered.leftToMax _ _
  let k : t ⟶ m := IsFiltered.rightToMax _ _
  unfold Realization.compare
  rw [H.compareAt_independent K _ _ i j, K.compareAt_independent L _ _ j k,
    H.compareAt_independent L _ _ i k]
  exact Realization.compareAt_trans H K L i j k

end
end FractionDescent

end
