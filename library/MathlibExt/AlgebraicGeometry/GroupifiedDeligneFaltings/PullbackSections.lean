/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Probes

/-!
# Pullback on local probes

For a scheme morphism, local test sections of a module detect maps out of its pullback. A locally
normalized tensor pullback comparison preserves pure sections and, for an étale arrow of a
Deligne–Faltings structure, gives the expected pairing with a reindexed denominator.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsSheaves
open DeligneFaltingsCategories
open ModuleTensorPullbackSections ParabolicSheafCategories Scheme.Modules
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
variable {X Y : Scheme.{u}}

/-- A pulled-back module map acts on sections obtained by pullback as the original map does. -/
lemma pull_map {L M : Y.Modules} (f : X ⟶ Y) (a : L ⟶ M) {U : Y.Opens} (s : Γ(L, U)) :
    ((Scheme.Modules.pullback f).map a).app _ (localPullback f _ _ s) = localPullback f _ _
      (a.app U s) :=
  (congrArg (fun k ↦ k.app U s) ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality
    a)).symm

/-- The pullback adjunction makes the images of the original probes detect morphisms. -/
lemma Probes.detect_pull {L : Y.Modules} {M : X.Modules} (p : Probes L) (f : X ⟶ Y)
    {a b : (Scheme.Modules.pullback f).obj L ⟶ M} (h : ∀ (U : Y.Opens) (x : p.args U),
      a.app _ (localPullback f _ _ (p.readout x)) = b.app _ (localPullback f _ _ (p.readout x))) :
        a = b :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective (p.detect h)

/-- The supplied tensor pullback comparison preserves pure pulled-back sections. -/
lemma pull_tensor {L M : Y.Modules} (f : X ⟶ Y) (C : PullbackTensorData f) {U : Y.Opens}
    (s : Γ(L, U)) (t : Γ(M, U)) :
    (C.comparison L M).hom.app _ (localPullback f _ _ (localTensor _ _ _ s t)) = localTensor _ _ _
      (localPullback f _ _ s) (localPullback f _ _ t) := by
  have reflSpec (B : Y.Modules) (x : Γ(B, U)) :
      localPullbackOn f B U (f ⁻¹ᵁ U) le_rfl x = localPullback f _ _ x :=
    ConcreteCategory.congr_hom (((Scheme.Modules.pullback f).obj B).presheaf.map_id _)
      (localPullback f _ _ x)
  have h := C.local_normalization L M U (f ⁻¹ᵁ U) le_rfl s t
  rw [reflSpec, reflSpec, reflSpec] at h
  exact h

/-- A section identified by the forward map of an isomorphism is recovered by the inverse. -/
lemma iso_inv_apply {M N : X.Modules} (e : M ≅ N) {U : X.Opens} {x : Γ(M, U)} {y : Γ(N, U)}
    (h : e.hom.app U x = y) : e.inv.app U y = x :=
  (congrArg (e.inv.app U) h.symm).trans (congrArg (fun f : M ⟶ M ↦ f.app U x) e.hom_inv_id)

variable {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A) {S T : X.Etale} (f : T ⟶ S)
variable {V : S.left.Opens}

/-- Reindex a section, including the fixed comparison of the positive chart modules. -/
def reindexed {a : A.obj.obj (op S)} (x : Γ((E.chart S).module a, V)) :=
  (E.reindex f a).hom.app _ (localPullback f.left _ _ x)

/-- The tensor comparison with the denominator normalized by the chart reindexing. -/
def pullDen (L : S.left.Modules) (b : A.obj.obj (op S)) :=
  (E.tensorPullback f).comparison L ((E.chart S).module b) ≪≫
    NativeTensorComparisons.tensorIso (Iso.refl _) (E.reindex f b)

/-- Pullback of a pure tensor reindexes its denominator section. -/
lemma pullDen_elem {L : S.left.Modules} {b : A.obj.obj (op S)} (x : Γ(L, V))
    (d : Γ((E.chart S).module b, V)) :
    (pullDen E f L b).hom.app _ (localPullback f.left _ _ (localTensor _ _ _ x d)) = localTensor _
      _ _ (localPullback f.left _ _ x)
      (reindexed E f d) :=
  (congrArg ((tensorMap (𝟙 _) (E.reindex f b).hom).app _) (pull_tensor f.left (E.tensorPullback f)
    x d)).trans
    (tensorMap_elem _ _ _ _)

/-- Clearing the pulled-back fraction gives the reindexing of the original cleared section. -/
lemma act_pull {w : Groupification (A.obj.obj (op S))} {r : Rep w}
    (H : Realization (E.chart S) r) (x : Γ(H.line, V)) (d : Γ((E.chart S).module r.den, V)) :
    (H.pullback E f).act (localPullback f.left _ _ x) (reindexed E f d) = reindexed E f (H.act x
      d) := by
  have hi := iso_inv_apply (pullDen E f H.line r.den) (pullDen_elem E f x d)
  exact (congrArg ((E.reindex f r.num).hom.app _) ((congrArg
    (((Scheme.Modules.pullback f.left).map H.clear.hom).app _) hi).trans (pull_map f.left
      H.clear.hom (localTensor _ _ _ x d))))

end FractionDescent
end
