/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilSymmetry

@[expose] public noncomputable section

/-!
# Iterating a semilinear symmetry on a pulled-back bundle
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
open Scheme.Modules

universe u
variable {X Y : Scheme.{u}} {M N : X.Modules} {s t : X ⟶ X} {W : X.Opens}

private theorem semi_id (M : X.Modules) (W : X.Opens) (h : (𝟙 X : X ⟶ X) ⁻¹ᵁ W = W)
    (x : Γ(M, W)) : semilinearSection (𝟙 X) ((pullbackId X).hom.app M) W h x = x := by
  have e := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction
    (𝟙 X)) (pullbackId X).hom M
  rw [conjugateEquiv_pullbackId_hom] at e
  have he : ((pullbackId X).hom.app M).app W (localPullback (𝟙 X) M W x) = x :=
    (congrArg (fun f ↦ f.app W x) e).symm
  change M.presheaf.map (𝟙 (op W)) (((pullbackId X).hom.app M).app W _) = _
  rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, he]

private theorem semi_comp (f : (pullback s).obj M ⟶ M) (g : (pullback t).obj M ⟶ M)
    (hs : s ⁻¹ᵁ W = W) (ht : t ⁻¹ᵁ W = W) (hst : (s ≫ t) ⁻¹ᵁ W = W) (x : Γ(M, W)) :
    semilinearSection (s ≫ t) ((pullbackComp s t).inv.app M ≫ (pullback s).map g ≫ f) W hst x =
      semilinearSection s f W hs (semilinearSection t g W ht x) := by
  let y := localPullback t M W x
  let i : W ⟶ t ⁻¹ᵁ W := homOfLE ht.symm.le
  let j := homOfLE (s.preimage_mono ht.symm.le)
  have hres : localPullback s M W (M.presheaf.map (eqToHom ht.symm).op (g.app _ y)) =
      ((pullback s).obj M).presheaf.map j.op (localPullback s M _ (g.app _ y)) :=
    (ModulesCohomology.rs_localPullback s M ht.symm.le _).symm
  let v := localPullback s M (t ⁻¹ᵁ W) (g.app _ y)
  let z := ((pullbackComp s t).inv.app M).app ((s ≫ t) ⁻¹ᵁ W) (localPullback (s ≫ t) M W x)
  have hz : z = localPullback s _ _ y :=
    Scheme.Modules.PullSections.pullbackComp_inv_app_localPullback s t M W x
  have he : ((pullback s).map g).app (s ⁻¹ᵁ t ⁻¹ᵁ W) z = v :=
    (congrArg (((pullback s).map g).app (s ⁻¹ᵁ t ⁻¹ᵁ W)) hz).trans
      (StableBundleModuli.Internal.localPullback_naturality s g _ y)
  have hr : f.app (s ⁻¹ᵁ W) (localPullback s M W (semilinearSection t g W ht x)) =
      M.presheaf.map j.op (f.app (s ⁻¹ᵁ t ⁻¹ᵁ W) v) :=
    (congrArg (f.app (s ⁻¹ᵁ W)) hres).trans (ModulesCohomology.app_rs f (leOfHom j) v)
  refine (congrArg (M.presheaf.map (eqToHom hst.symm).op) (congrArg (f.app _) he)).trans ?_
  exact (ModulesCohomology.res_res M j (eqToHom hs.symm) (homOfLE hst.symm.le)
    (f.app _ v)).symm.trans
    (congrArg (M.presheaf.map (eqToHom hs.symm).op) hr.symm)

private theorem semi_iterate (s : X ⟶ X) (f : (pullback s).obj M ⟶ M) (m : ℕ) :
    ∃ g : (pullback (iterHom s m)).obj M ⟶ M, ∀ (W : X.Opens) (h : s ⁻¹ᵁ W = W),
      ∃ h' : iterHom s m ⁻¹ᵁ W = W, ∀ x : Γ(M, W), semilinearSection (iterHom s m) g W h' x =
        (semilinearSection s f W h)^[m] x := by
  induction m with
  | zero => exact ⟨(pullbackId X).hom.app M, fun W _ ↦ ⟨rfl, semi_id M W rfl⟩⟩
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨(pullbackComp s (iterHom s m)).inv.app M ≫ (pullback s).map g ≫ f, fun W h ↦ ?_⟩
    obtain ⟨ht, he⟩ := hg W h
    have hst : (s ≫ iterHom s m) ⁻¹ᵁ W = W := by
      change s ⁻¹ᵁ iterHom s m ⁻¹ᵁ W = W
      rw [ht, h]
    refine ⟨hst, fun x ↦ ?_⟩
    exact (semi_comp f g h ht hst x).trans ((congrArg (semilinearSection s f W h) (he x)).trans
      (Function.iterate_succ_apply' _ _ _).symm)

-- An action on a periodic base yields an ordinary endomorphism after a full period.
private theorem periodic_endo (s : X ⟶ X) (f : (pullback s).obj M ⟶ M) {n : ℕ}
    (hn : iterHom s n = 𝟙 _) :
    ∃ a : M ⟶ M, ∀ (W : X.Opens) (h : s ⁻¹ᵁ W = W) (x : Γ(M, W)),
      a.app W x = (semilinearSection s f W h)^[n] x := by
  have hh := semi_iterate s f n
  rw [hn] at hh
  obtain ⟨g, hg⟩ := hh
  let e := (pullbackId X).app M
  let a := e.inv ≫ g
  refine ⟨a, fun W h x ↦ ?_⟩
  obtain ⟨h', he⟩ := hg W h
  rw [← he]
  have h1 := congrArg (a.app W) (semi_id M W h' x)
  rw [← h1]
  unfold semilinearSection
  erw [ModulesCohomology.app_rs a h'.symm.le]
  have hw : (pullbackId X).hom.app M ≫ a = g := e.hom_inv_id_assoc _
  exact congrArg (M.presheaf.map (eqToHom h'.symm).op)
    (congrArg (fun k ↦ Scheme.Modules.Hom.app k _ (localPullback (𝟙 X) M W x)) hw)

-- The canonical action on a pullback has trivial full iterate on every invariant open.
theorem canonical_period (s : X ⟶ X) (q : X ⟶ Y) (h : s ≫ q = q) (F : Y.Modules)
    {n : ℕ} (hn : iterHom s n = 𝟙 _) (W : X.Opens) (hw : s ⁻¹ᵁ W = W)
    (x : Γ((pullback q).obj F, W)) :
    (semilinearSection s (((pullbackComp s q).app F).hom ≫ ((pullbackCongr h).app F).hom)
      W hw)^[n] x = x := by
  let f := ((pullbackComp s q).app F).hom ≫ ((pullbackCongr h).app F).hom
  obtain ⟨a, ha⟩ := periodic_endo s f hn
  have hid : a = 𝟙 _ := by
    let adj := pullbackPushforwardAdjunction q
    apply (adj.homEquiv F _).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit]
    ext U u
    have hs : s ⁻¹ᵁ q ⁻¹ᵁ U = q ⁻¹ᵁ U := congrArg (fun t : X ⟶ Y ↦ t ⁻¹ᵁ U) h
    have hfix := semilinearSection_fix s q h F U u _ hs le_rfl
    have hmap : ((pullback q).obj F).presheaf.map (homOfLE (le_refl (q ⁻¹ᵁ U))).op = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [hmap, ConcreteCategory.id_apply] at hfix
    change a.app (q ⁻¹ᵁ U) (localPullback q F U u) = localPullback q F U u
    rw [ha _ hs, Function.iterate_fixed hfix]
  rw [← ha W hw, hid]
  rfl

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
