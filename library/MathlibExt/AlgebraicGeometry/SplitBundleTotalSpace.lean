/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralModuleTotalSpaces
import MathlibExt.AlgebraicGeometry.FreeSheafCoordinates
import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.LocalPull
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Total spaces of direct summands of finite free sheaves

The sections induced by the free generators span after any base change. Their linear
combinations commute with the pullback used in the universal property of the total space.
This exhibits the base change of the total space as a scheme retract of affine space.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.GeneralModuleTotalSpaces.TotalSpace

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open CoherentCurveLinearSeries GenericSectionMaps GeneralMotivicBundleFrameMaps
open ModuleTensorPullbackSections AlgebraicBundleGeometry

variable {X T U Y Z : Scheme.{0}} {E : X.Modules} {n : ℕ}

private abbrev atTop {M N : X.Modules} (u : M ⟶ N) (s : Γ(M, ⊤)) : Γ(N, ⊤) := u.app ⊤ s

private abbrev pull (f : T ⟶ X) {M : X.Modules} (s : Γ(M, ⊤)) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) := localPullback f M ⊤ s

private abbrev unitSection (X : Scheme.{0}) : Γ(structureModule X, ⊤) := (1 : Γ(X, ⊤))

private lemma pull_at_one (f : T ⟶ X) (a : structureModule X ⟶ E) :
    pull f (atTop a (unitSection X)) =
      atTop ((Scheme.Modules.pullback f).map a)
        (atTop (pullbackUnit T X f).inv (unitSection T)) := by
  have h := LineSectionBaseChange.pull_section f a ⊤ ⊤ le_rfl
  change ((Scheme.Modules.pullback f).obj E).presheaf.map (𝟙 (Opposite.op ⊤))
    (pull f (atTop a (unitSection X))) = _ at h
  rw [((Scheme.Modules.pullback f).obj E).presheaf.map_id] at h
  exact h

private lemma pull_smul (f : T ⟶ X) (s : Γ(E, ⊤)) (c : Γ(X, ⊤)) :
    pull f (c • s) = f.appTop c • pull f s :=
  Scheme.Modules.Hom.app_smul _ _ _

private lemma pull_comp (g : T ⟶ U) (p : U ⟶ X) (s : Γ(E, ⊤)) :
    atTop ((Scheme.Modules.pullbackComp g p).hom.app E) (pull g (pull p s)) =
      pull (g ≫ p) s := by
  let i := (Scheme.Modules.pullbackComp g p).app E
  have h : atTop i.inv (pull (g ≫ p) s) = pull g (pull p s) :=
    Scheme.Modules.PullSections.pullbackComp_inv_app_localPullback g p E ⊤ s
  rw [← h]
  exact congrArg (fun a ↦ atTop a (pull (g ≫ p) s)) i.inv_hom_id

private lemma pulledSection_eq (p : U ⟶ X) (s : Γ((Scheme.Modules.pullback p).obj E, ⊤))
    (g : T ⟶ U) : pulledSection E p s (g ≫ p) g rfl =
      atTop ((Scheme.Modules.pullbackComp g p).hom.app E) (pull g s) := by
  let t := topSectionHom U _ s
  have ht : atTop t (unitSection U) = s := homSection_sectionHom (Over.mk U.toSpecΓ) _ _
  change atTop ((Scheme.Modules.pullbackComp g p).hom.app E)
    (atTop ((Scheme.Modules.pullback g).map t) (atTop (pullbackUnit T U g).inv (unitSection T))) = _
  rw [← pull_at_one, ht]

private def combine (a : Fin n → Γ(E, ⊤)) (f : T ⟶ X) (v : Fin n → Γ(T, ⊤)) :
    Γ((Scheme.Modules.pullback f).obj E, ⊤) := ∑ i, v i • pull f (a i)

private lemma pulledSection_combine (a : Fin n → Γ(E, ⊤)) (p : U ⟶ X) (v : Fin n → Γ(U, ⊤))
    (g : T ⟶ U) (f : T ⟶ X) (h : g ≫ p = f) :
    pulledSection E p (combine a p v) f g h = combine a f (g.appTop ∘ v) := by
  subst f
  rw [pulledSection_eq]
  let α : Γ((Scheme.Modules.pullback p).obj E, ⊤) →+
      Γ((Scheme.Modules.pullback (g ≫ p)).obj E, ⊤) :=
    (((Scheme.Modules.pullbackComp g p).hom.app E).app ⊤).hom.comp
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        ((Scheme.Modules.pullback p).obj E)).app ⊤).hom
  change α (∑ i, v i • pull p (a i)) = ∑ i, _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change atTop ((Scheme.Modules.pullbackComp g p).hom.app E) (pull g (v i • pull p (a i))) = _
  rw [pull_smul]
  exact (Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg (fun x ↦ g.appTop (v i) • x)
    (pull_comp g p (a i)))

private lemma combine_surjective (a : Fin n → (structureModule X ⟶ E))
    (b : Fin n → (E ⟶ structureModule X)) (h : ∑ i, b i ≫ a i = 𝟙 E) (f : T ⟶ X) :
    Function.Surjective (combine (fun i ↦ atTop (a i) (unitSection X)) f) := by
  intro s
  let F := Scheme.Modules.pullback f
  let u := pullbackUnit T X f
  let v : Fin n → Γ(T, ⊤) := fun i ↦ atTop u.hom (atTop (F.map (b i)) s)
  let ev : (F.obj E ⟶ F.obj E) →+ Γ(F.obj E, ⊤) :=
    { toFun := fun m ↦ atTop m s, map_zero' := rfl, map_add' := by intros; rfl }
  refine ⟨v, ?_⟩
  have he : ev (F.map (∑ i, b i ≫ a i)) = s := by rw [h, F.map_id]; rfl
  rw [F.map_sum, map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  rw [F.map_comp]
  have hv : v i • atTop u.inv (unitSection T) = atTop (F.map (b i)) s := by
    have h₁ : v i • unitSection T = atTop u.hom (atTop (F.map (b i)) s) := mul_one (v i)
    rw [← Scheme.Modules.Hom.app_smul, h₁]
    exact congrArg (fun m ↦ atTop m (atTop (F.map (b i)) s)) u.hom_inv_id
  change v i • pull f (atTop (a i) (unitSection X)) = atTop (F.map (a i)) (atTop (F.map (b i)) s)
  rw [pull_at_one, ← hv]
  exact (Scheme.Modules.Hom.app_smul _ _ _).symm

private lemma affine_retraction (V : TotalSpace X E) (e : Y ≅ V.total) (b : Z ⟶ X)
    (a : Fin n → Γ(E, ⊤))
    (full : ∀ {T : Scheme.{0}} (f : T ⟶ X), Function.Surjective (combine a f)) :
    ∃ (i : pullback b (e.hom ≫ V.projection) ⟶ 𝔸(Fin n; Z))
      (r : 𝔸(Fin n; Z) ⟶ pullback b (e.hom ≫ V.projection)), i ≫ r = 𝟙 _ := by
  let p := e.hom ≫ V.projection
  let q := pullback.fst b p
  let t := pullback.snd b p ≫ e.hom
  have ht : t ≫ V.projection = q ≫ b := by
    unfold t
    rw [Category.assoc]
    exact pullback.condition.symm
  let π := 𝔸(Fin n; Z) ↘ Z
  let v : Fin n → Γ(𝔸(Fin n; Z), ⊤) := AffineSpace.coord Z
  let u := V.lift (π ≫ b) (combine a (π ≫ b) v)
  obtain ⟨x, hx⟩ := full (q ≫ b) (pulledSection E _ V.universalSection _ t ht)
  let i := AffineSpace.homOfVector q x
  have hi : i ≫ π = q := AffineSpace.homOfVector_over _ _
  have hu : u ≫ V.projection = π ≫ b := V.lift_over _ _
  have h : i ≫ u = t := by
    have h₁ : (i ≫ u) ≫ V.projection = q ≫ b := by rw [Category.assoc, hu, ← Category.assoc, hi]
    have h₂ : i ≫ π ≫ b = q ≫ b := by rw [← Category.assoc, hi]
    refine (V.lift_unique _ _ _ h₁ ?_).trans (V.lift_unique _ _ t ht rfl).symm
    have h₃ : pulledSection E V.projection V.universalSection (π ≫ b) u hu =
        combine a (π ≫ b) v := V.lift_section _ _
    -- Expand the universal section too, to compare the two successive pullbacks.
    obtain ⟨y, hy⟩ := full V.projection V.universalSection
    rw [← hx, show x = i.appTop ∘ v from (funext (AffineSpace.homOfVector_appTop_coord q x)).symm,
      ← pulledSection_combine a (π ≫ b) v i _ h₂, ← h₃, ← hy, pulledSection_combine,
      pulledSection_combine, pulledSection_combine]
    rfl
  have hp : π ≫ b = (u ≫ e.inv) ≫ p := by simp [p, hu]
  refine ⟨i, pullback.lift π (u ≫ e.inv) hp, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst, hi, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, h, Category.id_comp]
    simp [t, p]

/-- If `E` is a direct summand of a finite free sheaf, the total space of `E`, in any
presentation `Y`, is integral after base change along any map from an integral scheme. -/
public theorem isIntegral_pullback_of_split (V : TotalSpace X E) (e : Y ≅ V.total)
    (b : Z ⟶ X) [IsIntegral Z]
    (j : E ⟶ SheafOfModules.free (R := X.ringCatSheaf) (Fin n))
    (s : SheafOfModules.free (R := X.ringCatSheaf) (Fin n) ⟶ E) (h : j ≫ s = 𝟙 E) :
    IsIntegral (pullback b (e.hom ≫ V.projection)) := by
  let a (i : Fin n) := SheafOfModules.ιFree i ≫ s
  let c (i : Fin n) := j ≫ freeCoordinate X n i
  have split : ∑ i, c i ≫ a i = 𝟙 E := by
    simpa only [a, c, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
      Category.id_comp, h] using congrArg (fun m ↦ j ≫ m ≫ s) (sum_freeCoordinate_ιFree X n)
  obtain ⟨i, r, hr⟩ := affine_retraction V e b _ (combine_surjective a c split)
  have hs : Function.Surjective r := fun w ↦ ⟨i w, congrArg (fun m ↦ m w) hr⟩
  have := hs.irreducibleSpace r.continuous
  have : IsReduced (pullback b (e.hom ≫ V.projection)) := by
    constructor
    intro U
    refine isReduced_of_injective (r.app U).hom ?_
    intro x y hxy
    have hinj : Function.Injective ((i ≫ r).app U) := by rw [hr]; exact fun _ _ a ↦ a
    exact hinj (congrArg (i.app (r ⁻¹ᵁ U)) hxy)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end MathlibExt.AlgebraicGeometry.GeneralModuleTotalSpaces.TotalSpace
