/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.LocalPull

/-!
# A frame and its pullback

A trivialization over `U` supplies a generator whose pullback generates on every open mapping
into `U`. Pulling back the trivialization itself keeps this statement valid over nilpotents.
-/

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullbackOn)
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts

@[expose] public noncomputable section
namespace AlgebraicGeometry.LineSectionBaseChange
variable {X Y Z : Scheme.{0}}

/-- A basis generator of the module of sections on an individual open. -/
def Generates {M : X.Modules} {U : X.Opens} (s : Γ(M, U)) : Prop :=
  Function.Bijective fun a : Γ(X, U) ↦ a • s

private lemma generates_iff {M : X.Modules} {N : Y.Modules} {U V}
    (r : Γ(X, U) → Γ(Y, V)) (m : Γ(M, U) → Γ(N, V))
    (hr : Function.Bijective r) (hm : Function.Bijective m) {s : Γ(M, U)}
    (w : ∀ a, m (a • s) = r a • m s) : Generates s ↔ Generates (m s) := by
  change Function.Bijective (fun a : Γ(X, U) ↦ a • s) ↔ _
  rw [← hm.of_comp_iff' (fun a : Γ(X, U) ↦ a • s)]
  have e : m ∘ (fun a : Γ(X, U) ↦ a • s) = (fun a : Γ(Y, V) ↦ a • m s) ∘ r := funext w
  rw [e]
  exact hr.of_comp_iff _

private lemma generates_open {M : X.Modules} {U : X.Opens} {s : Γ(M, U)} :
    Generates s ↔ Generates (localPullbackOn U.ι M U ⊤ (by simp) s) := by
  refine generates_iff (U.ι.appLE U ⊤ (by simp)) _ ?_ (bijective_open M U) (fun a ↦ pull_smul ..)
  rw [Scheme.Opens.ι_appLE]
  exact ConcreteCategory.bijective_of_isIso (X.presheaf.map (eqToHom U.ι_image_top).op)

private lemma generates_iso {M N : X.Modules} (e : M ≅ N) {U : X.Opens} {s : Γ(M, U)} :
    Generates s ↔ Generates (e.hom.app U s) :=
  generates_iff id _ Function.bijective_id (ConcreteCategory.bijective_of_isIso (e.hom.app U))
    (fun a ↦ e.hom.app_smul a s)

private lemma generates_comp {f : Y ⟶ X} {g : Z ⟶ Y} {M : X.Modules} {U V W}
    {a : V ≤ f ⁻¹ᵁ U} {b : W ≤ g ⁻¹ᵁ V} {s : Γ(M, U)} :
    Generates (localPullbackOn (g ≫ f) M U W (b.trans ((Opens.map g.base).map (homOfLE a)).le) s) ↔
      Generates (localPullbackOn g _ V W b (localPullbackOn f M U V a s)) := by
  exact (generates_iso ((Scheme.Modules.pullbackComp g f).app M).symm (U := W)).trans
    (congrArg Generates (pull_comp f g M a b s)).to_iff

private lemma generates_congr {f g : Y ⟶ X} (w : f = g) {M : X.Modules} {U V} {a : V ≤ f ⁻¹ᵁ U}
    {s : Γ(M, U)} : Generates (localPullbackOn f M U V a s) ↔
      Generates (localPullbackOn g M U V (w ▸ a) s) := by
  subst g
  rfl

private lemma generates_iso_one {M : X.Modules} (e : structureModule X ≅ M) (U : X.Opens) :
    Generates (e.hom.app U (1 : Γ(X, U))) := by
  apply (generates_iso e (U := U) (s := (1 : Γ(X, U)))).mp
  change Function.Bijective fun a : Γ(X, U) ↦ a * 1
  simp only [mul_one]
  exact Function.bijective_id

/-- A trivialization on `U` gives one generator that also generates after restriction of
pullback to any open mapping into `U`. -/
theorem exists_simultaneous_generator (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (e : (Scheme.Modules.pullback U.ι).obj M ≅ structureModule U) :
    ∃ s : Γ(M, U), Generates s ∧ ∀ (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U),
      Generates (localPullbackOn f M U V h s) := by
  obtain ⟨s, hs⟩ := (bijective_open M U).surjective (e.inv.app ⊤ (1 : Γ(U, ⊤)))
  refine ⟨s, (generates_open (M := M) (s := s)).mpr (hs ▸ generates_iso_one e.symm ⊤), fun V h ↦ ?_⟩
  let g := f.resLE U V h
  have w : g ≫ U.ι = V.ι ≫ f := f.resLE_comp_ι h
  apply (generates_open (U := V)).mpr
  apply (generates_comp (f := f) (g := V.ι) (a := h) (b := by simp) (s := s)).mp
  apply (generates_congr w (s := s)).mp
  apply (generates_comp (f := U.ι) (g := g) (V := ⊤) (a := by simp) (b := by simp) (s := s)).mpr
  rw [hs]
  apply (congrArg Generates (pull_section g e.inv ⊤ ⊤ (by simp))).to_iff.mpr
  let _ra : (SheafOfModules.pushforward g.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward g).IsRightAdjoint
  let b := (asIso (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom)).symm
  let q : structureModule V ≅
      (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback U.ι).obj M) :=
    b ≪≫ (Scheme.Modules.pullback g).mapIso e.symm
  exact generates_iso_one q ⊤

end AlgebraicGeometry.LineSectionBaseChange
