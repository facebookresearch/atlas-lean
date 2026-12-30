/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LineSectionScalars
public import MathlibExt.AlgebraicGeometry.SphericalTwists.ProductBaseChange
public import MathlibExt.AlgebraicGeometry.SphericalTwists.SectionMap
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The structure sheaf and its pullbacks

The structure sheaf as a module sheaf (`OO`), the maps out of it, and its pullbacks along two
morphisms of schemes (`ll`), with their compatibility with the restriction to a common section
(`ll_rmap`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.UnitComparison

open PullbackSections SectionExt FlatBaseChange SectionMap ProductBaseChange LineSectionScalars

noncomputable section

variable {X Y : Scheme.{u}}

-- The structure sheaf as a module sheaf.
abbrev OO (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

-- The unit section.
def oneO (U : X.Opens) : Γ(OO X, U) := (1 : Γ(X, U))

-- A function as a section of the structure sheaf.
def toO {U : X.Opens} (r : Γ(X, U)) : Γ(OO X, U) := r

lemma smul_oneO {U : X.Opens} (r : Γ(X, U)) : r • oneO U = toO r := mul_one r

lemma map_oneO {U V : X.Opens} (i : V ≤ U) :
    (OO X).presheaf.map (homOfLE i).op (oneO U) = oneO V :=
  map_one (X.presheaf.map (homOfLE i).op).hom

lemma fromTop_app (F : X.Modules) (m : Γ(F, ⊤)) (U : X.Opens) :
    (fromTop F m).app U (oneO U) = F.presheaf.map (homOfLE le_top).op m := by
  have h1 := (SheafOfModules.unitHomEquiv F).apply_symm_apply (compatibleSections F m)
  exact congrArg (fun t => t.val (op U)) h1

lemma unit_hom_ext {F : X.Modules} {φ ψ : OO X ⟶ F}
    (h : φ.app ⊤ (oneO ⊤) = ψ.app ⊤ (oneO ⊤)) : φ = ψ := by
  ext U r
  have h1 : ∀ χ : OO X ⟶ F, χ.app U r =
      (show Γ(X, U) from r) • F.presheaf.map (homOfLE le_top).op (χ.app ⊤ (oneO ⊤)) := by
    intro χ
    have h2 : r = (show Γ(X, U) from r) • oneO U := (mul_one (show Γ(X, U) from r)).symm
    have h3 := congr($(χ.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) (oneO ⊤))
    have h4 : χ.app U (oneO U) = F.presheaf.map (homOfLE le_top).op (χ.app ⊤ (oneO ⊤)) := by
      refine Eq.trans ?_ h3
      exact congrArg (χ.app U) (map_oneO le_top).symm
    rw [← h4, ← Scheme.Modules.Hom.app_smul, ← h2]
  rw [h1, h1, h]

-- The module representing global sections is the structure sheaf.
def ZfTop (X : Scheme.{u}) : Zf (⊤ : X.Opens) ≅ OO X where
  hom := (secEquiv ⊤ _).symm (oneO ⊤)
  inv := fromTop _ (one ⊤)
  hom_inv_id := by
    apply (secEquiv ⊤ _).injective
    rw [secEquiv_comp, Equiv.apply_symm_apply, fromTop_app]
    exact congr($((Zf (⊤ : X.Opens)).presheaf.map_id _) _)
  inv_hom_id := by
    apply unit_hom_ext
    change ((secEquiv ⊤ (OO X)).symm (oneO ⊤)).app ⊤ ((fromTop _ (one ⊤)).app ⊤ (oneO ⊤)) = oneO ⊤
    rw [fromTop_app]
    refine (congrArg _ (congr($((Zf (⊤ : X.Opens)).presheaf.map_id _) (one ⊤)))).trans ?_
    refine (secEquiv_eq _).symm.trans ?_
    exact Equiv.apply_symm_apply _ _

section Pullback

variable (p : Y ⟶ X)

lemma homEquiv_app {M : X.Modules} {N : Y.Modules} (φ : (Scheme.Modules.pullback p).obj M ⟶ N)
    {U : X.Opens} (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N φ).app U m =
      φ.app (p ⁻¹ᵁ U) (pull p le_rfl M m) := by
  rw [Adjunction.homEquiv_unit]
  change φ.app (p ⁻¹ᵁ U) _ = φ.app (p ⁻¹ᵁ U) _
  congr 1
  exact (congr($(((Scheme.Modules.pullback p).obj M).presheaf.map_id _) _)).symm

lemma pullback_unit_hom_ext {N : Y.Modules}
    {φ ψ : (Scheme.Modules.pullback p).obj (OO X) ⟶ N}
    (h : φ.app (p ⁻¹ᵁ ⊤) (pull p le_rfl (OO X) (oneO ⊤)) =
      ψ.app (p ⁻¹ᵁ ⊤) (pull p le_rfl (OO X) (oneO ⊤))) : φ = ψ := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).injective
  apply unit_hom_ext
  rw [homEquiv_app, homEquiv_app, h]

-- The map from the pullback of the structure sheaf to the structure sheaf.
def pUnit : (Scheme.Modules.pullback p).obj (OO X) ⟶ OO Y :=
  ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm
    (fromTop ((Scheme.Modules.pushforward p).obj (OO Y)) (oneO (p ⁻¹ᵁ ⊤)))

lemma pUnit_app {U : X.Opens} {V : Y.Opens} (h : V ≤ p ⁻¹ᵁ U) :
    (pUnit p).app V (pull p h (OO X) (oneO U)) = oneO V := by
  have h1 : (pUnit p).app (p ⁻¹ᵁ U) (pull p le_rfl (OO X) (oneO U)) = oneO _ := by
    rw [← homEquiv_app, pUnit, Equiv.apply_symm_apply]
    refine (fromTop_app _ _ _).trans ?_
    exact map_oneO (X := Y) (U := p ⁻¹ᵁ ⊤) (V := p ⁻¹ᵁ U) (p.preimage_mono le_top)
  have h2 := congr($((pUnit p).mapPresheaf.naturality (homOfLE h).op)
    (pull p le_rfl (OO X) (oneO U)))
  have h3 : pull p h (OO X) (oneO U) = ((Scheme.Modules.pullback p).obj (OO X)).presheaf.map
      (homOfLE h).op (pull p le_rfl (OO X) (oneO U)) := by
    rw [pull_res p le_rfl h le_rfl h]
    congr 1
    exact (congr($((OO X).presheaf.map_id _) _)).symm
  refine (congrArg _ h3).trans (h2.trans ?_)
  refine (congrArg _ h1).trans ?_
  exact map_oneO h

instance isIso_pUnit : IsIso (pUnit p) := by
  have h0 : (SheafOfModules.pushforward.{u} p.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).isRightAdjoint
  have hfin : (TopologicalSpace.Opens.map p.base).Final := inferInstance
  have h1 := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal p.toRingCatSheafHom
  have h2 : pUnit p = SheafOfModules.pullbackObjUnitToUnit p.toRingCatSheafHom := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).injective
    rw [pUnit, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      p.toRingCatSheafHom).symm
    apply unit_hom_ext
    refine (fromTop_app _ _ _).trans ?_
    refine (congr($(((Scheme.Modules.pushforward p).obj (OO Y)).presheaf.map_id _) _)).trans ?_
    exact (map_one (p.app ⊤).hom).symm
  rw [h2]
  obtain ⟨j, hj₁, hj₂⟩ := h1.out
  exact ⟨j, hj₁, hj₂⟩

-- The tautological section, as a section of the direct image.
def oneP (V : X.Opens) : Γ((Scheme.Modules.pushforward p).obj (Zf (p ⁻¹ᵁ V)), V) := one (p ⁻¹ᵁ V)

-- The map from the pullback of the module representing sections.
def pZf (V : X.Opens) : (Scheme.Modules.pullback p).obj (Zf V) ⟶ Zf (p ⁻¹ᵁ V) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm
    ((secEquiv V _).symm (oneP p V))

lemma pZf_app (V : X.Opens) : (pZf p V).app (p ⁻¹ᵁ V) (pull p le_rfl (Zf V) (one V)) = one _ := by
  rw [← homEquiv_app, pZf, Equiv.apply_symm_apply, ← secEquiv_eq, Equiv.apply_symm_apply]
  rfl

-- The map to the pullback of the module representing sections.
def iZf (V : X.Opens) : Zf (p ⁻¹ᵁ V) ⟶ (Scheme.Modules.pullback p).obj (Zf V) :=
  (secEquiv _ _).symm (pull p le_rfl (Zf V) (one V))

lemma iZf_app (V : X.Opens) : (iZf p V).app _ (one _) = pull p le_rfl (Zf V) (one V) := by
  rw [← secEquiv_eq, iZf, Equiv.apply_symm_apply]

-- The pullback of the module representing sections.
def pullZf' (V : X.Opens) : (Scheme.Modules.pullback p).obj (Zf V) ≅ Zf (p ⁻¹ᵁ V) where
  hom := pZf p V
  inv := iZf p V
  hom_inv_id := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).injective
    apply (secEquiv V _).injective
    rw [secEquiv_eq, secEquiv_eq]
    refine (homEquiv_app p _ _).trans (Eq.trans ?_ (homEquiv_app p _ _).symm)
    exact (congrArg _ (pZf_app p V)).trans (iZf_app p V)
  inv_hom_id := by
    apply (secEquiv _ _).injective
    rw [secEquiv_eq, secEquiv_eq]
    exact (congrArg _ (iZf_app p V)).trans (pZf_app p V)

-- The pullback of the module representing sections, up to equality of opens.
def pullZf (V : X.Opens) {W : Y.Opens} (hW : W = p ⁻¹ᵁ V) :
    (Scheme.Modules.pullback p).obj (Zf V) ≅ Zf W :=
  pullZf' p V ≪≫ eqToIso (by rw [hW])

lemma pullZf_inv (V : X.Opens) {W : Y.Opens} (hW : W = p ⁻¹ᵁ V) :
    secEquiv W _ (pullZf p V hW).inv = pull p hW.le (Zf V) (one V) := by
  subst hW
  have h1 : (pullZf p V rfl).inv = iZf p V := Category.id_comp _
  rw [h1]
  exact Equiv.apply_symm_apply _ _

end Pullback

section TwoMaps

variable (p q : Y ⟶ X)

-- The comparison of the pullbacks of the structure sheaf along two morphisms.
def ll : (Scheme.Modules.pullback p).obj (OO X) ⟶ (Scheme.Modules.pullback q).obj (OO X) :=
  pUnit p ≫ inv (pUnit q)

lemma ll_app {U U' : X.Opens} {V : Y.Opens} (h : V ≤ p ⁻¹ᵁ U) (h' : V ≤ q ⁻¹ᵁ U') :
    (ll p q).app V (pull p h (OO X) (oneO U)) = pull q h' (OO X) (oneO U') := by
  have h1 : ll p q ≫ pUnit q = pUnit p := by simp [ll]
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c V) h1) (pull p h (OO X) (oneO U)))
  have h3 : Function.Injective ((pUnit q).app V) := injective_app_of_mono _ V
  apply h3
  refine h2.trans ?_
  rw [pUnit_app, pUnit_app]

lemma ll_rmap (s : X ⟶ Y) (hp : s ≫ p = 𝟙 X) (hq : s ≫ q = 𝟙 X) :
    ll p q ≫ (rmap q s hq).app (OO X) = (rmap p s hp).app (OO X) := by
  apply pullback_unit_hom_ext
  change ((rmap q s hq).app (OO X)).app _ ((ll p q).app _ _) = _
  rw [ll_app p q le_rfl (show p ⁻¹ᵁ ⊤ ≤ q ⁻¹ᵁ ⊤ from fun _ _ => trivial), rmap_pull, rmap_pull]

-- The compatibility of the comparison maps with the sections.
lemma star {V : X.Opens} {W : Y.Opens} (hW : W = p ⁻¹ᵁ V) (hW' : W ≤ q ⁻¹ᵁ ⊤) (r : Γ(X, V))
    (t : Zf W ⟶ (Scheme.Modules.pullback q).obj (Zf (⊤ : X.Opens)))
    (ht : secEquiv W _ t = p.appLE V W hW.le r • pull q hW' (Zf ⊤) (one ⊤)) :
    (pullZf p V hW).hom ≫ t ≫ (Scheme.Modules.pullback q).map (ZfTop X).hom =
      (Scheme.Modules.pullback p).map ((secEquiv V (OO X)).symm (toO r)) ≫ ll p q := by
  rw [← cancel_epi (pullZf p V hW).inv, Iso.inv_hom_id_assoc]
  apply (secEquiv W _).injective
  rw [secEquiv_comp, ht, secEquiv_comp, pullZf_inv]
  change _ = (ll p q).app W (((Scheme.Modules.pullback p).map _).app W _)
  rw [pull_naturality, ← secEquiv_eq, Equiv.apply_symm_apply, ← smul_oneO, pull_smul]
  refine (Scheme.Modules.Hom.app_smul _ _ _).trans ?_
  refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul _ _ _).symm
  rw [pull_naturality, ll_app p q hW.le hW', ← secEquiv_eq]
  congr 2
  exact Equiv.apply_symm_apply _ _

end TwoMaps

end

end MathlibExt.AlgebraicGeometry.UnitComparison
