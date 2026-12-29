/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineModuleExactness
public import MathlibExt.AlgebraicGeometry.AffineModuleVanishing

import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import Mathlib.Topology.JacobsonSpace

/-!
# The residue module of a closed point of an affine open

Let `p` be a maximal ideal of the ring of functions of an affine open `W` of a scheme. The sections
of the module associated with the residue ring of `p`, extended from `W`, vanish on open sets that
do not contain the closed point of `W` given by `p`, and a function that is not invertible at that
point acts as zero. If the point is closed in the scheme, this module is a quotient of the structure
sheaf.
-/

public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.AffineResidueModule

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

/-! ### On the spectrum of a ring -/

/-- Over a basic open the sections of the module associated with `M` are a localization of `M`. -/
private theorem isLocalizedModule_toOpen {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (a : R) :
    IsLocalizedModule (.powers a) (tilde.toOpen M (PrimeSpectrum.basicOpen a)).hom :=
  (inferInstance : IsLocalizedModule.Away a (tilde.toOpen M (PrimeSpectrum.basicOpen a)).hom)

section Spec

variable {R : CommRingCat.{u}} (p : Ideal R)

/-- The residue ring of an ideal, as a module. -/
abbrev residue : ModuleCat.{u} R := ModuleCat.of R (R ⧸ p)

theorem smul_residue_eq_zero {a : R} (ha : a ∈ p) (m : residue p) : a • m = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := p) m
  change Ideal.Quotient.mk p (a * b) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2 (p.mul_mem_right b ha)

variable [hp : p.IsMaximal]

/-- A section of the residue module is zero if it vanishes near the closed point. -/
theorem section_eq_zero_of_restrict {U U' : (Spec R).Opens} (h : U' ≤ U)
    (hU : (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ∈ U → (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ∈ U')
    (s : Γ(tilde (residue p), U)) (hs : (tilde (residue p)).presheaf.map (homOfLE h).op s = 0) :
    s = 0 := by
  refine Subtype.ext (funext fun y ↦ ?_)
  by_cases hy : ∃ a ∈ p, a ∉ y.1.asIdeal
  · obtain ⟨a, ha, hay⟩ := hy
    have : Subsingleton (LocalizedModule y.1.asIdeal.primeCompl (residue p)) :=
      LocalizedModule.subsingleton_iff.2 fun m ↦ ⟨a, hay, smul_residue_eq_zero p ha m⟩
    exact Subsingleton.elim (α := LocalizedModule y.1.asIdeal.primeCompl (residue p)) _ _
  · push Not at hy
    have h₁ : p = y.1.asIdeal := hp.eq_of_le y.1.isPrime.ne_top hy
    have h₂ : (⟨p, hp.isPrime⟩ : PrimeSpectrum R) = y.1 := PrimeSpectrum.ext h₁
    have h₃ : y.1 ∈ U' := h₂ ▸ hU (h₂ ▸ y.2)
    exact congrFun (congrArg Subtype.val hs) ⟨y.1, h₃⟩

/-- Sections of the residue module over an open set that does not contain the closed point are
zero. -/
theorem section_eq_zero_of_notMem {U : (Spec R).Opens}
    (hU : (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ∉ U) (s : Γ(tilde (residue p), U)) : s = 0 := by
  refine section_eq_zero_of_restrict p (bot_le : ⊥ ≤ U) (fun h ↦ (hU h).elim) s ?_
  exact Subtype.ext (funext fun y ↦ y.2.elim)

/-- Over a basic open that contains the closed point, the sections of the residue module are the
elements of the residue ring. -/
theorem toOpen_bijective {a : R} (ha : a ∉ p) :
    Function.Bijective (tilde.toOpen (residue p) (PrimeSpectrum.basicOpen a)) := by
  have hloc : IsLocalizedModule (.powers a)
      (tilde.toOpen (residue p) (PrimeSpectrum.basicOpen a)).hom :=
    isLocalizedModule_toOpen (residue p) a
  -- Powers of `a` act bijectively on the residue field.
  have hinj (n : ℕ) (m : residue p) (h : a ^ n • m = 0) : m = 0 := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := p) m
    have h₁ : a ^ n * b ∈ p := Ideal.Quotient.eq_zero_iff_mem.1 h
    exact Ideal.Quotient.eq_zero_iff_mem.2
      ((hp.isPrime.mem_or_mem h₁).resolve_left fun h ↦ ha (hp.isPrime.mem_of_pow_mem n h))
  have hsurj (n : ℕ) (m : residue p) : ∃ m' : residue p, a ^ n • m' = m := by
    have h₁ : a ^ n ∉ p := fun h ↦ ha (hp.isPrime.mem_of_pow_mem n h)
    obtain ⟨c, hc⟩ := hp.exists_inv h₁
    refine ⟨c • m, ?_⟩
    obtain ⟨i, hi, hci⟩ := hc
    have h₂ : (c * a ^ n + i) • m = m := by rw [hci, one_smul]
    rw [add_smul, smul_residue_eq_zero p hi, add_zero] at h₂
    rw [smul_smul, mul_comm]
    exact h₂
  constructor
  · rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers a)
      (tilde.toOpen (residue p) (PrimeSpectrum.basicOpen a)).hom).1 hm
    exact hinj n m hn
  · intro s
    obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, hm⟩ := hloc.surj s
    obtain ⟨m', hm'⟩ := hsurj n m
    refine ⟨m', IsLocalizedModule.smul_injective
      (tilde.toOpen (residue p) (PrimeSpectrum.basicOpen a)).hom
      (⟨_, n, rfl⟩ : Submonoid.powers a) ?_⟩
    refine Eq.trans ?_ hm.symm
    change a ^ n • (tilde.toOpen (residue p) (PrimeSpectrum.basicOpen a)).hom m' = _
    rw [← map_smul, hm']

end Spec

/-! ### On a scheme -/

section Scheme

variable {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W) (p : Ideal Γ(X, W))

/-- The residue module of an ideal, extended from the affine open. -/
abbrev residueModule : X.Modules :=
  (tilde.functor _ ⋙ Scheme.Modules.pushforward hW.fromSpec).obj (residue p)

/-- The section of the residue module over an open set given by an element of the ring. -/
def constantSection (V : X.Opens) (b : Γ(X, W)) : Γ(residueModule hW p, V) :=
  tilde.toOpen (residue p) (hW.fromSpec ⁻¹ᵁ V) (Ideal.Quotient.mk p b)

/-- The morphism from the structure sheaf to the residue module given by the element one. -/
def residueMap : AffineModuleVanishing.unitModule X ⟶ residueModule hW p :=
  (residueModule hW p).unitHomEquiv.symm
    ⟨fun V ↦ constantSection hW p V.unop 1, fun {V V'} i ↦
      congr($(tilde.toOpen_res (residue p) (hW.fromSpec ⁻¹ᵁ V.unop) (hW.fromSpec ⁻¹ᵁ V'.unop)
        ((Opens.map hW.fromSpec.base).map i.unop)) (Ideal.Quotient.mk p 1))⟩

/-- On functions restricted from the affine open the morphism is given by their residue classes. -/
theorem residueMap_app_restrict {V : X.Opens} (hV : V ≤ W) (b : Γ(X, W)) :
    (residueMap hW p).app V (X.presheaf.map (homOfLE hV).op b) = constantSection hW p V b := by
  -- The function `b`, seen on the spectrum.
  have h₁ : hW.fromSpec.app V (X.presheaf.map (homOfLE hV).op b) =
      (Spec Γ(X, W)).presheaf.map (hW.fromSpec ⁻¹ᵁ V).leTop.op
        ((Scheme.ΓSpecIso Γ(X, W)).inv b) := by
    have h₂ := congr($(hW.fromSpec.naturality (homOfLE hV).op) b)
    rw [CommRingCat.comp_apply] at h₂
    rw [h₂, CommRingCat.comp_apply, hW.fromSpec_app_self, CommRingCat.comp_apply,
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have h₃ : (residueMap hW p).app V (X.presheaf.map (homOfLE hV).op b) =
      hW.fromSpec.app V (X.presheaf.map (homOfLE hV).op b) •
        (show Γ(tilde (residue p), hW.fromSpec ⁻¹ᵁ V) from
          tilde.toOpen (residue p) (hW.fromSpec ⁻¹ᵁ V) (Ideal.Quotient.mk p 1)) := by
    exact rfl
  have h₄ : (b • (Ideal.Quotient.mk p 1 : residue p) : residue p) = Ideal.Quotient.mk p b := by
    change Ideal.Quotient.mk p (b * 1) = _
    rw [mul_one]
  rw [h₃, h₁, ← Scheme.Modules.smul_Spec_def, constantSection, ← h₄]
  exact ((tilde.toOpen (residue p) (hW.fromSpec ⁻¹ᵁ V)).hom.map_smul b _).symm

variable [hp : p.IsMaximal]

/-- The closed point of the affine open given by a maximal ideal. -/
def closedPoint : X := hW.fromSpec (⟨p, hp.isPrime⟩ : PrimeSpectrum Γ(X, W))

theorem closedPoint_mem : closedPoint hW p ∈ W := by
  have h : closedPoint hW p ∈ hW.fromSpec.opensRange := ⟨_, rfl⟩
  rwa [hW.opensRange_fromSpec] at h

/-- The closed point of an affine open given by a maximal ideal is closed in a Jacobson scheme. -/
theorem isClosed_closedPoint [JacobsonSpace X] : IsClosed {closedPoint hW p} := by
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  have h₁ : IsClosed {(⟨p, hp.isPrime⟩ : PrimeSpectrum Γ(X, W))} :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hp
  have h₂ := h₁.isLocallyClosed.image hW.fromSpec.isOpenEmbedding.isInducing
    hW.fromSpec.isOpenEmbedding.isOpen_range.isLocallyClosed
  have h₃ : {closedPoint hW p} =
      hW.fromSpec '' {(⟨p, hp.isPrime⟩ : PrimeSpectrum Γ(X, W))} :=
    (Set.image_singleton (f := fun y : PrimeSpectrum Γ(X, W) ↦ hW.fromSpec y)).symm
  rw [h₃]
  exact h₂

/-- The closed point lies in the basic open set of a function exactly when the function lies outside
the maximal ideal. -/
theorem closedPoint_mem_basicOpen_iff (a : Γ(X, W)) :
    closedPoint hW p ∈ X.basicOpen a ↔ a ∉ p := by
  have h : closedPoint hW p ∈ X.basicOpen a ↔
      (⟨p, hp.isPrime⟩ : PrimeSpectrum Γ(X, W)) ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen a := Iff.rfl
  rw [h, hW.fromSpec_preimage_basicOpen]
  exact Iff.rfl

/-- Sections of the residue module over an open set without the closed point are zero. -/
theorem residueModule_section_eq_zero {V : X.Opens} (hV : closedPoint hW p ∉ V)
    (s : Γ(residueModule hW p, V)) : s = 0 :=
  section_eq_zero_of_notMem p (U := hW.fromSpec ⁻¹ᵁ V) hV s

/-- A section of the residue module is zero if it vanishes near the closed point. -/
theorem residueModule_section_eq_zero_of_restrict {V V' : X.Opens} (h : V' ≤ V)
    (hV : closedPoint hW p ∈ V') (s : Γ(residueModule hW p, V))
    (hs : (residueModule hW p).presheaf.map (homOfLE h).op s = 0) : s = 0 :=
  section_eq_zero_of_restrict p (U := hW.fromSpec ⁻¹ᵁ V) (U' := hW.fromSpec ⁻¹ᵁ V')
    (hW.fromSpec.preimage_mono h) (fun _ ↦ hV) s hs

/-- Over a basic open that contains the closed point, the sections of the residue module are the
constants. -/
theorem constantSection_bijective {a : Γ(X, W)} (ha : a ∉ p) :
    (∀ s : Γ(residueModule hW p, X.basicOpen a), ∃ b, constantSection hW p (X.basicOpen a) b = s) ∧
      ∀ b, constantSection hW p (X.basicOpen a) b = 0 → b ∈ p := by
  have h (U : (Spec Γ(X, W)).Opens) (hU : U = PrimeSpectrum.basicOpen a) :
      Function.Bijective (tilde.toOpen (residue p) U) := by
    subst hU
    exact toOpen_bijective p ha
  have h₁ := h _ (hW.fromSpec_preimage_basicOpen a)
  constructor
  · intro s
    obtain ⟨m, hm⟩ := h₁.2 s
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := p) m
    exact ⟨b, hm⟩
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h₁.1 (hb.trans (map_zero _).symm))

omit hp in
theorem residueMap_app_smul {V : X.Opens} (r : Γ(X, V)) :
    (residueMap hW p).app V r = r • (residueMap hW p).app V (1 : Γ(X, V)) := by
  have h₁ : r = r * 1 := (mul_one r).symm
  exact (congrArg _ h₁).trans
    (((residueMap hW p).val.app (op V)).hom.map_smul r (1 : Γ(X, V)))

omit hp in
theorem residueMap_app_map {V V' : X.Opens} (h : V' ≤ V) (r : Γ(X, V)) :
    (residueMap hW p).app V' (X.presheaf.map (homOfLE h).op r) =
      (residueModule hW p).presheaf.map (homOfLE h).op ((residueMap hW p).app V r) :=
  PresheafOfModules.naturality_apply (residueMap hW p).val (homOfLE h).op r

/-- A function that is not invertible at the closed point is sent to zero in the residue module. -/
theorem residueMap_app_eq_zero {V : X.Opens} (r : Γ(X, V))
    (hr : closedPoint hW p ∉ X.basicOpen r) : (residueMap hW p).app V r = 0 := by
  by_cases hx : closedPoint hW p ∈ V
  swap
  · exact residueModule_section_eq_zero hW p hx _
  obtain ⟨a, haV, hxa⟩ := hW.exists_basicOpen_le ⟨closedPoint hW p, hx⟩ (closedPoint_mem hW p)
  have hxa' : closedPoint hW p ∈ X.basicOpen a := hxa
  have ha : a ∉ p := (closedPoint_mem_basicOpen_iff hW p a).1 hxa'
  -- Near the closed point the section is given by an element `b` of the ring.
  obtain ⟨b, hb⟩ := (constantSection_bijective hW p ha).1
    ((residueMap hW p).app (X.basicOpen a) (X.presheaf.map (homOfLE haV).op r))
  have hbp : b ∈ p := by
    by_contra hbp
    let t : Γ(X, X.basicOpen a) := X.presheaf.map (homOfLE haV).op r -
      X.presheaf.map (homOfLE (X.basicOpen_le a)).op b
    have ht : (residueMap hW p).app (X.basicOpen a) t = 0 := by
      have h₁ := map_sub ((residueMap hW p).app (X.basicOpen a)).hom
        (X.presheaf.map (homOfLE haV).op r) (X.presheaf.map (homOfLE (X.basicOpen_le a)).op b)
      refine h₁.trans (sub_eq_zero.2 ?_)
      exact hb.symm.trans (residueMap_app_restrict hW p (X.basicOpen_le a) b).symm
    have hxt : closedPoint hW p ∈ X.basicOpen t := by
      rw [X.mem_basicOpen t _ hxa']
      have h₁ : ¬ IsUnit (X.presheaf.germ (X.basicOpen a) _ hxa'
          (X.presheaf.map (homOfLE haV).op r)) := by
        rw [← X.mem_basicOpen _ _ hxa', Scheme.basicOpen_res]
        exact fun h ↦ hr h.2
      have h₂ : IsUnit (X.presheaf.germ (X.basicOpen a) _ hxa'
          (X.presheaf.map (homOfLE (X.basicOpen_le a)).op b)) := by
        rw [← X.mem_basicOpen _ _ hxa', Scheme.basicOpen_res]
        exact ⟨hxa', (closedPoint_mem_basicOpen_iff hW p b).2 hbp⟩
      by_contra h₃
      have h₄ := IsLocalRing.nonunits_add h₁ (show -_ ∈ nonunits _ from
        fun h ↦ h₃ ((IsUnit.neg_iff _).1 h))
      rw [map_sub, neg_sub, add_sub_cancel] at h₄
      exact h₄ h₂
    obtain ⟨a', ha', hxa''⟩ := hW.exists_basicOpen_le ⟨closedPoint hW p, hxt⟩
      (closedPoint_mem hW p)
    have ha'p : a' ∉ p := (closedPoint_mem_basicOpen_iff hW p a').1 hxa''
    have hle : X.basicOpen a' ≤ X.basicOpen a := ha'.trans (X.basicOpen_le t)
    have hunit : IsUnit (X.presheaf.map (homOfLE hle).op t) := by
      have h₁ := (X.toRingedSpace.isUnit_res_basicOpen t).map
        (X.presheaf.map (homOfLE ha').op).hom
      have h₂ : X.presheaf.map (homOfLE hle).op t = X.presheaf.map (homOfLE ha').op
          (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) := by
        rw [← CommRingCat.comp_apply, ← Functor.map_comp]
        rfl
      rw [h₂]
      exact h₁
    have h₁ : X.presheaf.map (homOfLE hle).op t •
        (residueMap hW p).app (X.basicOpen a') (1 : Γ(X, X.basicOpen a')) = 0 := by
      rw [← residueMap_app_smul, residueMap_app_map, ht, map_zero]
    have h₂ := hunit.smul_eq_zero.1 h₁
    have h₃ := residueMap_app_restrict hW p (X.basicOpen_le a') 1
    rw [map_one, h₂] at h₃
    exact hp.ne_top ((Ideal.eq_top_iff_one p).2
      ((constantSection_bijective hW p ha'p).2 1 h₃.symm))
  refine residueModule_section_eq_zero_of_restrict hW p haV hxa' _ ?_
  rw [← residueMap_app_map, ← hb, constantSection, Ideal.Quotient.eq_zero_iff_mem.2 hbp]
  exact map_zero (tilde.toOpen (residue p) (hW.fromSpec ⁻¹ᵁ X.basicOpen a)).hom

/-- When the closed point is closed in the scheme, the residue module is a quotient of the structure
sheaf. -/
theorem epi_residueMap (hx : IsClosed {closedPoint hW p}) : Epi (residueMap hW p) := by
  rw [Scheme.Modules.Hom.epi_iff_locallySurjective]
  intro U s x hxU
  by_cases h : x = closedPoint hW p
  · subst h
    obtain ⟨a, haU, hxa⟩ := hW.exists_basicOpen_le ⟨closedPoint hW p, hxU⟩ (closedPoint_mem hW p)
    have ha : a ∉ p := (closedPoint_mem_basicOpen_iff hW p a).1 hxa
    obtain ⟨b, hb⟩ := (constantSection_bijective hW p ha).1
      ((residueModule hW p).presheaf.map (homOfLE haU).op s)
    refine ⟨X.basicOpen a, haU, hxa, X.presheaf.map (homOfLE (X.basicOpen_le a)).op b, ?_⟩
    exact (residueMap_app_restrict hW p (X.basicOpen_le a) b).trans hb
  · let V : X.Opens := U ⊓ ⟨{closedPoint hW p}ᶜ, hx.isOpen_compl⟩
    have hV : closedPoint hW p ∉ V := fun h ↦ h.2 rfl
    refine ⟨V, inf_le_left, ⟨hxU, h⟩, 0, ?_⟩
    exact (map_zero _).trans (residueModule_section_eq_zero hW p hV _).symm

end Scheme

end MathlibExt.AlgebraicGeometry.AffineResidueModule
