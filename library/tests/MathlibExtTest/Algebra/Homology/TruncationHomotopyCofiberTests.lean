/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.Embedding.ExtendHomotopyCofiber
public import MathlibExt.Algebra.Homology.HomotopyCofiberQuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public meta import Mathlib.Tactic

/-!
# Rational boundary clients for homotopy-cofiber transport

An infinite nonnegative complex has a nonzero first differential. Its split
inclusion into a direct sum with a degree-zero rational module has a cofiber
with a nonzero quotient coordinate. Extension by zero, outgoing-closed
restriction and degree-negation reindexing preserve the actual inclusions
and descendants. A strict square acts differently on source and quotient.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.homotopyCofiber

namespace MathlibExtTest.TruncationHomotopyCofiber

private abbrev C := ModuleCat ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ

private def K : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => V)
    (fun n => if n = 0 then 𝟙 V else 0)
    (fun n => by
      change (if n + 1 = 0 then 𝟙 V else 0) ≫
        (if n = 0 then 𝟙 V else 0) = 0
      rw [if_neg (by omega), zero_comp])

private def M : ChainComplex C ℕ := (ChainComplex.single₀ C).obj V

private def S : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (biprod.inl : K ⟶ K ⊞ M)
    (biprod.snd : K ⊞ M ⟶ M) (by simp)

private theorem S_shortExact : S.ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct K M).shortExact

private abbrev e := ComplexShape.embeddingDownNat
private abbrev eup := ComplexShape.embeddingUpNat
private def hcNat : ∀ j : ℕ, ∃ i, (ComplexShape.down ℕ).Rel i j :=
  fun j => ⟨j + 1, by simp⟩
private def hcInt : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by simp⟩

private theorem nat_zero_no_outgoing :
    ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
  intro h
  change (ComplexShape.down ℕ).next 0 + 1 = 0 at h
  omega

private theorem one_outside_image : ¬ ∃ i : ℕ, e.f i = (1 : ℤ) := by
  rintro ⟨i, hi⟩
  change -(i : ℤ) = 1 at hi
  omega

private def a : Arrow.mk S.f ⟶ Arrow.mk S.f :=
  Arrow.homMk' (2 • 𝟙 K)
    (biprod.map (2 • 𝟙 K) (3 • 𝟙 M)) (w := by simp [S])

example : (K.d 1 0).hom (1 : ℚ) = (1 : ℚ) := by
  simp only [K, ChainComplex.of_d]
  rfl

/-- The target quotient coordinate is a nonzero rational coordinate. -/
private theorem quotient_coordinate :
    ((biprod.inr : M ⟶ K ⊞ M)).f 0 ≫ S.g.f 0 = 𝟙 V := by
  change (((biprod.inr : M ⟶ K ⊞ M) ≫ (biprod.snd : K ⊞ M ⟶ M)).f 0) = 𝟙 V
  simp only [biprod.inr_snd, id_f]
  rfl

example : S.f.f 0 ≠ 0 := by
  intro h
  let p : S.X₂.X 0 ⟶ V := ((biprod.fst : K ⊞ M ⟶ K)).f 0
  have hi : S.f.f 0 ≫ p = 𝟙 V := by
    change (((biprod.inl : K ⟶ K ⊞ M) ≫ (biprod.fst : K ⊞ M ⟶ K)).f 0) = 𝟙 V
    simp only [biprod.inl_fst, id_f]
    rfl
  have hz : (0 : V ⟶ V) = 𝟙 V :=
    (zero_comp : (0 : V ⟶ S.X₂.X 0) ≫ p = 0).symm.trans
      ((congrArg (fun f => f ≫ p) h).symm.trans hi)
  have hv := congrArg (fun f : V ⟶ V => f.hom (1 : ℚ)) hz
  change (0 : ℚ) = 1 at hv
  norm_num at hv

/-- The ambient outgoing degree at the genuine source boundary is off-image. -/
example : IsZero ((K.extend e).X (1 : ℤ)) :=
  K.isZero_extend_X e 1 (fun i hi => one_outside_image ⟨i, hi⟩)

/-- Both summands of the extended cofiber vanish at the off-image degree. -/
example : IsZero ((homotopyCofiber (HomologicalComplex.extendMap S.f e)).X (1 : ℤ)) := by
  refine HomologicalComplex.homotopyCofiber.isZero_X
    (HomologicalComplex.extendMap S.f e) 1 ?_ ?_
  · exact S.X₂.isZero_extend_X e 1 (fun i hi => one_outside_image ⟨i, hi⟩)
  · intro j hj
    exact K.isZero_extend_X e j
      (not_mem_of_rel_of_not_mem_source e hj
        (fun i hi => one_outside_image ⟨i, hi⟩))

/-- At the source boundary, extension comparison preserves the nonzero
quotient coordinate through the actual zero-source-summand identification. -/
example :
    ((biprod.inr : M ⟶ K ⊞ M)).f 0 ≫ (S.X₂.extendXIso e (i := 0) (by simp)).inv ≫
        inrX (HomologicalComplex.extendMap S.f e) (e.f 0) ≫
        (extendIso S.f e).hom.f (e.f 0) ≫
        ((homotopyCofiber S.f).extendXIso e (i := 0) (by simp)).hom ≫
        sndX S.f 0 ≫ S.g.f 0 = 𝟙 V := by
  let A := S.X₂.X 0
  let B := (S.X₂.extend e).X (e.f 0)
  let D := ((homotopyCofiber S.f).extend e).X (e.f 0)
  let E := (homotopyCofiber S.f).X 0
  let ex : B ≅ A := S.X₂.extendXIso e rfl
  let hx : D ≅ E := (homotopyCofiber S.f).extendXIso e rfl
  let q : V ⟶ A := ((biprod.inr : M ⟶ K ⊞ M)).f 0
  let iE : B ⟶ (homotopyCofiber (HomologicalComplex.extendMap S.f e)).X (e.f 0) :=
    inrX (HomologicalComplex.extendMap S.f e) (e.f 0)
  let θ := (extendComponentIso S.f e (e.f 0)).hom
  let i : A ⟶ E := inrX S.f 0
  let p : E ⟶ A := sndX S.f 0
  let g : A ⟶ V := S.g.f 0
  have hcoord : iE ≫ θ = ex.hom ≫ i ≫ hx.inv :=
    inrX_extendComponentIso_hom S.f e 0
  have hread : ex.inv ≫ iE ≫ θ ≫ hx.hom ≫ p = i ≫ p := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun f => ex.inv ≫ f ≫ hx.hom ≫ p) hcoord
  have hi : i ≫ p = 𝟙 A := inrX_sndX S.f 0
  have ht : q ≫ ex.inv ≫ iE ≫ θ ≫ hx.hom ≫ p ≫ g = q ≫ g := by
    simpa only [Category.assoc, Category.id_comp] using
      congrArg (fun f => q ≫ f ≫ g) (hread.trans hi)
  change q ≫ ex.inv ≫ iE ≫ θ ≫ hx.hom ≫ p ≫ g = 𝟙 V
  exact ht.trans quotient_coordinate

example :
    (extendIso S.f e).hom ≫ HomologicalComplex.extendMap (descShortComplex S) e =
      descShortComplex (S.map (e.extendFunctor C)) :=
  extendIso_hom_descShortComplex e S

/-- The strict square multiplies the source by two and the quotient by three. -/
example :
    mapArrowHom (HomologicalComplex.extendMap S.f e)
        (HomologicalComplex.extendMap S.f e) hcInt
        ((e.extendFunctor C).mapArrow.map a) ≫ (extendIso S.f e).hom =
      (extendIso S.f e).hom ≫
        HomologicalComplex.extendMap (mapArrowHom S.f S.f hcNat a) e :=
  extendIso_naturality e hcNat hcInt a

private def KI : CochainComplex C ℤ := K.extend e
private def MI : CochainComplex C ℤ := M.extend e
private def SI : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (biprod.inl : KI ⟶ KI ⊞ MI)
    (biprod.snd : KI ⊞ MI ⟶ MI) (by simp)

private theorem SI_shortExact : SI.ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct KI MI).shortExact

private def MI_zero_iso : MI.X 0 ≅ V := M.extendXIso e (i := 0) (by simp)

/-- The actual descendant detects the original nonzero quotient module. -/
private theorem descendant_coordinate :
    MI_zero_iso.inv ≫ ((biprod.inr : MI ⟶ KI ⊞ MI)).f 0 ≫ inrX SI.f 0 ≫
        (descShortComplex SI).f 0 ≫ MI_zero_iso.hom = 𝟙 V := by
  let u : MI ⟶ SI.X₂ := (biprod.inr : MI ⟶ KI ⊞ MI)
  let p : SI.X₂ ⟶ MI := SI.g
  let j : SI.X₂ ⟶ homotopyCofiber SI.f := inr SI.f
  let d : homotopyCofiber SI.f ⟶ MI := descShortComplex SI
  have hd : j ≫ d = p := inr_descShortComplex SI
  have hp : u ≫ p = 𝟙 MI := by
    change (biprod.inr : MI ⟶ KI ⊞ MI) ≫ (biprod.snd : KI ⊞ MI ⟶ MI) = _
    exact biprod.inr_snd
  have hu : u ≫ j ≫ d = 𝟙 MI := (congrArg (fun f => u ≫ f) hd).trans hp
  have h₀ : u.f 0 ≫ j.f 0 ≫ d.f 0 = 𝟙 (MI.X 0) :=
    congrArg (fun f : MI ⟶ MI => f.f 0) hu
  change MI_zero_iso.inv ≫ u.f 0 ≫ j.f 0 ≫ d.f 0 ≫ MI_zero_iso.hom = _
  simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id] using
    congrArg (fun f => MI_zero_iso.inv ≫ f ≫ MI_zero_iso.hom) h₀

example : (descShortComplex SI).f 0 ≠ 0 := by
  intro h
  let t : V ⟶ (homotopyCofiber SI.f).X 0 :=
    MI_zero_iso.inv ≫ ((biprod.inr : MI ⟶ SI.X₂)).f 0 ≫ inrX SI.f 0
  let d : (homotopyCofiber SI.f).X 0 ⟶ MI.X 0 := (descShortComplex SI).f 0
  have hd : d = 0 := h
  have hv : t ≫ d ≫ MI_zero_iso.hom = 𝟙 V := descendant_coordinate
  have he : t ≫ d ≫ MI_zero_iso.hom = (0 : V ⟶ V) :=
    (Category.assoc t d MI_zero_iso.hom).symm.trans
      ((congrArg (fun f => f ≫ MI_zero_iso.hom) (congrArg (fun f => t ≫ f) hd)).trans
        ((congrArg (fun f => f ≫ MI_zero_iso.hom)
          (comp_zero : t ≫ (0 : (homotopyCofiber SI.f).X 0 ⟶ MI.X 0) = 0)).trans
            (zero_comp : (0 : V ⟶ MI.X 0) ≫ MI_zero_iso.hom = 0)))
  have hz : (0 : V ⟶ V) = 𝟙 V := he.symm.trans hv
  have hvalue := congrArg (fun f : V ⟶ V => f.hom (1 : ℚ)) hz
  change (0 : ℚ) = 1 at hvalue
  norm_num at hvalue

/-- Outgoing-closed restriction is tested at its incoming boundary zero.
No nonexistent predecessor for `up ℕ` is supplied. -/
example :
    (restrictionIso SI.f eup).hom ≫
        descShortComplex (SI.map (eup.restrictionFunctor C)) =
      HomologicalComplex.restrictionMap (descShortComplex SI) eup :=
  restrictionIso_hom_descShortComplex eup SI

example :
    inrX SI.f (eup.f 0) ≫ ((homotopyCofiber SI.f).restrictionXIso eup rfl).inv ≫
        (restrictionIso SI.f eup).hom.f 0 =
      (SI.X₂.restrictionXIso eup rfl).inv ≫
        inrX (HomologicalComplex.restrictionMap SI.f eup) 0 :=
  inrX_restrictionIso_hom_f SI.f eup 0

example : QuasiIso (descShortComplex SI) :=
  quasiIso_descShortComplex_up SI SI_shortExact

private def aI : Arrow.mk SI.f ⟶ Arrow.mk SI.f :=
  Arrow.homMk' (2 • 𝟙 KI)
    (biprod.map (2 • 𝟙 KI) (3 • 𝟙 MI)) (w := by simp [SI])

example :
    mapArrowHom SI.f SI.f hcInt aI =
      CochainComplex.mappingCone.map SI.f SI.f aI.left aI.right aI.w.symm :=
  mapArrowHom_eq_mappingCone_map hcInt aI

private def SC : ShortComplex (ChainComplex C ℤ) :=
  SI.map (ChainComplex.cochainComplexEquivalence C).inverse

example :
    ((chainToCochainNatIso (C := C)).app (Arrow.mk SC.f)).hom ≫
        descShortComplex (SC.map (ChainComplex.cochainComplexEquivalence C).functor) =
      (ChainComplex.cochainComplexEquivalence C).functor.map (descShortComplex SC) :=
  chainToCochainNatIso_hom_descShortComplex SC

example : QuasiIso (descShortComplex SC) :=
  quasiIso_descShortComplex SC
    (SI_shortExact.map_of_exact (ChainComplex.cochainComplexEquivalence C).inverse)

#print axioms HomologicalComplex.homotopyCofiber.extendIso_hom_descShortComplex
#print axioms HomologicalComplex.homotopyCofiber.restrictionIso_hom_descShortComplex
#print axioms HomologicalComplex.homotopyCofiber.chainToCochainNatIso_hom_descShortComplex
#print axioms HomologicalComplex.homotopyCofiber.quasiIso_descShortComplex
#print axioms descendant_coordinate

end MathlibExtTest.TruncationHomotopyCofiber
