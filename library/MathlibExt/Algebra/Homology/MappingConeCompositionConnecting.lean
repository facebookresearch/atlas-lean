/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MappingConeCokernel
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-! Composition-cone boundaries factor through the canonical cokernel short exact sequence. -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cone triangle boundary agrees with the short exact boundary after canonical descent. -/
lemma homologyShiftMap_triangle_shortExact
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    (n n' : ℤ) (h : n + 1 = n') :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (mappingCone.triangle S.f).mor₃ n n' (by omega) =
      homologyMap (mappingCone.descShortComplex S) n ≫ hS.δ n n' h := by
  let homologyZero := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  let T := mappingCone.triangle S.f
  let E := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n
  let E' := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n'
  have hShift : (1 : ℤ) + n = n' := (add_comm 1 n).trans h
  have hRel : (ComplexShape.up ℤ).Rel n n' := h
  let m : (mappingCone S.f).homology n ⟶ S.X₁.homology n' :=
    homologyZero.shiftMap T.mor₃ n n' hShift
  let d : (mappingCone S.f).homology n ⟶ S.X₃.homology n :=
    homologyMap (mappingCone.descShortComplex S) n
  let δ : S.X₃.homology n ⟶ S.X₁.homology n' := hS.δ n n' hRel
  let a := E.hom.app (mappingCone S.f)
  let b := E'.inv.app S.X₁
  have hd : a ≫ m ≫ b = a ≫ d ≫ δ ≫ b :=
    (homologySequenceδ_quotient_mapTriangle_obj T n n' h).symm.trans
      (mappingCone.homologySequenceδ_triangleh (S := S) hS n n' h)
  change m = d ≫ δ
  apply (cancel_epi (E.hom.app (mappingCone S.f))).1
  apply (cancel_mono (E'.inv.app S.X₁)).1
  change (a ≫ m) ≫ b = (a ≫ (d ≫ δ)) ≫ b
  calc
    _ = a ≫ m ≫ b := Category.assoc a m b
    _ = a ≫ d ≫ δ ≫ b := hd
    _ = a ≫ ((d ≫ δ) ≫ b) :=
      congrArg (fun z => a ≫ z) (Category.assoc d δ b).symm
    _ = _ := (Category.assoc a (d ≫ δ) b).symm

/-- The composition boundary is the second cone boundary followed by the first inclusion. -/
lemma homologyShiftMap_mappingConeCompTriangle
    {F G H : CochainComplex C ℤ} (f : F ⟶ G) (g : G ⟶ H)
    (n n' : ℤ) (h : n + 1 = n') :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (mappingConeCompTriangle f g).mor₃ n n' (by omega) =
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
          (mappingCone.triangle g).mor₃ n n' (by omega) ≫ homologyMap (mappingCone.inr f) n' := by
  let homologyZero := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  have hShift : (1 : ℤ) + n = n' := (add_comm 1 n).trans h
  let t : mappingCone g ⟶ G⟦(1 : ℤ)⟧ := (mappingCone.triangle g).mor₃
  let u : G ⟶ mappingCone f := mappingCone.inr f
  let v : mappingCone g ⟶ (mappingCone f)⟦(1 : ℤ)⟧ :=
    (mappingConeCompTriangle f g).mor₃
  have hm : v = t ≫ u⟦(1 : ℤ)⟧' := mappingConeCompTriangle_mor₃ f g
  change homologyZero.shiftMap v n n' hShift =
    homologyZero.shiftMap t n n' hShift ≫ homologyMap u n'
  exact (congrArg (fun x : mappingCone g ⟶ (mappingCone f)⟦(1 : ℤ)⟧ =>
      homologyZero.shiftMap x n n' hShift) hm).trans
    (homologyZero.shiftMap_comp t u n n' hShift)

/-- A monic second map gives a boundary factorization through its cokernel sequence. -/
lemma homologyShiftMap_mappingConeCompTriangle_cokernel
    {F G H : CochainComplex C ℤ} (f : F ⟶ G) (g : G ⟶ H) [Mono g]
    (n n' : ℤ) (h : n + 1 = n') :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (mappingConeCompTriangle f g).mor₃ n n' (by omega) =
      homologyMap (mappingCone.toCokernel g) n ≫
        (mappingCone.cokernelSequence_shortExact g).δ n n' h ≫
          homologyMap (mappingCone.inr f) n' := by
  let homologyZero := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  have hShift : (1 : ℤ) + n = n' := (add_comm 1 n).trans h
  have hRel : (ComplexShape.up ℤ).Rel n n' := h
  let a : (mappingCone g).homology n ⟶ (mappingCone f).homology n' :=
    homologyZero.shiftMap (mappingConeCompTriangle f g).mor₃ n n' hShift
  let b : (mappingCone g).homology n ⟶ G.homology n' :=
    homologyZero.shiftMap (mappingCone.triangle g).mor₃ n n' hShift
  let d : (mappingCone g).homology n ⟶ (cokernel g).homology n :=
    homologyMap (mappingCone.toCokernel g) n
  let δ : (cokernel g).homology n ⟶ G.homology n' :=
    (mappingCone.cokernelSequence_shortExact g).δ n n' hRel
  let u : G.homology n' ⟶ (mappingCone f).homology n' :=
    homologyMap (mappingCone.inr f) n'
  have hComp : a = b ≫ u := homologyShiftMap_mappingConeCompTriangle f g n n' h
  have hShort : b = d ≫ δ :=
    homologyShiftMap_triangle_shortExact (mappingCone.cokernelSequence g)
      (mappingCone.cokernelSequence_shortExact g) n n' h
  change a = d ≫ δ ≫ u
  exact hComp.trans
    ((congrArg (fun z : (mappingCone g).homology n ⟶ G.homology n' => z ≫ u) hShort).trans
      (Category.assoc d δ u))

/-- Canonical descent of both cones expresses the boundary in cokernel coordinates. -/
lemma homologyShiftMap_mappingConeCompTriangle_toCokernel
    {F G H : CochainComplex C ℤ} (f : F ⟶ G) (g : G ⟶ H) [Mono g]
    (n n' : ℤ) (h : n + 1 = n') :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (mappingConeCompTriangle f g).mor₃ n n' (by omega) ≫
          homologyMap (mappingCone.toCokernel f) n' =
      homologyMap (mappingCone.toCokernel g) n ≫
        (mappingCone.cokernelSequence_shortExact g).δ n n' h ≫
          homologyMap (cokernel.π f) n' := by
  let homologyZero := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  have hShift : (1 : ℤ) + n = n' := (add_comm 1 n).trans h
  have hRel : (ComplexShape.up ℤ).Rel n n' := h
  let a : (mappingCone g).homology n ⟶ (mappingCone f).homology n' :=
    homologyZero.shiftMap (mappingConeCompTriangle f g).mor₃ n n' hShift
  let d : (mappingCone g).homology n ⟶ (cokernel g).homology n :=
    homologyMap (mappingCone.toCokernel g) n
  let δ : (cokernel g).homology n ⟶ G.homology n' :=
    (mappingCone.cokernelSequence_shortExact g).δ n n' hRel
  let u : G.homology n' ⟶ (mappingCone f).homology n' :=
    homologyMap (mappingCone.inr f) n'
  let v : (mappingCone f).homology n' ⟶ (cokernel f).homology n' :=
    homologyMap (mappingCone.toCokernel f) n'
  let p : G.homology n' ⟶ (cokernel f).homology n' := homologyMap (cokernel.π f) n'
  have ha : a = d ≫ δ ≫ u :=
    homologyShiftMap_mappingConeCompTriangle_cokernel f g n n' h
  have hp : u ≫ v = p := mappingCone.homology_inr_toCokernel f n'
  change a ≫ v = d ≫ δ ≫ p
  calc
    _ = (d ≫ (δ ≫ u)) ≫ v :=
      congrArg (fun z : (mappingCone g).homology n ⟶ (mappingCone f).homology n' => z ≫ v) ha
    _ = d ≫ δ ≫ (u ≫ v) :=
      (Category.assoc d (δ ≫ u) v).trans (congrArg (fun z => d ≫ z) (Category.assoc δ u v))
    _ = _ := congrArg (fun z : G.homology n' ⟶ (cokernel f).homology n' => d ≫ δ ≫ z) hp

/-- Cone-to-cokernel homology isomorphisms transport the composition boundary. -/
lemma homologyToCokernelIso_inv_comp_compositionBoundary
    {F G H : CochainComplex C ℤ} (f : F ⟶ G) (g : G ⟶ H) [Mono f] [Mono g]
    (n n' : ℤ) (h : n + 1 = n') :
    (mappingCone.homologyToCokernelIso g n).inv ≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
          (mappingConeCompTriangle f g).mor₃ n n' (by omega) ≫
            (mappingCone.homologyToCokernelIso f n').hom =
      (mappingCone.cokernelSequence_shortExact g).δ n n' h ≫
        homologyMap (cokernel.π f) n' := by
  let homologyZero := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  have hShift : (1 : ℤ) + n = n' := (add_comm 1 n).trans h
  have hRel : (ComplexShape.up ℤ).Rel n n' := h
  let eG := mappingCone.homologyToCokernelIso g n
  let eF := mappingCone.homologyToCokernelIso f n'
  let a : (mappingCone g).homology n ⟶ (mappingCone f).homology n' :=
    homologyZero.shiftMap (mappingConeCompTriangle f g).mor₃ n n' hShift
  let δ : (cokernel g).homology n ⟶ G.homology n' :=
    (mappingCone.cokernelSequence_shortExact g).δ n n' hRel
  let p : G.homology n' ⟶ (cokernel f).homology n' := homologyMap (cokernel.π f) n'
  have ha : a ≫ eF.hom = eG.hom ≫ δ ≫ p :=
    homologyShiftMap_mappingConeCompTriangle_toCokernel f g n n' h
  change eG.inv ≫ (a ≫ eF.hom) = δ ≫ p
  exact (congrArg (fun z : (mappingCone g).homology n ⟶ (cokernel f).homology n' =>
      eG.inv ≫ z) ha).trans (eG.inv_hom_id_assoc (δ ≫ p))

end CochainComplex
