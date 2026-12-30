/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnor
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Naturality of the original sequential cochain Milnor maps

An arbitrary morphism of inverse cochain towers induces the actual
product map and limit map. These form a morphism of the original Roos
short complexes. Native connecting-map naturality and the original
product-homology comparisons give a morphism of the canonical Milnor
short exact sequences. No compatibility of the chosen bonding sections
is needed: the sections establish short exactness, not the maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} [HasLimit T] [HasLimit U]

local instance sequentialMilnorNaturalityHasLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- The original product and limit maps form a morphism of the native
Roos short complexes. -/
def sequentialCochainRoosMap (α : T ⟶ U) :
    sequentialLimitShortComplex T ⟶ sequentialLimitShortComplex U where
  τ₁ := limMap α
  τ₂ := sequentialProductMap α
  τ₃ := sequentialProductMap α
  comm₁₂ := (sequentialLimitToProduct_naturality α).symm
  comm₂₃ := sequentialDifference_naturality α

variable
  (s : ∀ (k : ℕ) (i : ℤ), (T.obj (op k)).X i ⟶ (T.obj (op (k + 1))).X i)
  (hs : ∀ (k : ℕ) (i : ℤ),
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)
  (t : ∀ (k : ℕ) (i : ℤ), (U.obj (op k)).X i ⟶ (U.obj (op (k + 1))).X i)
  (ht : ∀ (k : ℕ) (i : ℤ),
    t k i ≫ (U.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)

/-- The native cochain connecting maps preserve every arbitrary
original tower morphism. -/
@[reassoc]
theorem sequentialCochainConnecting_naturality (α : T ⟶ U) (n : ℤ) :
    homologyMap (sequentialProductMap α) (n - 1) ≫
        sequentialCochainConnecting U t ht n =
      sequentialCochainConnecting T s hs n ≫ homologyMap (limMap α) n := by
  let R := sequentialLimitShortComplex T
  let S := sequentialLimitShortComplex U
  let φ : R ⟶ S := sequentialCochainRoosMap α
  let hR : R.ShortExact := sequentialCochainRoos_shortExact T s hs
  let hS : S.ShortExact := sequentialCochainRoos_shortExact U t ht
  let p : R.X₃ ⟶ S.X₃ := sequentialProductMap α
  let q : R.X₁ ⟶ S.X₁ := limMap α
  let δR : R.X₃.homology (n - 1) ⟶ R.X₁.homology n := sequentialCochainConnecting T s hs n
  let δS : S.X₃.homology (n - 1) ⟶ S.X₁.homology n := sequentialCochainConnecting U t ht n
  have hn : (ComplexShape.up ℤ).Rel (n - 1) n := by
    change (n - 1) + 1 = n
    omega
  have h : homologyMap p (n - 1) ≫ δS = δR ≫ homologyMap q n :=
    (HomologicalComplex.HomologySequence.δ_naturality φ hR hS (n - 1) n hn).symm
  exact h

/-- The inverse product-homology comparison preserves the original
product map of a tower morphism. -/
@[reassoc]
theorem sequentialCochainProductHomologyIso_inv_naturality
    (α : T ⟶ U) (n : ℤ) :
    sequentialProductMap
        (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n)) ≫
        (sequentialCochainProductHomologyIso U n).inv =
      (sequentialCochainProductHomologyIso T n).inv ≫
        homologyMap (sequentialProductMap α) n := by
  apply (cancel_mono (sequentialCochainProductHomologyIso U n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    sequentialCochainProductHomologyIso_naturality, Iso.inv_hom_id_assoc]

/-- The first canonical Milnor map is natural for the actual lim¹ map
of the original homology towers. -/
@[reassoc]
theorem sequentialCochainMilnor_left_naturality (α : T ⟶ U) (n : ℤ) :
    sequentialLimOneMap
        (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) (n - 1))) ≫
        (sequentialCochainMilnor U t ht n).f =
      (sequentialCochainMilnor T s hs n).f ≫ homologyMap (limMap α) n := by
  let H := homologyFunctor C (ComplexShape.up ℤ) (n - 1)
  let A := sequentialCochainHomologyTower T (n - 1)
  let B := sequentialCochainHomologyTower U (n - 1)
  let β : A ⟶ B := Functor.whiskerRight α H
  let πT := sequentialLimOneπ A
  let πU := sequentialLimOneπ B
  let fT : sequentialLimOne A ⟶ (limit T).homology n := (sequentialCochainMilnor T s hs n).f
  let fU : sequentialLimOne B ⟶ (limit U).homology n := (sequentialCochainMilnor U t ht n).f
  let eT := (sequentialCochainProductHomologyIso T (n - 1)).inv
  let eU := (sequentialCochainProductHomologyIso U (n - 1)).inv
  let δT := sequentialCochainConnecting T s hs n
  let δU := sequentialCochainConnecting U t ht n
  let m := sequentialLimOneMap β
  let p := sequentialProductMap β
  let a := homologyMap (sequentialProductMap α) (n - 1)
  let l := homologyMap (limMap α) n
  have hπ : πT ≫ m = p ≫ πU := sequentialLimOneπ_comp_map β
  have hT : πT ≫ fT = eT ≫ δT := sequentialCochainMilnor_π_f T s hs n
  have hU : πU ≫ fU = eU ≫ δU := sequentialCochainMilnor_π_f U t ht n
  have he : p ≫ eU = eT ≫ a := sequentialCochainProductHomologyIso_inv_naturality α (n - 1)
  have hδ : a ≫ δU = δT ≫ l := sequentialCochainConnecting_naturality s hs t ht α n
  have hProjected : πT ≫ (m ≫ fU) = p ≫ (eU ≫ δU) :=
    (Category.assoc πT m fU).symm.trans
      ((congrArg (fun f => f ≫ fU) hπ).trans
        ((Category.assoc p πU fU).trans (congrArg (fun f => p ≫ f) hU)))
  have hNaturality : p ≫ (eU ≫ δU) = eT ≫ (δT ≫ l) :=
    (Category.assoc p eU δU).symm.trans
      ((congrArg (fun f => f ≫ δU) he).trans
        ((Category.assoc eT a δU).trans (congrArg (fun f => eT ≫ f) hδ)))
  have hOriginal : πT ≫ (fT ≫ l) = eT ≫ (δT ≫ l) :=
    (Category.assoc πT fT l).symm.trans
      ((congrArg (fun f => f ≫ l) hT).trans (Category.assoc eT δT l))
  exact (cancel_epi πT).1 (hProjected.trans (hNaturality.trans hOriginal.symm))

/-- The last canonical Milnor map is natural for the actual map of
the original homology limits, as checked on all original limit legs. -/
@[reassoc]
theorem sequentialCochainMilnor_right_naturality (α : T ⟶ U) (n : ℤ) :
    homologyMap (limMap α) n ≫ (sequentialCochainMilnor U t ht n).g =
      (sequentialCochainMilnor T s hs n).g ≫
        limMap (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n)) := by
  let H := homologyFunctor C (ComplexShape.up ℤ) n
  let A := sequentialCochainHomologyTower T n
  let B := sequentialCochainHomologyTower U n
  let β : A ⟶ B := Functor.whiskerRight α H
  let gT : H.obj (limit T) ⟶ limit A := (sequentialCochainMilnor T s hs n).g
  let gU : H.obj (limit U) ⟶ limit B := (sequentialCochainMilnor U t ht n).g
  let l := limMap α
  let m := limMap β
  have h : H.map l ≫ gU = gT ≫ m := by
    apply limit.hom_ext (F := B)
    rintro ⟨k⟩
    let pT : limit A ⟶ H.obj (T.obj (op k)) := limit.π A (op k)
    let pU : limit B ⟶ H.obj (U.obj (op k)) := limit.π B (op k)
    let qT := limit.π T (op k)
    let qU := limit.π U (op k)
    let a := α.app (op k)
    have hT : gT ≫ pT = H.map qT := sequentialCochainMilnor_g_π T s hs n k
    have hU : gU ≫ pU = H.map qU := sequentialCochainMilnor_g_π U t ht n k
    have hl : l ≫ qU = qT ≫ a := limMap_π α (op k)
    have hm : m ≫ pU = pT ≫ H.map a := limMap_π β (op k)
    have hLeft : (H.map l ≫ gU) ≫ pU = H.map (qT ≫ a) :=
      (Category.assoc (H.map l) gU pU).trans
        ((congrArg (fun f => H.map l ≫ f) hU).trans
          ((H.map_comp l qU).symm.trans (congrArg (fun f : limit T ⟶ U.obj (op k) => H.map f) hl)))
    have hRight : (gT ≫ m) ≫ pU = H.map (qT ≫ a) :=
      (Category.assoc gT m pU).trans
        ((congrArg (fun f => gT ≫ f) hm).trans
          ((Category.assoc gT pT (H.map a)).symm.trans
            ((congrArg (fun f => f ≫ H.map a) hT).trans (H.map_comp qT a).symm)))
    exact hLeft.trans hRight.symm
  exact h

/-- The morphism of canonical native Milnor short exact sequences.
Its three components are the original lim¹ map, homology of the
original cochain-limit map, and the original homology-limit map. -/
def sequentialCochainMilnorMap (α : T ⟶ U) (n : ℤ) :
    sequentialCochainMilnor T s hs n ⟶ sequentialCochainMilnor U t ht n where
  τ₁ := sequentialLimOneMap
    (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) (n - 1)))
  τ₂ := homologyMap (limMap α) n
  τ₃ := limMap (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n))
  comm₁₂ := sequentialCochainMilnor_left_naturality s hs t ht α n
  comm₂₃ := sequentialCochainMilnor_right_naturality s hs t ht α n

/-- The first component of the Milnor morphism is the original lim¹ map. -/
@[simp]
theorem sequentialCochainMilnorMap_τ₁ (α : T ⟶ U) (n : ℤ) :
    (sequentialCochainMilnorMap s hs t ht α n).τ₁ =
      sequentialLimOneMap
        (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) (n - 1))) := rfl

/-- The middle component is homology of the original cochain-limit map. -/
@[simp]
theorem sequentialCochainMilnorMap_τ₂ (α : T ⟶ U) (n : ℤ) :
    (sequentialCochainMilnorMap s hs t ht α n).τ₂ = homologyMap (limMap α) n := rfl

/-- The right component is the original homology-limit map. -/
@[simp]
theorem sequentialCochainMilnorMap_τ₃ (α : T ⟶ U) (n : ℤ) :
    (sequentialCochainMilnorMap s hs t ht α n).τ₃ =
      limMap (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n)) := rfl

end HomologicalComplex
