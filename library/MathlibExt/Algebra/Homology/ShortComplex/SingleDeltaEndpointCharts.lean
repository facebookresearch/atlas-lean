/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaExactCoefficientInterchange
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Endpoint charts for the intrinsic connecting map

Let C be abelian with its derived category, S a short exact
sequence, and b₁:S.X₁≅K and b₃:S.X₃≅Q endpoint isomorphisms.
The charted map is single(b₃⁻¹);δS;single(b₁)[1]. Only the source and
shifted target coordinates change. The short exact sequence,
connecting map and positive shift are retained.

sequence morphisms give naturality in transported endpoint maps.
Recharting, recovery and zero detection make this usable with canonical
kernel/cokernel block presentations without another triangle construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  {K Q K' Q' : C}

/-- **The connecting map in endpoint coordinates.**
For abelian C, short exact S and isomorphisms b₁:S.X₁≅K,
b₃:S.X₃≅Q, the map Q[0]→K[1] is δS conjugated by these charts.
The inverse of b₃ acts first and the hom of b₁ acts after δS with shift +1.
-/
def singleDeltaInCharts (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    (DerivedCategory.singleFunctor C 0).obj Q ⟶
      ((DerivedCategory.singleFunctor C 0).obj K)⟦(1 : ℤ)⟧ :=
  (DerivedCategory.singleFunctor C 0).map b₃.inv ≫ hS.singleδ ≫
    ((DerivedCategory.singleFunctor C 0).map b₁.hom)⟦(1 : ℤ)⟧'

/-- **Removing both endpoint charts recovers the same intrinsic δS.**
For the b₁:S.X₁≅K and b₃:S.X₃≅Q, precompose by single(b₃)
and postcompose by single(b₁⁻¹)[1]. Their inverse identities cancel
and the result is hS.singleδ, with its source, target and sign.
-/
theorem singleDeltaInCharts_recover (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    (DerivedCategory.singleFunctor C 0).map b₃.hom ≫ singleDeltaInCharts hS b₁ b₃ ≫
        ((DerivedCategory.singleFunctor C 0).map b₁.inv)⟦(1 : ℤ)⟧' = hS.singleδ := by
  simp [singleDeltaInCharts, Category.assoc, ← Functor.map_comp]

/-- **endpoint charts detect precisely the zero intrinsic connecting map.**
In abelian C, for the given short exact S and b₁,b₃, the charted map
singleDeltaInCharts hS b₁ b₃ is zero if and only if hS.singleδ is zero.
This is isomorphism cancellation and assumes no splitting or vanishing result.
-/
theorem singleDeltaInCharts_eq_zero_iff (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    singleDeltaInCharts hS b₁ b₃ = 0 ↔ hS.singleδ = 0 := by
  constructor
  · intro hz
    rw [← singleDeltaInCharts_recover hS b₁ b₃, hz, zero_comp, comp_zero]
  · intro hz
    simp only [singleDeltaInCharts, hz, zero_comp, comp_zero]

/-- **Changing endpoint coordinates has the ordinary conjugation formula.**
Given the b₁:S.X₁≅K,b₃:S.X₃≅Q and further isomorphisms
k:K≅K',q:Q≅Q', the new map equals single(q⁻¹);the old map;single(k)[1].
Both sides use the same δS and retain shift +1.
-/
theorem singleDeltaInCharts_rechart (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q)
    (k : K ≅ K') (q : Q ≅ Q') :
    singleDeltaInCharts hS (b₁ ≪≫ k) (b₃ ≪≫ q) =
      (DerivedCategory.singleFunctor C 0).map q.inv ≫ singleDeltaInCharts hS b₁ b₃ ≫
        ((DerivedCategory.singleFunctor C 0).map k.hom)⟦(1 : ℤ)⟧' := by
  simp only [singleDeltaInCharts, Iso.trans_inv, Iso.trans_hom,
    Functor.map_comp, Category.assoc]

/-- **A sequence morphism induces the charted endpoint naturality square.**
For φ:S→T, hS,hT and charts b₁,b₃ at S and c₁,c₃ at T,
put a₁=b₁⁻¹;φ.τ₁;c₁ and a₃=b₃⁻¹;φ.τ₃;c₃. Then
δS,charts;single(a₁)[1]=single(a₃);δT,charts. The φ endpoint maps
are the components of that sequence morphism.
-/
theorem singleDeltaInCharts_naturality (φ : S ⟶ T)
    (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q)
    (c₁ : T.X₁ ≅ K') (c₃ : T.X₃ ≅ Q') :
    singleDeltaInCharts hS b₁ b₃ ≫
        ((DerivedCategory.singleFunctor C 0).map (b₁.inv ≫ φ.τ₁ ≫ c₁.hom))⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor C 0).map (b₃.inv ≫ φ.τ₃ ≫ c₃.hom) ≫
        singleDeltaInCharts hT c₁ c₃ := by
  have hn : hS.singleδ ≫ ((DerivedCategory.singleFunctor C 0).map φ.τ₁)⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor C 0).map φ.τ₃ ≫ hT.singleδ :=
    (ShortComplex.ShortExact.singleTriangle.map hS hT φ).comm₃
  have ht := congrArg (fun f => (DerivedCategory.singleFunctor C 0).map b₃.inv ≫ f ≫
    ((DerivedCategory.singleFunctor C 0).map c₁.hom)⟦(1 : ℤ)⟧') hn
  have hb : ((DerivedCategory.singleFunctor C 0).map b₁.hom)⟦(1 : ℤ)⟧' ≫
      ((DerivedCategory.singleFunctor C 0).map b₁.inv)⟦(1 : ℤ)⟧' = 𝟙 _ := by
    rw [← (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_comp,
      ← (DerivedCategory.singleFunctor C 0).map_comp, b₁.hom_inv_id,
      (DerivedCategory.singleFunctor C 0).map_id,
      (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id]
  have hc : (DerivedCategory.singleFunctor C 0).map c₃.hom ≫
      (DerivedCategory.singleFunctor C 0).map c₃.inv = 𝟙 _ := by
    rw [← (DerivedCategory.singleFunctor C 0).map_comp, c₃.hom_inv_id,
      (DerivedCategory.singleFunctor C 0).map_id]
  simp only [singleDeltaInCharts, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (((DerivedCategory.singleFunctor C 0).map b₁.hom)⟦(1 : ℤ)⟧')
      (((DerivedCategory.singleFunctor C 0).map b₁.inv)⟦(1 : ℤ)⟧')
      (((DerivedCategory.singleFunctor C 0).map φ.τ₁)⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor C 0).map c₁.hom)⟦(1 : ℤ)⟧'),
    hb, Category.id_comp,
    ← Category.assoc ((DerivedCategory.singleFunctor C 0).map c₃.hom)
      ((DerivedCategory.singleFunctor C 0).map c₃.inv)
      (hT.singleδ ≫ ((DerivedCategory.singleFunctor C 0).map c₁.hom)⟦(1 : ℤ)⟧'),
    hc, Category.id_comp]
  simpa only [Category.assoc] using ht

/-- **The kernel chart alone is the shifted target specialization.**
For the S and b₁:S.X₁≅K, the identity chart at S.X₃ yields
hS.singleδ;single(b₁)[1], with no change of source coordinates.
-/
theorem singleDeltaInCharts_target_only (b₁ : S.X₁ ≅ K) :
    singleDeltaInCharts hS b₁ (Iso.refl S.X₃) =
      hS.singleδ ≫ ((DerivedCategory.singleFunctor C 0).map b₁.hom)⟦(1 : ℤ)⟧' := by
  simp only [singleDeltaInCharts, Iso.refl_inv, Functor.map_id, Category.id_comp]

/-- **The cokernel chart alone is the inverse source specialization.**
For the S and b₃:S.X₃≅Q, the identity chart at S.X₁ yields
single(b₃⁻¹);hS.singleδ, with no change of shifted target coordinates.
-/
theorem singleDeltaInCharts_source_only (b₃ : S.X₃ ≅ Q) :
    singleDeltaInCharts hS (Iso.refl S.X₁) b₃ =
      (DerivedCategory.singleFunctor C 0).map b₃.inv ≫ hS.singleδ := by
  simp only [singleDeltaInCharts, Iso.refl_hom, Functor.map_id, Category.comp_id]

end CategoryTheory.ShortComplex
