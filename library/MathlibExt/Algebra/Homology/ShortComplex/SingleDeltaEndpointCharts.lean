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

Let C be abelian with its native derived category, S a genuine short exact
sequence, and b₁:S.X₁≅K and b₃:S.X₃≅Q actual endpoint isomorphisms.
The charted map is single(b₃⁻¹);δS;single(b₁)[1]. Only the source and
shifted target coordinates change. The original short exact sequence,
native connecting map and positive shift are retained.

Actual sequence morphisms give naturality in transported endpoint maps.
Recharting, recovery and zero detection make this usable with canonical
kernel/cokernel block presentations without another triangle construction.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  {K Q K' Q' : C}

/-- **The native connecting map in actual endpoint coordinates.**
For abelian C, genuine short exact S and isomorphisms b₁:S.X₁≅K,
b₃:S.X₃≅Q, the map Q[0]→K[1] is δS conjugated by these charts.
The inverse of b₃ acts first and the hom of b₁ acts after δS with shift +1.

Source: derived here.
-/
def singleDeltaInCharts (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    (singleFunctor C 0).obj Q ⟶ ((singleFunctor C 0).obj K)⟦(1 : ℤ)⟧ :=
  (singleFunctor C 0).map b₃.inv ≫ hS.singleδ ≫
    ((singleFunctor C 0).map b₁.hom)⟦(1 : ℤ)⟧'

/-- **Removing both endpoint charts recovers the same intrinsic δS.**
For the actual b₁:S.X₁≅K and b₃:S.X₃≅Q, precompose by single(b₃)
and postcompose by single(b₁⁻¹)[1]. Their native inverse identities cancel
and the result is hS.singleδ, with its original source, target and sign.

Source: derived here.
-/
theorem singleDeltaInCharts_recover (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    (singleFunctor C 0).map b₃.hom ≫ singleDeltaInCharts hS b₁ b₃ ≫
        ((singleFunctor C 0).map b₁.inv)⟦(1 : ℤ)⟧' = hS.singleδ := by
  simp [singleDeltaInCharts, Category.assoc, ← Functor.map_comp]

/-- **Actual endpoint charts detect precisely the zero intrinsic connecting map.**
In abelian C, for the given short exact S and b₁,b₃, the charted map
singleDeltaInCharts hS b₁ b₃ is zero if and only if hS.singleδ is zero.
This is isomorphism cancellation and assumes no splitting or vanishing result.

Source: derived here.
-/
theorem singleDeltaInCharts_eq_zero_iff (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    singleDeltaInCharts hS b₁ b₃ = 0 ↔ hS.singleδ = 0 := by
  constructor
  · intro hz
    rw [← singleDeltaInCharts_recover hS b₁ b₃, hz, zero_comp, comp_zero]
  · intro hz
    simp only [singleDeltaInCharts, hz, zero_comp, comp_zero]

/-- **Changing endpoint coordinates has the ordinary conjugation formula.**
Given the actual b₁:S.X₁≅K,b₃:S.X₃≅Q and further isomorphisms
k:K≅K',q:Q≅Q', the new map equals single(q⁻¹);the old map;single(k)[1].
Both sides use the same native δS and retain shift +1.

Source: derived here.
-/
theorem singleDeltaInCharts_rechart (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q)
    (k : K ≅ K') (q : Q ≅ Q') :
    singleDeltaInCharts hS (b₁ ≪≫ k) (b₃ ≪≫ q) =
      (singleFunctor C 0).map q.inv ≫ singleDeltaInCharts hS b₁ b₃ ≫
        ((singleFunctor C 0).map k.hom)⟦(1 : ℤ)⟧' := by
  simp only [singleDeltaInCharts, Iso.trans_inv, Iso.trans_hom,
    Functor.map_comp, Category.assoc]

/-- **A genuine sequence morphism induces the charted endpoint naturality square.**
For φ:S→T, genuine hS,hT and actual charts b₁,b₃ at S and c₁,c₃ at T,
put a₁=b₁⁻¹;φ.τ₁;c₁ and a₃=b₃⁻¹;φ.τ₃;c₃. Then
δS,charts;single(a₁)[1]=single(a₃);δT,charts. The φ endpoint maps
come from the same original sequence morphism, not an expected square.

Source: derived here.
-/
theorem singleDeltaInCharts_naturality (φ : S ⟶ T)
    (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q)
    (c₁ : T.X₁ ≅ K') (c₃ : T.X₃ ≅ Q') :
    singleDeltaInCharts hS b₁ b₃ ≫
        ((singleFunctor C 0).map (b₁.inv ≫ φ.τ₁ ≫ c₁.hom))⟦(1 : ℤ)⟧' =
      (singleFunctor C 0).map (b₃.inv ≫ φ.τ₃ ≫ c₃.hom) ≫
        singleDeltaInCharts hT c₁ c₃ := by
  have hn : hS.singleδ ≫ ((singleFunctor C 0).map φ.τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor C 0).map φ.τ₃ ≫ hT.singleδ :=
    (hS.singleTriangle.map hT φ).comm₃.symm
  have ht := congrArg (fun f => (singleFunctor C 0).map b₃.inv ≫ f ≫
    ((singleFunctor C 0).map c₁.hom)⟦(1 : ℤ)⟧') hn
  simpa [singleDeltaInCharts, Functor.map_comp, Category.assoc,
    ← Functor.map_comp] using ht

/-- **The kernel chart alone is the shifted target specialization.**
For the genuine S and b₁:S.X₁≅K, the identity chart at S.X₃ yields
hS.singleδ;single(b₁)[1], with no change of source coordinates.

Source: derived here.
-/
theorem singleDeltaInCharts_target_only (b₁ : S.X₁ ≅ K) :
    singleDeltaInCharts hS b₁ (Iso.refl S.X₃) =
      hS.singleδ ≫ ((singleFunctor C 0).map b₁.hom)⟦(1 : ℤ)⟧' := by
  simp only [singleDeltaInCharts, Iso.refl_inv, Functor.map_id, Category.id_comp]

/-- **The cokernel chart alone is the inverse source specialization.**
For the genuine S and b₃:S.X₃≅Q, the identity chart at S.X₁ yields
single(b₃⁻¹);hS.singleδ, with no change of shifted target coordinates.

Source: derived here.
-/
theorem singleDeltaInCharts_source_only (b₃ : S.X₃ ≅ Q) :
    singleDeltaInCharts hS (Iso.refl S.X₁) b₃ =
      (singleFunctor C 0).map b₃.inv ≫ hS.singleδ := by
  simp only [singleDeltaInCharts, Iso.refl_hom, Functor.map_id, Category.comp_id]

end CategoryTheory.ShortComplex
