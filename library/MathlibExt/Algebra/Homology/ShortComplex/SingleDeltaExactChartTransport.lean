/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaEndpointCharts

/-!
# Exact coefficient transport in intrinsic connecting-map charts

For independent abelian C,D and an actual additive exact F:C→D, the
native derived functor and its single comparison transport the original
connecting map. Actual endpoint charts then express the same equality in
kernel/cokernel coordinates. Source and coefficient morphisms combine
through the original sequence square, with the native positive shift.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC tC uD vD tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  {K Q K' Q' : D}

/-- **Source and coefficient naturality hold in actual mapped endpoint charts.**
Let φ:S→T, τ:F→G, b₁:FS.X₁≅K,b₃:FS.X₃≅Q and
c₁:GT.X₁≅K',c₃:GT.X₃≅Q'. The endpoint maps are
bᵢ⁻¹;Fφᵢ;τTᵢ;cᵢ. Their charted connecting square retains the
original genuine mapped sequences and the native target shift +1.

Source: derived here.
-/
theorem singleDeltaInCharts_joint_exact_naturality (φ : S ⟶ T) (τ : F ⟶ G)
    (b₁ : F.obj S.X₁ ≅ K) (b₃ : F.obj S.X₃ ≅ Q)
    (c₁ : G.obj T.X₁ ≅ K') (c₃ : G.obj T.X₃ ≅ Q') :
    singleDeltaInCharts (hS.map_of_exact F) b₁ b₃ ≫
        ((singleFunctor D 0).map
          (b₁.inv ≫ F.map φ.τ₁ ≫ τ.app T.X₁ ≫ c₁.hom))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (b₃.inv ≫ F.map φ.τ₃ ≫ τ.app T.X₃ ≫ c₃.hom) ≫
        singleDeltaInCharts (hT.map_of_exact G) c₁ c₃ := by
  let θ : S.map F ⟶ T.map G := F.mapShortComplex.map φ ≫ T.mapNatTrans τ
  simpa only [θ, Functor.mapShortComplex, ShortComplex.mapNatTrans,
    ShortComplex.Hom.comp, Category.assoc] using
      singleDeltaInCharts_naturality (hS.map_of_exact F) (hT.map_of_exact G)
        θ b₁ b₃ c₁ c₃

/-- **The same charted square admits its coefficient-first endpoint formula.**
For the actual φ,τ and charts bᵢ,cᵢ, replace Fφᵢ;τTᵢ by
τSᵢ;Gφᵢ. Naturality of τ identifies the endpoint maps, so the
same original charted connecting maps obey the resulting equality.

Source: derived here.
-/
theorem singleDeltaInCharts_joint_exact_coefficient_first (φ : S ⟶ T) (τ : F ⟶ G)
    (b₁ : F.obj S.X₁ ≅ K) (b₃ : F.obj S.X₃ ≅ Q)
    (c₁ : G.obj T.X₁ ≅ K') (c₃ : G.obj T.X₃ ≅ Q') :
    singleDeltaInCharts (hS.map_of_exact F) b₁ b₃ ≫
        ((singleFunctor D 0).map
          (b₁.inv ≫ τ.app S.X₁ ≫ G.map φ.τ₁ ≫ c₁.hom))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (b₃.inv ≫ τ.app S.X₃ ≫ G.map φ.τ₃ ≫ c₃.hom) ≫
        singleDeltaInCharts (hT.map_of_exact G) c₁ c₃ := by
  have h₁ := τ.naturality φ.τ₁
  have h₃ := τ.naturality φ.τ₃
  simpa only [Category.assoc, h₁, h₃] using
    singleDeltaInCharts_joint_exact_naturality hS hT φ τ b₁ b₃ c₁ c₃

/-- **A coefficient transformation alone retains the actual charted extension.**
For τ:F→G and actual mapped charts bᵢ,cᵢ at the same short exact S,
the endpoint map is bᵢ⁻¹;τSᵢ;cᵢ. The native connecting square
is the joint formula for the identity source morphism, with no source replacement.

Source: derived here.
-/
theorem singleDeltaInCharts_exact_coefficient_naturality (τ : F ⟶ G)
    (b₁ : F.obj S.X₁ ≅ K) (b₃ : F.obj S.X₃ ≅ Q)
    (c₁ : G.obj S.X₁ ≅ K') (c₃ : G.obj S.X₃ ≅ Q') :
    singleDeltaInCharts (hS.map_of_exact F) b₁ b₃ ≫
        ((singleFunctor D 0).map (b₁.inv ≫ τ.app S.X₁ ≫ c₁.hom))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map (b₃.inv ≫ τ.app S.X₃ ≫ c₃.hom) ≫
        singleDeltaInCharts (hS.map_of_exact G) c₁ c₃ := by
  simpa only [ShortComplex.Hom.id, Functor.map_id, Category.id_comp] using
    singleDeltaInCharts_joint_exact_naturality hS hS (𝟙 S) τ b₁ b₃ c₁ c₃

section DerivedTransport

variable [HasDerivedCategory.{tC} C]

/-- **Native exact derived transport followed by actual endpoint charts has no new sign.**
For genuine S, additive exact F:C→D and b₁:S.X₁≅K₀,b₃:S.X₃≅Q₀,
first transport δS through F.mapDerivedCategory with its native single
comparison. Then conjugate by single(Fb₃⁻¹) and single(Fb₁)[1].
The result is exactly the charted map of the actual mapped original S.

Source: derived here.
-/
theorem singleDeltaInCharts_map_exact
    {K₀ Q₀ : C} (b₁ : S.X₁ ≅ K₀) (b₃ : S.X₃ ≅ Q₀) :
    (singleFunctor D 0).map (F.map b₃.inv) ≫
        ((F.mapDerivedCategorySingleFunctor 0).inv.app S.X₃ ≫
          ShiftedHom.map hS.singleδ F.mapDerivedCategory ≫
            ((F.mapDerivedCategorySingleFunctor 0).hom.app S.X₁)⟦(1 : ℤ)⟧') ≫
        ((singleFunctor D 0).map (F.map b₁.hom))⟦(1 : ℤ)⟧' =
      singleDeltaInCharts (hS.map_of_exact F) (F.mapIso b₁) (F.mapIso b₃) := by
  rw [hS.mapShiftedHom_singleδ' F]
  rfl

/-- **The explicit underlying derived map retains the native commShift inverse.**
For genuine S and additive exact F, expand ShiftedHom.map in the native
single comparison. Its underlying map is F.mapDerivedCategory.map δS
followed by commShiftIso(1).hom at single(S.X₁). This full expression,
including the shift comparison, equals the intrinsic δ of S.map F.

Source: derived here.
-/
theorem singleDelta_map_exact_underlying :
    (F.mapDerivedCategorySingleFunctor 0).inv.app S.X₃ ≫
        (F.mapDerivedCategory.map hS.singleδ ≫
          (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app
            ((singleFunctor C 0).obj S.X₁)) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app S.X₁)⟦(1 : ℤ)⟧' =
      (hS.map_of_exact F).singleδ := by
  simpa only [ShiftedHom.map] using hS.mapShiftedHom_singleδ' F

end DerivedTransport

end CategoryTheory.ShortComplex
