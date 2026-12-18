/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Intrinsic single connecting maps and joint exact coefficient/source naturality

Let \(C,D\) be abelian with their native derived categories. For a genuine
short exact \(S\), its intrinsic native \(\delta_S\) has target the first
single object shifted by \(+1\). An actual source square and an actual
coefficient transformation between additive exact functors form a genuine
square between the mapped original sequences.

The native single-triangle morphism gives the joint connecting-map equality.
Its source/coefficient interchange retains the original sequences and the
native shift; no connecting-map or triangle factory is replaced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)

/-- **Actual source and exact coefficient transport interchange on the original sequence.**
For an actual \(\varphi:S\to T\) and \(\tau:F\to G\), the first route maps
\(\varphi\) by \(F\), then applies \(\tau\) at \(T\). The second route applies
\(\tau\) at \(S\), then maps \(\varphi\) by \(G\). These are equal original
short-complex morphisms by the three native coefficient naturality squares.

Source: derived here.
-/
theorem exactSourceCoefficientInterchange (φ : S ⟶ T) (τ : F ⟶ G) :
    F.mapShortComplex.map φ ≫ T.mapNatTrans τ =
      S.mapNatTrans τ ≫ G.mapShortComplex.map φ := by
  apply ShortComplex.hom_ext
  · exact τ.naturality φ.τ₁
  · exact τ.naturality φ.τ₂
  · exact τ.naturality φ.τ₃

/-- **The intrinsic native connecting map is jointly natural in source and exact coefficients.**
Let \(\varphi:S\to T\), \(\tau:F\to G\), and \(a_i=\tau_{T_i}\circ F(\varphi_i)\).
For the genuine mapped original short exact sequences, the equality is
\(\delta_{FS};\operatorname{single}(a_1)[1]=\operatorname{single}(a_3);\delta_{GT}\),
where semicolons denote Lean diagrammatic composition. The shift is the
native \(+1\), and no extra minus sign is inserted.

Source: derived here.
-/
theorem singleDelta_joint_exact_naturality (φ : S ⟶ T) (τ : F ⟶ G) :
    (hS.map_of_exact F).singleδ ≫
        ((singleFunctor D 0).map (F.map φ.τ₁ ≫ τ.app T.X₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map (F.map φ.τ₃ ≫ τ.app T.X₃) ≫
        (hT.map_of_exact G).singleδ := by
  let θ : S.map F ⟶ T.map G := F.mapShortComplex.map φ ≫ T.mapNatTrans τ
  simpa only [θ, Functor.mapShortComplex, ShortComplex.mapNatTrans,
    ShortComplex.Hom.comp] using
      ((hS.map_of_exact F).singleTriangle.map (hT.map_of_exact G) θ).comm₃.symm

/-- **The same intrinsic connecting-map square has its actual coefficient-first formula.**
For \(\varphi,\tau\), use \(b_i=G(\varphi_i)\circ\tau_{S_i}\).
The native joint equality becomes
\(\delta_{FS};\operatorname{single}(b_1)[1]=\operatorname{single}(b_3);\delta_{GT}\).
Its exact coefficient and source inputs are the same original ones.

Source: derived here.
-/
theorem singleDelta_joint_exact_naturality_coefficient_first (φ : S ⟶ T) (τ : F ⟶ G) :
    (hS.map_of_exact F).singleδ ≫
        ((singleFunctor D 0).map (τ.app S.X₁ ≫ G.map φ.τ₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map (τ.app S.X₃ ≫ G.map φ.τ₃) ≫
        (hT.map_of_exact G).singleδ := by
  rw [← τ.naturality φ.τ₁, ← τ.naturality φ.τ₃]
  exact singleDelta_joint_exact_naturality hS hT φ τ

/-- **Exact coefficient naturality retains the native connecting map of the original sequence.**
For \(\tau:F\to G\), use the actual identity source square on the same
short exact \(S\). Its connecting-map square has endpoint coefficients
\(\tau_{S_1},\tau_{S_3}\), with the original \(+1\) shift.

Source: derived here.
-/
theorem singleDelta_exact_coefficient_naturality (τ : F ⟶ G) :
    (hS.map_of_exact F).singleδ ≫ ((singleFunctor D 0).map (τ.app S.X₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map (τ.app S.X₃) ≫ (hS.map_of_exact G).singleδ := by
  simpa only [ShortComplex.Hom.id, F.map_id, Category.id_comp] using
    singleDelta_joint_exact_naturality hS hS (𝟙 S) τ

/-- **Exact source naturality retains the native connecting map with unchanged coefficients.**
For the actual \(\varphi:S\to T\), use the identity transformation on \(F\).
The native source square uses \(F(\varphi_1),F(\varphi_3)\) and the same original
mapped short exact sequences, without changing the native sign convention.

Source: derived here.
-/
theorem singleDelta_exact_source_naturality (φ : S ⟶ T) :
    (hS.map_of_exact F).singleδ ≫ ((singleFunctor D 0).map (F.map φ.τ₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map (F.map φ.τ₃) ≫ (hT.map_of_exact F).singleδ := by
  simpa only [NatTrans.id_app, Category.comp_id] using
    singleDelta_joint_exact_naturality hS hT φ (𝟙 F)

end CategoryTheory.ShortComplex
