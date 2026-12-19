/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ChosenUnderComparisonChoice

/-!
# Composition of actual native chosen-under coefficient comparisons

The two earned middle maps and quotient maps compose along exact additive
coefficient functors. Their original projection equations hold before reading
extension classes. A separately supplied direct comparison may have a different
quotient map; native cokernel descent gives its unique difference primitive.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD uE vE wC wD wE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [EnoughInjectives E] [HasExt.{wE} E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Earned chosen-under comparisons compose with their original projections and boundary class.**
Fix abelian $C,D,E$ with independent category and native Ext worlds, enough
injectives, exact additive $F:C\to D$, $G:D\to E$, and original $Y:C$.
Write $i_Z:Z\to I_Z$ for native `Injective.ι`, $Q_Z=\operatorname{coker}(i_Z)$
and $\pi_Z:I_Z\to Q_Z$ for the native projection. There are actual
$v_F:F(I_Y)\to I_{FY}$, $q_F:F(Q_Y)\to Q_{FY}$,
$v_G:G(I_{FY})\to I_{GFY}$ and $q_G:G(Q_{FY})\to Q_{GFY}$ with both
original embedding and projection squares. Their composites
$v=G(v_F);v_G$ and $q=G(q_F);q_G$ satisfy
$GF(i_Y);v=i_{GFY}$ and $GF(\pi_Y);q=v;\pi_{GFY}$, and
$\operatorname{Ext}(GF)([Y\to I_Y\to Q_Y])=
\operatorname{mk}_0(q);[GFY\to I_{GFY}\to Q_{GFY}]$.
The short exact witnesses and all four maps are earned from native chosen-under
factorization; no mapped injectivity or expected composition square is assumed.

Source: derived here. -/
lemma exists_native_chosen_under_coefficient_composition (Y : C) :
    ∃ vF : F.obj (Injective.under Y) ⟶ Injective.under (F.obj Y),
      ∃ qF : F.obj (cokernel (Injective.ι Y)) ⟶ cokernel (Injective.ι (F.obj Y)),
        ∃ vG : G.obj (Injective.under (F.obj Y)) ⟶ Injective.under (G.obj (F.obj Y)),
          ∃ qG : G.obj (cokernel (Injective.ι (F.obj Y))) ⟶
              cokernel (Injective.ι (G.obj (F.obj Y))),
            F.map (Injective.ι Y) ≫ vF = Injective.ι (F.obj Y) ∧
            F.map (cokernel.π (Injective.ι Y)) ≫ qF =
              vF ≫ cokernel.π (Injective.ι (F.obj Y)) ∧
            G.map (Injective.ι (F.obj Y)) ≫ vG = Injective.ι (G.obj (F.obj Y)) ∧
            G.map (cokernel.π (Injective.ι (F.obj Y))) ≫ qG =
              vG ≫ cokernel.π (Injective.ι (G.obj (F.obj Y))) ∧
            (F ⋙ G).map (Injective.ι Y) ≫ (G.map vF ≫ vG) =
              Injective.ι (G.obj (F.obj Y)) ∧
            (F ⋙ G).map (cokernel.π (Injective.ι Y)) ≫ (G.map qF ≫ qG) =
              (G.map vF ≫ vG) ≫ cokernel.π (Injective.ι (G.obj (F.obj Y))) ∧
            ∀ hY : (ShortComplex.cokernelSequence (Injective.ι Y)).ShortExact,
              ∀ hGFY : (ShortComplex.cokernelSequence
                  (Injective.ι (G.obj (F.obj Y)))).ShortExact,
                (hY.extClass.mapExactFunctor (F ⋙ G) :
                  Ext.{wE} ((F ⋙ G).obj (cokernel (Injective.ι Y))) ((F ⋙ G).obj Y) 1) =
                    (Ext.mk₀ (G.map qF ≫ qG)).comp hGFY.extClass (zero_add 1) := by
  obtain ⟨hY, hFY, vF, qF, hvF, hqF, naturalF⟩ :=
    exists_native_chosen_under_coefficient_boundary F Y
  obtain ⟨_, hGFY, vG, qG, hvG, hqG, naturalG⟩ :=
    exists_native_chosen_under_coefficient_boundary G (F.obj Y)
  have hv : (F ⋙ G).map (Injective.ι Y) ≫ (G.map vF ≫ vG) =
      Injective.ι (G.obj (F.obj Y)) := by
    change G.map (F.map (Injective.ι Y)) ≫ (G.map vF ≫ vG) = _
    rw [← Category.assoc, ← G.map_comp, hvF, hvG]
  have hq : (F ⋙ G).map (cokernel.π (Injective.ι Y)) ≫ (G.map qF ≫ qG) =
      (G.map vF ≫ vG) ≫ cokernel.π (Injective.ι (G.obj (F.obj Y))) := by
    change G.map (F.map (cokernel.π (Injective.ι Y))) ≫ (G.map qF ≫ qG) = _
    rw [← Category.assoc, ← G.map_comp, hqF, G.map_comp, Category.assoc, hqG,
      ← Category.assoc]
  refine ⟨vF, qF, vG, qG, hvF, hqF, hvG, hqG, hv, hq, ?_⟩
  intro a b
  calc
    (a.extClass.mapExactFunctor (F ⋙ G) :
        Ext.{wE} ((F ⋙ G).obj (cokernel (Injective.ι Y))) ((F ⋙ G).obj Y) 1) =
        (a.extClass.mapExactFunctor F).mapExactFunctor G :=
      Ext.comp_mapExactFunctor a.extClass F G
    _ = ((Ext.mk₀ qF).comp hFY.extClass (zero_add 1)).mapExactFunctor G := by
      rw [naturalF a hFY]
    _ = (Ext.mk₀ (G.map qF)).comp (hFY.extClass.mapExactFunctor G) (zero_add 1) := by
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    _ = (Ext.mk₀ (G.map qF)).comp ((Ext.mk₀ qG).comp b.extClass (zero_add 1))
        (zero_add 1) := by rw [naturalG hFY b]
    _ = (Ext.mk₀ (G.map qF ≫ qG)).comp b.extClass (zero_add 1) :=
      Ext.mk₀_comp_mk₀_assoc _ _ _

end CategoryTheory.ShortComplex.ShortExact
