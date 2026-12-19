/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual coefficient comparisons of native chosen injective-under models

The original chosen injective embedding and the target chosen embedding are
the native `Injective.ι` maps. Native injective factorization supplies the
middle comparison even when the mapped original injective is not injective.
The native preserved-cokernel chart gives the quotient comparison and its
projection law; native extension-class naturality gives the boundary law.
No model-comparison isomorphism is an input or a conclusion.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Native chosen injective-under models have an earned coefficient boundary comparison.**
Fix abelian $C,D$ with independent category and native Ext worlds, enough
injectives in both categories, an exact additive $F:C\to D$, and original $Y:C$.
Let $i_Y:Y\to I_Y$ and $i_{FY}:F(Y)\to I_{FY}$ be the actual native
`Injective.ι` maps, and $Q_Y=\operatorname{coker}(i_Y)$,
$Q_{FY}=\operatorname{coker}(i_{FY})$ with their native projections $\pi_Y,\pi_{FY}$.
Both native cokernel sequences are short exact. There exist actual
$v:F(I_Y)\to I_{FY}$ and $q:F(Q_Y)\to Q_{FY}$ with
$F(i_Y);v=i_{FY}$, $F(\pi_Y);q=v;\pi_{FY}$ and
$\operatorname{Ext}(F)([Y\to I_Y\to Q_Y])=
\operatorname{mk}_0(q);[FY\to I_{FY}\to Q_{FY}]$.
Native injectivity of $I_{FY}$ constructs $v$, the earned preserved-cokernel
chart constructs $q$, and native class naturality proves the boundary law.
Injectivity of $F(I_Y)$, fullness and expected model isomorphisms are not assumed.

Source: derived here. -/
lemma exists_native_chosen_under_coefficient_boundary (Y : C) :
    (ShortComplex.cokernelSequence (Injective.ι Y)).ShortExact ∧
    (ShortComplex.cokernelSequence (Injective.ι (F.obj Y))).ShortExact ∧
    ∃ v : F.obj (Injective.under Y) ⟶ Injective.under (F.obj Y),
      ∃ q : F.obj (cokernel (Injective.ι Y)) ⟶ cokernel (Injective.ι (F.obj Y)),
        F.map (Injective.ι Y) ≫ v = Injective.ι (F.obj Y) ∧
        F.map (cokernel.π (Injective.ι Y)) ≫ q = v ≫ cokernel.π (Injective.ι (F.obj Y)) ∧
        ∀ hY : (ShortComplex.cokernelSequence (Injective.ι Y)).ShortExact,
          ∀ hFY : (ShortComplex.cokernelSequence (Injective.ι (F.obj Y))).ShortExact,
            (hY.extClass.mapExactFunctor F :
              Ext.{wD} (F.obj (cokernel (Injective.ι Y))) (F.obj Y) 1) =
                (Ext.mk₀ q).comp hFY.extClass (zero_add 1) := by
  have hY : (ShortComplex.cokernelSequence (Injective.ι Y)).ShortExact :=
    ShortExact.mk' (ShortComplex.cokernelSequence_exact _) (by infer_instance) (by infer_instance)
  have hFY : (ShortComplex.cokernelSequence (Injective.ι (F.obj Y))).ShortExact :=
    ShortExact.mk' (ShortComplex.cokernelSequence_exact _) (by infer_instance) (by infer_instance)
  haveI : Mono (F.map (Injective.ι Y)) := by infer_instance
  let v : F.obj (Injective.under Y) ⟶ Injective.under (F.obj Y) :=
    Injective.factorThru (Injective.ι (F.obj Y)) (F.map (Injective.ι Y))
  have hv : F.map (Injective.ι Y) ≫ v = Injective.ι (F.obj Y) := Injective.comp_factorThru _ _
  let q : F.obj (cokernel (Injective.ι Y)) ⟶ cokernel (Injective.ι (F.obj Y)) :=
    (PreservesCokernel.iso F (Injective.ι Y)).hom ≫
      cokernel.map (F.map (Injective.ι Y)) (Injective.ι (F.obj Y)) (𝟙 (F.obj Y)) v
        (by simpa only [Category.id_comp] using hv)
  have hq : F.map (cokernel.π (Injective.ι Y)) ≫ q =
      v ≫ cokernel.π (Injective.ι (F.obj Y)) := by
    dsimp only [q]
    rw [← Category.assoc, PreservesCokernel.π_iso_hom]
    exact cokernel.π_desc _ _ _
  refine ⟨hY, hFY, v, q, hv, hq, ?_⟩
  intro a b
  let φ : (ShortComplex.cokernelSequence (Injective.ι Y)).map F ⟶
      ShortComplex.cokernelSequence (Injective.ι (F.obj Y)) :=
    ShortComplex.homMk (𝟙 (F.obj Y)) v q
      (by simpa only [Category.id_comp] using hv.symm) hq.symm
  have hc := ShortExact.extClass_naturality (a.map_of_exact F) b φ
  change (a.map_of_exact F).extClass.comp (Ext.mk₀ (𝟙 (F.obj Y))) (add_zero 1) =
    (Ext.mk₀ q).comp b.extClass (zero_add 1) at hc
  rw [Ext.mapExactFunctor_extClass]
  simpa only [Ext.comp_mk₀_id] using hc

end CategoryTheory.ShortComplex.ShortExact
