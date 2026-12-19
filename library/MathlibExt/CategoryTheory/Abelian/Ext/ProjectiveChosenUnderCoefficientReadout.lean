/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.NativeBoundaryModelRepresentatives
public import MathlibExt.CategoryTheory.Abelian.Ext.ChosenUnderCoefficientBoundary

/-!
# Actual projective and native chosen-under coefficient readouts

The original projective presentation and the native chosen injective-under
copresentation earn two representatives of the same native Ext class.
The native target chosen-under comparison then gives an explicit representative
of its coefficient image. The mapped original models need not remain projective
or injective, and no comparison isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D] [HasExt.{wD} D]
  {S : ShortComplex C} (hS : S.ShortExact)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Original projective and actual native chosen-under models earn the coefficient readout.**
Fix abelian $C,D$ with independent category and Ext worlds, enough injectives
in both categories, original short exact $S=(K\to P\to X)$ with native
projective $P$, exact additive $F:C\to D$ and original $e\in\operatorname{Ext}^1(X,Y)$.
Take actual native $i_Y:Y\to I_Y$, $i_{FY}:FY\to I_{FY}$ and their cokernels
$Q_Y,Q_{FY}$ with projections $\pi_Y,\pi_{FY}$.
There are earned short exact witnesses $h_Y,h_{FY}$ and actual maps
$f:K\to Y$, $g:X\to Q_Y$, $v:F(I_Y)\to I_{FY}$ and $q:F(Q_Y)\to Q_{FY}$
with $F(i_Y);v=i_{FY}$, $F(\pi_Y);q=v;\pi_{FY}$,
$[S];\operatorname{mk}_0(f)=e=\operatorname{mk}_0(g);[h_Y]$ and
$\operatorname{Ext}(F)(e)=\operatorname{mk}_0(F(g);q);[h_{FY}]$.
Native Ext exactness earns the original representatives and native chosen-under
factorization earns the target comparison. Projectivity of $F(P)$, injectivity
of $F(I_Y)$, fullness and expected model isomorphisms are not assumed.

Source: derived here. -/
lemma exists_projective_chosen_under_coefficient_readout [Projective S.X₂]
    {Y : C} (e : Ext.{wC} S.X₃ Y 1) :
    ∃ hY : (ShortComplex.cokernelSequence (Injective.ι Y)).ShortExact,
      ∃ hFY : (ShortComplex.cokernelSequence (Injective.ι (F.obj Y))).ShortExact,
        ∃ f : S.X₁ ⟶ Y, ∃ g : S.X₃ ⟶ cokernel (Injective.ι Y),
          ∃ v : F.obj (Injective.under Y) ⟶ Injective.under (F.obj Y),
            ∃ q : F.obj (cokernel (Injective.ι Y)) ⟶ cokernel (Injective.ι (F.obj Y)),
              F.map (Injective.ι Y) ≫ v = Injective.ι (F.obj Y) ∧
              F.map (cokernel.π (Injective.ι Y)) ≫ q = v ≫ cokernel.π (Injective.ι (F.obj Y)) ∧
              hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = e ∧
              (Ext.mk₀ g).comp hY.extClass (zero_add 1) = e ∧
              (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) =
                (Ext.mk₀ (F.map g ≫ q)).comp hFY.extClass (zero_add 1) := by
  obtain ⟨hY, hFY, v, q, hv, hq, natural⟩ :=
    exists_native_chosen_under_coefficient_boundary F Y
  haveI : Injective (ShortComplex.cokernelSequence (Injective.ι Y)).X₂ := by infer_instance
  obtain ⟨f, g, hf, hg⟩ := exists_native_boundary_model_representatives hS hY e
  have hclass := natural hY hFY
  refine ⟨hY, hFY, f, g, v, q, hv, hq, hf, hg, ?_⟩
  calc
    (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) =
        ((Ext.mk₀ g).comp hY.extClass (zero_add 1)).mapExactFunctor F := by rw [hg]
    _ = (Ext.mk₀ (F.map g)).comp (hY.extClass.mapExactFunctor F) (zero_add 1) := by
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    _ = (Ext.mk₀ (F.map g)).comp ((Ext.mk₀ q).comp hFY.extClass (zero_add 1)) (zero_add 1) := by
      rw [hclass]
    _ = (Ext.mk₀ (F.map g ≫ q)).comp hFY.extClass (zero_add 1) :=
      Ext.mk₀_comp_mk₀_assoc _ _ _

end CategoryTheory.ShortComplex.ShortExact
