/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ChosenUnderCoefficientBoundary

/-!
# Actual choice differences of native chosen-under coefficient comparisons

Two actual middle comparison maps may differ. Their difference descends uniquely
through the mapped original cokernel, and the quotient comparison difference
factors through the actual target chosen injective. Its contribution to the
native extension-class readout is zero. The quotient maps themselves are not
identified, and no mapped injectivity is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Two actual native chosen-under comparisons have a unique difference primitive and the same
class readout.**
Fix abelian $C,D$ with independent category and Ext worlds, enough injectives
in both categories, exact additive $F:C\to D$ and original $Y:C$.
Use actual native $i_Y:Y\to I_Y$, $i_{FY}:FY\to I_{FY}$ and cokernels
$Q_Y,Q_{FY}$ with projections $\pi_Y,\pi_{FY}$.
For actual $v_1,v_2:F(I_Y)\to I_{FY}$ and $q_1,q_2:F(Q_Y)\to Q_{FY}$ with
$F(i_Y);v_j=i_{FY}$ and $F(\pi_Y);q_j=v_j;\pi_{FY}$,
there is a unique $d:F(Q_Y)\to I_{FY}$ satisfying
$F(\pi_Y);d=v_1-v_2$ and $q_1-q_2=d;\pi_{FY}$.
Consequently $\operatorname{mk}_0(q_1-q_2);[FY\to I_{FY}\to Q_{FY}]=0$.
Native cokernel descent constructs the primitive and its projection equation
proves uniqueness; native extension-class composition kills its contribution.
No equality of $q_1,q_2$, injectivity of $F(I_Y)$ or expected choice comparison is assumed.

Source: derived here. -/
lemma exists_unique_native_chosen_under_choice_primitive (Y : C)
    (v₁ v₂ : F.obj (Injective.under Y) ⟶ Injective.under (F.obj Y))
    (q₁ q₂ : F.obj (cokernel (Injective.ι Y)) ⟶ cokernel (Injective.ι (F.obj Y)))
    (hv₁ : F.map (Injective.ι Y) ≫ v₁ = Injective.ι (F.obj Y))
    (hv₂ : F.map (Injective.ι Y) ≫ v₂ = Injective.ι (F.obj Y))
    (hq₁ : F.map (cokernel.π (Injective.ι Y)) ≫ q₁ =
      v₁ ≫ cokernel.π (Injective.ι (F.obj Y)))
    (hq₂ : F.map (cokernel.π (Injective.ι Y)) ≫ q₂ =
      v₂ ≫ cokernel.π (Injective.ι (F.obj Y))) :
    (∃! d : F.obj (cokernel (Injective.ι Y)) ⟶ Injective.under (F.obj Y),
      F.map (cokernel.π (Injective.ι Y)) ≫ d = v₁ - v₂ ∧
        q₁ - q₂ = d ≫ cokernel.π (Injective.ι (F.obj Y))) ∧
      ∀ hFY : (ShortComplex.cokernelSequence (Injective.ι (F.obj Y))).ShortExact,
        (Ext.mk₀ (q₁ - q₂)).comp hFY.extClass (zero_add 1) = 0 := by
  have hY : (ShortComplex.cokernelSequence (Injective.ι Y)).ShortExact :=
    ShortExact.mk' (ShortComplex.cokernelSequence_exact _) (by infer_instance) (by infer_instance)
  let hF := hY.map_of_exact F
  haveI : Epi (F.map (cokernel.π (Injective.ι Y))) := hF.epi_g
  have hz : F.map (Injective.ι Y) ≫ (v₁ - v₂) = 0 := by
    rw [comp_sub, hv₁, hv₂, sub_self]
  let d := hF.exact.desc (v₁ - v₂) hz
  have hd : F.map (cokernel.π (Injective.ι Y)) ≫ d = v₁ - v₂ :=
    hF.exact.g_desc (v₁ - v₂) hz
  have hq : q₁ - q₂ = d ≫ cokernel.π (Injective.ι (F.obj Y)) := by
    apply (cancel_epi (F.map (cokernel.π (Injective.ι Y)))).1
    rw [comp_sub, hq₁, hq₂, ← sub_comp, ← hd, Category.assoc]
  refine ⟨⟨d, ⟨hd, hq⟩, ?_⟩, ?_⟩
  · intro d' hd'
    apply (cancel_epi (F.map (cokernel.π (Injective.ι Y)))).1
    exact hd'.1.trans hd.symm
  · intro hFY
    have hc := congrArg (fun a : Ext (Injective.under (F.obj Y)) (F.obj Y) 1 =>
      (Ext.mk₀ d).comp a (zero_add 1)) hFY.comp_extClass
    simpa only [Ext.mk₀_comp_mk₀_assoc, ← hq, Ext.comp_zero] using hc

end CategoryTheory.ShortComplex.ShortExact
