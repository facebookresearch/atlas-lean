/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ChosenUnderNatTransPrimitive

/-!
# The native class contribution of a chosen-under naturality discrepancy

The earned middle-square primitive gives the actual quotient-square discrepancy.
Its original factorization through the target chosen injective makes its native
extension-class contribution zero. No equality of chosen quotient comparisons
or expected naturality square is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D] [HasExt.{wD} D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **The actual chosen-under coefficient-square discrepancy has zero boundary contribution.**
Fix abelian $C,D$ with independent category and Ext worlds, enough injectives,
exact additive $F,G:C\to D$, arbitrary $\tau:F\to G$, and original $Y:C$.
Use native $i_Z:Z\to I_Z$, $Q_Z=\operatorname{coker}(i_Z)$, $\pi_Z$, and
actual comparisons $(v_F,q_F),(v_G,q_G)$ with their embedding and projection
squares. There exist native target-lift maps $t:I_{FY}\to I_{GY}$ and
$r:Q_{FY}\to Q_{GY}$ with $i_{FY};t=\tau_Y;i_{GY}$,
$\pi_{FY};r=t;\pi_{GY}$, and
$\operatorname{mk}_0(q_F;r-\tau_{Q_Y};q_G);[GY\to I_{GY}\to Q_{GY}]=0$.
The actual square difference is the previously earned primitive followed by
$\pi_{GY}$, and native Yoneda composition with the target original short-exact
class kills that factorization. No strict quotient-square equality, invertible
coefficient transformation or mapped injectivity is assumed.

Source: derived here. -/
lemma exists_native_chosen_under_natTrans_zero_boundary_contribution (τ : F ⟶ G) (Y : C)
    (vF : F.obj (Injective.under Y) ⟶ Injective.under (F.obj Y))
    (qF : F.obj (cokernel (Injective.ι Y)) ⟶ cokernel (Injective.ι (F.obj Y)))
    (vG : G.obj (Injective.under Y) ⟶ Injective.under (G.obj Y))
    (qG : G.obj (cokernel (Injective.ι Y)) ⟶ cokernel (Injective.ι (G.obj Y)))
    (hvF : F.map (Injective.ι Y) ≫ vF = Injective.ι (F.obj Y))
    (hqF : F.map (cokernel.π (Injective.ι Y)) ≫ qF =
      vF ≫ cokernel.π (Injective.ι (F.obj Y)))
    (hvG : G.map (Injective.ι Y) ≫ vG = Injective.ι (G.obj Y))
    (hqG : G.map (cokernel.π (Injective.ι Y)) ≫ qG =
      vG ≫ cokernel.π (Injective.ι (G.obj Y))) :
    ∃ t : Injective.under (F.obj Y) ⟶ Injective.under (G.obj Y),
      ∃ r : cokernel (Injective.ι (F.obj Y)) ⟶ cokernel (Injective.ι (G.obj Y)),
        Injective.ι (F.obj Y) ≫ t = τ.app Y ≫ Injective.ι (G.obj Y) ∧
        cokernel.π (Injective.ι (F.obj Y)) ≫ r =
          t ≫ cokernel.π (Injective.ι (G.obj Y)) ∧
        ∀ hGY : (ShortComplex.cokernelSequence (Injective.ι (G.obj Y))).ShortExact,
          (Ext.mk₀ (qF ≫ r - τ.app (cokernel (Injective.ι Y)) ≫ qG)).comp
            hGY.extClass (zero_add 1) = 0 := by
  obtain ⟨t, r, ht, hr, d, hd, _⟩ :=
    exists_native_chosen_under_natTrans_primitive F G τ Y vF qF vG qG hvF hqF hvG hqG
  refine ⟨t, r, ht, hr, ?_⟩
  intro hGY
  have hc := congrArg (fun a : Ext (Injective.under (G.obj Y)) (G.obj Y) 1 =>
    (Ext.mk₀ d).comp a (zero_add 1)) hGY.comp_extClass
  simpa only [Ext.mk₀_comp_mk₀_assoc, ← hd.2, Ext.comp_zero] using hc

end CategoryTheory.ShortComplex.ShortExact
