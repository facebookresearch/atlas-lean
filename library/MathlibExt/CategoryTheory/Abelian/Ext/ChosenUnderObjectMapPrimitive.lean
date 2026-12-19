/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ChosenUnderCoefficientBoundary

/-!
# Original-object naturality primitives for native chosen-under coefficient comparisons

An actual original object map lifts to native chosen injectives, as does its
coefficient image. The square of those lifts with the earned coefficient middle
maps may differ. Its difference descends through the mapped original cokernel;
the quotient-square discrepancy is exactly that primitive followed by the target
projection. All original and mapped lifts are constructed from native injectivity.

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

/-- **An original object map has an earned chosen-under coefficient-square primitive.**
Fix abelian $C,D$ with independent category and Ext worlds, enough injectives,
exact additive $F:C\to D$, and actual original $f:Y\to Z$.
Write $i_A:A\to I_A$ for native `Injective.ι`, $Q_A=\operatorname{coker}(i_A)$
and $\pi_A:I_A\to Q_A$. Take actual coefficient comparisons
$(v_Y,q_Y)$, $(v_Z,q_Z)$ satisfying their embedding and projection equations.
There are actual native lifts $t:I_Y\to I_Z$, $k:Q_Y\to Q_Z$,
$t_F:I_{FY}\to I_{FZ}$, $k_F:Q_{FY}\to Q_{FZ}$ with
$i_Y;t=f;i_Z$, $\pi_Y;k=t;\pi_Z$,
$i_{FY};t_F=F(f);i_{FZ}$ and $\pi_{FY};k_F=t_F;\pi_{FZ}$.
There is a unique $d:F(Q_Y)\to I_{FZ}$ such that
$F(\pi_Y);d=F(t);v_Z-v_Y;t_F$ and
$F(k);q_Z-q_Y;k_F=d;\pi_{FZ}$.
Both native injective lifts and both native quotient maps are earned; cokernel
descent and epimorphic projection cancellation prove the discrepancy and
uniqueness. No supplied lift, strict choice square or mapped injectivity is assumed.

Source: derived here. -/
lemma exists_native_chosen_under_object_map_primitive {Y Z : C} (f : Y ⟶ Z)
    (vY : F.obj (Injective.under Y) ⟶ Injective.under (F.obj Y))
    (qY : F.obj (cokernel (Injective.ι Y)) ⟶ cokernel (Injective.ι (F.obj Y)))
    (vZ : F.obj (Injective.under Z) ⟶ Injective.under (F.obj Z))
    (qZ : F.obj (cokernel (Injective.ι Z)) ⟶ cokernel (Injective.ι (F.obj Z)))
    (hvY : F.map (Injective.ι Y) ≫ vY = Injective.ι (F.obj Y))
    (hqY : F.map (cokernel.π (Injective.ι Y)) ≫ qY =
      vY ≫ cokernel.π (Injective.ι (F.obj Y)))
    (hvZ : F.map (Injective.ι Z) ≫ vZ = Injective.ι (F.obj Z))
    (hqZ : F.map (cokernel.π (Injective.ι Z)) ≫ qZ =
      vZ ≫ cokernel.π (Injective.ι (F.obj Z))) :
    ∃ t : Injective.under Y ⟶ Injective.under Z,
      ∃ k : cokernel (Injective.ι Y) ⟶ cokernel (Injective.ι Z),
        ∃ tF : Injective.under (F.obj Y) ⟶ Injective.under (F.obj Z),
          ∃ kF : cokernel (Injective.ι (F.obj Y)) ⟶ cokernel (Injective.ι (F.obj Z)),
            Injective.ι Y ≫ t = f ≫ Injective.ι Z ∧
            cokernel.π (Injective.ι Y) ≫ k = t ≫ cokernel.π (Injective.ι Z) ∧
            Injective.ι (F.obj Y) ≫ tF = F.map f ≫ Injective.ι (F.obj Z) ∧
            cokernel.π (Injective.ι (F.obj Y)) ≫ kF =
              tF ≫ cokernel.π (Injective.ι (F.obj Z)) ∧
            ∃! d : F.obj (cokernel (Injective.ι Y)) ⟶ Injective.under (F.obj Z),
              F.map (cokernel.π (Injective.ι Y)) ≫ d = F.map t ≫ vZ - vY ≫ tF ∧
              F.map k ≫ qZ - qY ≫ kF = d ≫ cokernel.π (Injective.ι (F.obj Z)) := by
  let t := Injective.factorThru (f ≫ Injective.ι Z) (Injective.ι Y)
  have ht : Injective.ι Y ≫ t = f ≫ Injective.ι Z := Injective.comp_factorThru _ _
  let k := cokernel.map (Injective.ι Y) (Injective.ι Z) f t ht
  have hk : cokernel.π (Injective.ι Y) ≫ k = t ≫ cokernel.π (Injective.ι Z) :=
    cokernel.π_desc _ _ _
  let tF := Injective.factorThru (F.map f ≫ Injective.ι (F.obj Z)) (Injective.ι (F.obj Y))
  have htF : Injective.ι (F.obj Y) ≫ tF = F.map f ≫ Injective.ι (F.obj Z) :=
    Injective.comp_factorThru _ _
  let kF := cokernel.map (Injective.ι (F.obj Y)) (Injective.ι (F.obj Z)) (F.map f) tF htF
  have hkF : cokernel.π (Injective.ι (F.obj Y)) ≫ kF =
      tF ≫ cokernel.π (Injective.ι (F.obj Z)) := cokernel.π_desc _ _ _
  have hY : (ShortComplex.cokernelSequence (Injective.ι Y)).ShortExact :=
    ShortExact.mk' (ShortComplex.cokernelSequence_exact _) (by infer_instance) (by infer_instance)
  let hF := hY.map_of_exact F
  haveI : Epi (F.map (cokernel.π (Injective.ι Y))) := hF.epi_g
  have hz : F.map (Injective.ι Y) ≫ (F.map t ≫ vZ - vY ≫ tF) = 0 := by
    calc
      F.map (Injective.ι Y) ≫ (F.map t ≫ vZ - vY ≫ tF) =
          F.map (Injective.ι Y ≫ t) ≫ vZ -
            (F.map (Injective.ι Y) ≫ vY) ≫ tF := by
        simp only [comp_sub, Functor.map_comp, Category.assoc]
      _ = (F.map f ≫ F.map (Injective.ι Z)) ≫ vZ - Injective.ι (F.obj Y) ≫ tF := by
        rw [ht, F.map_comp, hvY]
      _ = 0 := by rw [Category.assoc, hvZ, htF, sub_self]
  let d := hF.exact.desc (F.map t ≫ vZ - vY ≫ tF) hz
  have hd : F.map (cokernel.π (Injective.ι Y)) ≫ d = F.map t ≫ vZ - vY ≫ tF :=
    hF.exact.g_desc _ _
  have hq : F.map k ≫ qZ - qY ≫ kF = d ≫ cokernel.π (Injective.ι (F.obj Z)) := by
    apply (cancel_epi (F.map (cokernel.π (Injective.ι Y)))).1
    calc
      F.map (cokernel.π (Injective.ι Y)) ≫ (F.map k ≫ qZ - qY ≫ kF) =
          F.map (cokernel.π (Injective.ι Y) ≫ k) ≫ qZ -
            (F.map (cokernel.π (Injective.ι Y)) ≫ qY) ≫ kF := by
        simp only [comp_sub, Functor.map_comp, Category.assoc]
      _ = (F.map t ≫ F.map (cokernel.π (Injective.ι Z))) ≫ qZ -
          (vY ≫ cokernel.π (Injective.ι (F.obj Y))) ≫ kF := by
        rw [hk, F.map_comp, hqY]
      _ = (F.map t ≫ vZ - vY ≫ tF) ≫ cokernel.π (Injective.ι (F.obj Z)) := by
        simp only [Category.assoc, hqZ, hkF, sub_comp]
      _ = F.map (cokernel.π (Injective.ι Y)) ≫
          (d ≫ cokernel.π (Injective.ι (F.obj Z))) := by rw [← hd, Category.assoc]
  refine ⟨t, k, tF, kF, ht, hk, htF, hkF, d, ⟨hd, hq⟩, ?_⟩
  intro d' hd'
  apply (cancel_epi (F.map (cokernel.π (Injective.ι Y)))).1
  exact hd'.1.trans hd.symm

end CategoryTheory.ShortComplex.ShortExact
