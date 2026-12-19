/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ChosenUnderCoefficientBoundary

/-!
# A native primitive for chosen-under coefficient naturality

A noninvertible coefficient transformation and actual chosen-under middle maps
need not make a strictly commuting quotient square. Native target injectivity
constructs a lift of its object component. The discrepancy of the resulting
middle square descends through the mapped original cokernel, and its quotient
square discrepancy is exactly that primitive followed by the target projection.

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

/-- **A noninvertible coefficient transformation has an earned chosen-under square primitive.**
Fix abelian $C,D$ with independent category and Ext worlds, enough injectives,
exact additive $F,G:C\to D$, arbitrary $\tau:F\to G$, and original $Y:C$.
For native $i_Z:Z\to I_Z$, $Q_Z=\operatorname{coker}(i_Z)$ and projections
$\pi_Z$, take actual coefficient comparisons $(v_F,q_F)$ and $(v_G,q_G)$
satisfying their original embedding and projection equations.
There are actual $t:I_{FY}\to I_{GY}$, $r:Q_{FY}\to Q_{GY}$ and a unique
$d:F(Q_Y)\to I_{GY}$ such that
$i_{FY};t=\tau_Y;i_{GY}$, $\pi_{FY};r=t;\pi_{GY}$,
$F(\pi_Y);d=v_F;t-\tau_{I_Y};v_G$ and
$q_F;r-\tau_{Q_Y};q_G=d;\pi_{GY}$.
The actual native injective $I_{GY}$ earns $t$, native cokernels earn $r,d$,
and cancellation by the original mapped epimorphic projection proves uniqueness.
No invertibility of $\tau$, strict choice equality, mapped injectivity, fullness
or expected naturality square is a premise.

Source: derived here. -/
lemma exists_native_chosen_under_natTrans_primitive (τ : F ⟶ G) (Y : C)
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
        ∃! d : F.obj (cokernel (Injective.ι Y)) ⟶ Injective.under (G.obj Y),
          F.map (cokernel.π (Injective.ι Y)) ≫ d =
            vF ≫ t - τ.app (Injective.under Y) ≫ vG ∧
          qF ≫ r - τ.app (cokernel (Injective.ι Y)) ≫ qG =
            d ≫ cokernel.π (Injective.ι (G.obj Y)) := by
  let t : Injective.under (F.obj Y) ⟶ Injective.under (G.obj Y) :=
    Injective.factorThru (τ.app Y ≫ Injective.ι (G.obj Y)) (Injective.ι (F.obj Y))
  have ht : Injective.ι (F.obj Y) ≫ t = τ.app Y ≫ Injective.ι (G.obj Y) :=
    Injective.comp_factorThru _ _
  let r := cokernel.map (Injective.ι (F.obj Y)) (Injective.ι (G.obj Y)) (τ.app Y) t ht
  have hr : cokernel.π (Injective.ι (F.obj Y)) ≫ r =
      t ≫ cokernel.π (Injective.ι (G.obj Y)) := cokernel.π_desc _ _ _
  have hY : (ShortComplex.cokernelSequence (Injective.ι Y)).ShortExact :=
    ShortExact.mk' (ShortComplex.cokernelSequence_exact _) (by infer_instance) (by infer_instance)
  let hF := hY.map_of_exact F
  haveI : Epi (F.map (cokernel.π (Injective.ι Y))) := hF.epi_g
  have hz : F.map (Injective.ι Y) ≫
      (vF ≫ t - τ.app (Injective.under Y) ≫ vG) = 0 := by
    calc
      F.map (Injective.ι Y) ≫ (vF ≫ t - τ.app (Injective.under Y) ≫ vG) =
          (F.map (Injective.ι Y) ≫ vF) ≫ t -
            (F.map (Injective.ι Y) ≫ τ.app (Injective.under Y)) ≫ vG := by
        simp only [comp_sub, Category.assoc]
      _ = (τ.app Y ≫ Injective.ι (G.obj Y)) -
          (τ.app Y ≫ G.map (Injective.ι Y)) ≫ vG := by
        rw [hvF, ht, τ.naturality (Injective.ι Y)]
      _ = 0 := by rw [Category.assoc, hvG, sub_self]
  let d := hF.exact.desc (vF ≫ t - τ.app (Injective.under Y) ≫ vG) hz
  have hd : F.map (cokernel.π (Injective.ι Y)) ≫ d =
      vF ≫ t - τ.app (Injective.under Y) ≫ vG := hF.exact.g_desc _ _
  have hq : qF ≫ r - τ.app (cokernel (Injective.ι Y)) ≫ qG =
      d ≫ cokernel.π (Injective.ι (G.obj Y)) := by
    apply (cancel_epi (F.map (cokernel.π (Injective.ι Y)))).1
    calc
      F.map (cokernel.π (Injective.ι Y)) ≫
          (qF ≫ r - τ.app (cokernel (Injective.ι Y)) ≫ qG) =
          (F.map (cokernel.π (Injective.ι Y)) ≫ qF) ≫ r -
            (F.map (cokernel.π (Injective.ι Y)) ≫
              τ.app (cokernel (Injective.ι Y))) ≫ qG := by
        simp only [comp_sub, Category.assoc]
      _ = (vF ≫ cokernel.π (Injective.ι (F.obj Y))) ≫ r -
          (τ.app (Injective.under Y) ≫ G.map (cokernel.π (Injective.ι Y))) ≫ qG := by
        rw [hqF, τ.naturality (cokernel.π (Injective.ι Y))]
      _ = (vF ≫ t - τ.app (Injective.under Y) ≫ vG) ≫
          cokernel.π (Injective.ι (G.obj Y)) := by
        simp only [Category.assoc, hr, hqG, sub_comp]
      _ = F.map (cokernel.π (Injective.ι Y)) ≫
          (d ≫ cokernel.π (Injective.ι (G.obj Y))) := by
        rw [← hd, Category.assoc]
  refine ⟨t, r, ht, hr, d, ⟨hd, hq⟩, ?_⟩
  intro d' hd'
  apply (cancel_epi (F.map (cokernel.π (Injective.ι Y)))).1
  exact hd'.1.trans hd.symm

end CategoryTheory.ShortComplex.ShortExact
