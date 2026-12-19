/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.ComparisonAlongResolution
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition

/-!
# The native derived comparison in two actual resolution models

Let $C_i,D_i$ have independent object and morphism universes, let
$L_1:C_1\to D_1$ and $L_2:C_2\to D_2$ localize $W_1,W_2$, and retain
$L_3:C_3\to D_3$ and $e:F_{23}F_{12}\cong F_{13}$. Write
$T_{ij}=L_jF_{ij}$ and $R_{ij}$ for their native total right derived functors.
The native units determine $\kappa:R_{13}\to R_{23}R_{12}$.

For original replacement maps $u:K\to I$ in $W_1$ and
$v:F_{12}(I)\to J$ in $W_2$, use the existing forward comparison maps
$c_{13}(u),c_{12}(u),c_{23}(v)$. The original model map is
$m_v=L_3(F_{23}(v)\circ e_I^{-1})$. It satisfies
$$
\kappa_{L_1K}\circ c_{13}(u)
 =R_{23}(c_{12}(u))\circ c_{23}(v)\circ m_v.
$$
This equation needs the actual replacement maps, not assumed comparison
isomorphisms. The original unit gives its augmentation equation as well.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃

namespace CategoryTheory.Functor

private theorem resolution_comparison_unit_fac {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    (T : C ⥤ E) (L : C ⥤ D) (W : MorphismProperty C)
    [T.HasRightDerivedFunctor W] [L.IsLocalization W]
    {K I : C} (u : K ⟶ I) (hu : W u) :
    T.map u ≫ totalRightDerivedResolutionComparison T L W u hu =
      (T.totalRightDerivedUnit L W).app K := by
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  change T.map u ≫ ((T.totalRightDerivedUnit L W).app I ≫
    (T.totalRightDerived L W).map (inv (L.map u))) = _
  rw [← Category.assoc, (T.totalRightDerivedUnit L W).naturality u,
    Category.assoc, ← (T.totalRightDerived L W).map_comp, IsIso.hom_inv_id,
    (T.totalRightDerived L W).map_id, Category.comp_id]

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {D₁ : Type w₁} [Category.{z₁} D₁]
  {D₂ : Type w₂} [Category.{z₂} D₂] {D₃ : Type w₃} [Category.{z₃} D₃]
  {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃} {F₁₃ : C₁ ⥤ C₃}
  (L₃ : C₃ ⥤ D₃) (e : F₁₂ ⋙ F₂₃ ≅ F₁₃)

/-- **The original two-stage replacement has its actual composition-model map.**
For $v:F_{12}(I)\to J$, the map $m_v:T_{13}(I)\to T_{23}(J)$ is
$L_3(F_{23}(v)\circ e_I^{-1})$. It retains the original identification,
second replacement and target reader. No isomorphism of this map is assumed.

Source: derived here. -/
def totalRightDerivedCompositionModelMap {I : C₁} {J : C₂}
    (v : F₁₂.obj I ⟶ J) : L₃.obj (F₁₃.obj I) ⟶ L₃.obj (F₂₃.obj J) :=
  L₃.map (e.inv.app I ≫ F₂₃.map v)

/-- **Actual replacement squares give naturality of the original composition model.**
For $g:I\to I'$ and $h:J\to J'$ with $h\circ v=v'\circ F_{12}(g)$,
$$
L_3F_{23}(h)\circ m_v=m_{v'}\circ L_3F_{13}(g).
$$
The equation uses the original source square and naturality of $e^{-1}$;
it imposes no weak-equivalence or invertibility condition on $g,h$.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_naturality
    {I I' : C₁} {J J' : C₂} (v : F₁₂.obj I ⟶ J) (v' : F₁₂.obj I' ⟶ J')
    (g : I ⟶ I') (h : J ⟶ J') (hs : v ≫ h = F₁₂.map g ≫ v') :
    totalRightDerivedCompositionModelMap L₃ e v ≫ L₃.map (F₂₃.map h) =
      L₃.map (F₁₃.map g) ≫ totalRightDerivedCompositionModelMap L₃ e v' := by
  dsimp only [totalRightDerivedCompositionModelMap]
  rw [← L₃.map_comp, ← L₃.map_comp]
  apply congrArg L₃.map
  calc
    _ = e.inv.app I ≫ F₂₃.map (v ≫ h) := by
      rw [F₂₃.map_comp, Category.assoc]
    _ = e.inv.app I ≫ F₂₃.map (F₁₂.map g ≫ v') := congrArg (fun f => e.inv.app I ≫
      F₂₃.map f) hs
    _ = (e.inv.app I ≫ F₂₃.map (F₁₂.map g)) ≫ F₂₃.map v' := by
      rw [F₂₃.map_comp, ← Category.assoc]
    _ = (F₁₃.map g ≫ e.inv.app I') ≫ F₂₃.map v' :=
      congrArg (fun f => f ≫ F₂₃.map v') (e.inv.naturality g).symm
    _ = _ := Category.assoc _ _ _

variable (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  [(F₁₂ ⋙ L₂).HasRightDerivedFunctor W₁]
  [(F₁₃ ⋙ L₃).HasRightDerivedFunctor W₁]
  [(F₂₃ ⋙ L₃).HasRightDerivedFunctor W₂]

/-- **The actual native derived comparison is read by the two original replacement maps.**
Let $u:K\to I$ belong to $W_1$ and $v:F_{12}(I)\to J$ belong to $W_2$.
For the existing forward resolution comparisons and native comparison,
$$
\kappa_{L_1K}\circ c_{13}(u)
 =R_{23}(c_{12}(u))\circ c_{23}(v)\circ m_v.
$$
Only the native total right derived functors, original units and specified
weak-equivalence replacements are used. Adaptedness or comparison invertibility
is not required for this equation.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_comparison
    {K I : C₁} {J : C₂} (u : K ⟶ I) (hu : W₁ u)
    (v : F₁₂.obj I ⟶ J) (hv : W₂ v) :
    totalRightDerivedResolutionComparison (F₁₃ ⋙ L₃) L₁ W₁ u hu ≫
        (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
          ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
          ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
          ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)).app (L₁.obj K) =
      totalRightDerivedCompositionModelMap L₃ e v ≫
        totalRightDerivedResolutionComparison (F₂₃ ⋙ L₃) L₂ W₂ v hv ≫
          ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂).map
            (totalRightDerivedResolutionComparison (F₁₂ ⋙ L₂) L₁ W₁ u hu) := by
  let R₁₂ := (F₁₂ ⋙ L₂).totalRightDerived L₁ W₁
  let R₂₃ := (F₂₃ ⋙ L₃).totalRightDerived L₂ W₂
  let R₁₃ := (F₁₃ ⋙ L₃).totalRightDerived L₁ W₁
  let a₁₂ := (F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁
  let a₂₃ := (F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂
  let a₁₃ := (F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁
  let κ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃
  letI : IsIso (L₁.map u) := Localization.inverts L₁ W₁ u hu
  let c₁₂ := totalRightDerivedResolutionComparison (F₁₂ ⋙ L₂) L₁ W₁ u hu
  let c₂₃ := totalRightDerivedResolutionComparison (F₂₃ ⋙ L₃) L₂ W₂ v hv
  change (a₁₃.app I ≫ R₁₃.map (inv (L₁.map u))) ≫ κ.app (L₁.obj K) =
    totalRightDerivedCompositionModelMap L₃ e v ≫ c₂₃ ≫ R₂₃.map c₁₂
  calc
    _ = a₁₃.app I ≫ (R₁₃.map (inv (L₁.map u)) ≫ κ.app (L₁.obj K)) :=
      Category.assoc _ _ _
    _ = a₁₃.app I ≫ (κ.app (L₁.obj I) ≫ (R₁₂ ⋙ R₂₃).map (inv (L₁.map u))) :=
      congrArg (fun f => a₁₃.app I ≫ f) (κ.naturality (inv (L₁.map u)))
    _ = L₃.map (e.inv.app I) ≫ a₂₃.app (F₁₂.obj I) ≫ R₂₃.map (a₁₂.app I) ≫
        (R₁₂ ⋙ R₂₃).map (inv (L₁.map u)) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (R₁₂ ⋙ R₂₃).map (inv (L₁.map u)))
        (comp_natTransOfIsRightDerivedFunctorComp_app e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃ I)
    _ = L₃.map (e.inv.app I) ≫ a₂₃.app (F₁₂.obj I) ≫ R₂₃.map c₁₂ := by
      change L₃.map (e.inv.app I) ≫ a₂₃.app (F₁₂.obj I) ≫ R₂₃.map (a₁₂.app I) ≫
          R₂₃.map (R₁₂.map (inv (L₁.map u))) =
        L₃.map (e.inv.app I) ≫ a₂₃.app (F₁₂.obj I) ≫
          R₂₃.map (a₁₂.app I ≫ R₁₂.map (inv (L₁.map u)))
      rw [R₂₃.map_comp]
    _ = L₃.map (e.inv.app I) ≫ (F₂₃ ⋙ L₃).map v ≫ c₂₃ ≫ R₂₃.map c₁₂ := by
      simpa only [Category.assoc] using congrArg
        (fun f => L₃.map (e.inv.app I) ≫ f ≫ R₂₃.map c₁₂)
        (resolution_comparison_unit_fac (F₂₃ ⋙ L₃) L₂ W₂ v hv).symm
    _ = _ := by
      simp only [totalRightDerivedCompositionModelMap, L₃.map_comp, Category.assoc]

/-- **The original augmentation has the same native three-functor reader.**
For $u,v$ above, the model path preceded by $T_{13}(u)$ is
$$
R_{23}(c_{12}(u))\circ c_{23}(v)\circ m_v\circ T_{13}(u)
 =R_{23}((a_{12})_K)\circ(a_{23})_{F_{12}K}\circ L_3(e_K^{-1}).
$$
The original source object and its augmentation are retained. This derives
the reader from the existing forward comparison and native unit characteristic.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_augmentation
    {K I : C₁} {J : C₂} (u : K ⟶ I) (hu : W₁ u)
    (v : F₁₂.obj I ⟶ J) (hv : W₂ v) :
    (F₁₃ ⋙ L₃).map u ≫ totalRightDerivedCompositionModelMap L₃ e v ≫
        totalRightDerivedResolutionComparison (F₂₃ ⋙ L₃) L₂ W₂ v hv ≫
          ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂).map
            (totalRightDerivedResolutionComparison (F₁₂ ⋙ L₂) L₁ W₁ u hu) =
      L₃.map (e.inv.app K) ≫ ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂).app (F₁₂.obj K) ≫
        ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂).map
          (((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁).app K) := by
  let κ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
    ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
    ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
    ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)
  calc
    _ = (F₁₃ ⋙ L₃).map u ≫
        (totalRightDerivedResolutionComparison (F₁₃ ⋙ L₃) L₁ W₁ u hu ≫ κ.app (L₁.obj K)) :=
      congrArg (fun f => (F₁₃ ⋙ L₃).map u ≫ f)
        (totalRightDerivedCompositionModelMap_comparison L₃ e L₁ L₂ W₁ W₂ u hu v hv).symm
    _ = ((F₁₃ ⋙ L₃).map u ≫
        totalRightDerivedResolutionComparison (F₁₃ ⋙ L₃) L₁ W₁ u hu) ≫ κ.app (L₁.obj K) :=
      (Category.assoc _ _ _).symm
    _ = ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁).app K ≫ κ.app (L₁.obj K) :=
      congrArg (fun f => f ≫ κ.app (L₁.obj K))
        (resolution_comparison_unit_fac (F₁₃ ⋙ L₃) L₁ W₁ u hu)
    _ = _ := comp_natTransOfIsRightDerivedFunctorComp_app e L₁ L₂ L₃ W₁
      ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
      ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
      ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁) K

end CategoryTheory.Functor
