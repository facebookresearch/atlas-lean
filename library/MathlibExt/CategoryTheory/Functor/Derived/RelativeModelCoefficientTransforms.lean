/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeCombinedResolutionModels
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoiceCoefficientNaturality

/-!
# Actual coefficient transformations in the relative forward models

For $\theta:T'_0\to T'_1$, the original map $\theta_J$ commutes with
the actual relative target comparisons $d^0_{u,v},d^1_{u,v}$ and the native
derived transformation at $B(LK)$. This uses the combined target weak replacement,
the published original comparison-coefficient equation, and native naturality.

The original model coefficient $T'_0(v)\circ\mu_I$ transforms to
$\theta_J\circ T'_0(v)\circ\mu_I$ before any desired-map outcome is claimed.
These equations are the characteristics used to construct exact coefficient
row models. All category object and morphism universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'} [W'.IsStableUnderComposition]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T'₀ T'₁ : C' ⥤ E') [T'₀.HasRightDerivedFunctor W'] [T'₁.HasRightDerivedFunctor W']
  (θ : T'₀ ⟶ T'₁)

/-- **The original target coefficient map commutes with the actual relative forward models.**
For $u\in W$ and $v\in W'$,
$d^1_{u,v}\circ\theta_J=(R\theta)_{B(LK)}\circ d^0_{u,v}$.
The literal combined replacement $v\circ\Gamma(u)$ and the inverse localization
square identify the two original comparison-coefficient equations.

Source: derived here. -/
theorem relativeTargetResolutionComparison_coefficient_naturality
    {K I : C} {J : C'} (u : K ⟶ I) (hu : W u)
    (v : Γ.functor.obj I ⟶ J) (hv : W' v) :
    θ.app J ≫ relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T'₁) u hu v hv =
      relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
        (B := B) (ω := ω) (T' := T'₀) u hu v hv ≫
          (rightDerivedNatTrans (T'₀.totalRightDerived L' W') (T'₁.totalRightDerived L' W')
            (T'₀.totalRightDerivedUnit L' W') (T'₁.totalRightDerivedUnit L' W') W' θ).app
              (B.obj (L.obj K)) := by
  let R₀ := T'₀.totalRightDerived L' W'
  let R₁ := T'₁.totalRightDerived L' W'
  let ρ := rightDerivedNatTrans R₀ R₁ (T'₀.totalRightDerivedUnit L' W')
    (T'₁.totalRightDerivedUnit L' W') W' θ
  let w := Γ.functor.map u ≫ v
  let hw : W' w := W'.comp_mem _ _ (Γ.map u hu) hv
  let c₀ := totalRightDerivedResolutionComparison T'₀ L' W' w hw
  let c₁ := totalRightDerivedResolutionComparison T'₁ L' W' w hw
  have hc : θ.app J ≫ c₁ = c₀ ≫ ρ.app (L'.obj (Γ.functor.obj K)) :=
    totalRightDerivedResolutionComparison_coefficient_naturality T'₀ T'₁ L' θ w hw
  rw [relativeTargetResolutionComparison_eq_combined Γ L L' B ω T'₀ u hu v hv,
    relativeTargetResolutionComparison_eq_combined Γ L L' B ω T'₁ u hu v hv]
  change θ.app J ≫ (c₁ ≫ R₁.map (ω.inv.app K)) =
    (c₀ ≫ R₀.map (ω.inv.app K)) ≫ ρ.app (B.obj (L.obj K))
  calc
    _ = c₀ ≫ (ρ.app (L'.obj (Γ.functor.obj K)) ≫ R₁.map (ω.inv.app K)) := by
      simpa only [Category.assoc] using congrArg (fun m => m ≫ R₁.map (ω.inv.app K)) hc
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun m => c₀ ≫ m)
        (ρ.naturality (ω.inv.app K)).symm

variable {T : C ⥤ E} (H : E ⥤ E') (μ : T ⋙ H ⟶ Γ.functor ⋙ T'₀)

/-- **The transformed original model coefficient uses the actual target component.**
At $v:\Gamma I\to J$, the coefficient for $\theta\Gamma\circ\mu$ is
$\theta_J\circ T'_0(v)\circ\mu_I$. Native naturality of $\theta$ proves this
before a derived transport or invertibility criterion is applied.

Source: derived here. -/
theorem relativeOriginalModelCoefficient_transform {I : C} {J : C'}
    (v : Γ.functor.obj I ⟶ J) :
    (μ ≫ whiskerLeft Γ.functor θ).app I ≫ T'₁.map v =
      (μ.app I ≫ T'₀.map v) ≫ θ.app J := by
  simpa only [NatTrans.comp_app, whiskerLeft_app, Category.assoc] using
    congrArg (fun m => μ.app I ≫ m) (θ.naturality v).symm

end CategoryTheory.Functor
