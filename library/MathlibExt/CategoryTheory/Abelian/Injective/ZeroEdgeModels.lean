/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.NativeRightDerivedModels

/-!
# **Degree-zero edges of injective models**

The unit $F\to R^0F$ gives the natural edge $F\to H^0(FP)$, represented by
the chosen augmentation-to-cycles and cycles-to-homology maps. Family
comparisons preserve this edge. At an injective object $X$, the edge is
an isomorphism and $H^{n+1}(FP_X)=0$ for every $n\in\mathbb N$.

The functor $s$ is the degree-zero complex, and $\iota_X:s(X)\to P_X$ is the augmentation. For
$f:X\to Y$, $m_P(f):P_X\to P_Y$ denotes its chosen descent. Put $\mathcal M_P(X)=[P_X]$ and
$\mathcal H_{P,F}^n(X)=H^n(FP_X)$. The raw identity-base comparison is $b_{P,Q,X}$; its homotopy and
mapped-cohomology comparisons are $\theta_{P,Q}$ and $\theta_{P,Q,F}^n$. The maps $c_{P,F}^n$ and
$c_{P,F}^{\mathrm h}$ denote ordinary right-derived and homotopy computation charts. Coefficient
transformations are $\tau:F\to G$ and $\sigma:G\to H$.

In degree zero, $\ell_X:FX\to Z^0(FP_X)$ is the mapped augmentation-to-cycles map and
$\pi_X:Z^0(FP_X)\to H^0(FP_X)$ is the cycles-to-homology projection.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (P Q : ∀ X : C, InjectiveResolution X)
variable (F : C ⥤ D) [F.Additive]

/-- **Unit models.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $F:C\to D$
additive.

$\eta_{P,F}:F\to H^0(FP)$.

Source: derived here. -/
def unitModels : F ⟶ cohomologyModels P F 0 :=
  F.toRightDerivedZero ≫ (nativeDerivedIso P F 0).hom

/-- **Unit models app.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $F:C\to D$
additive.

$\eta_{P,F,X}=\pi_X\ell_X$.

Source: derived here. -/
theorem unitModels_app (X : C) :
    (unitModels P F).app X = (P X).toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P X).cocomplex)).hom := by
  change F.toRightDerivedZero.app X ≫ ((P X).isoRightDerivedObj F 0).hom = _
  rw [InjectiveResolution.toRightDerivedZero_eq (P X) F, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Unit models naturality.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $F:C\to D$
additive.

$\eta_Y F(f)=H^0(Fm_P(f))\eta_X$.

Source: derived here. -/
@[reassoc]
theorem unitModels_naturality {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ (unitModels P F).app Y =
      (unitModels P F).app X ≫ (cohomologyModels P F 0).map f :=
  (unitModels P F).naturality f

/-- **Unit models comparison.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $F:C\to D$
additive.

$\theta_{P,Q,F}^0\eta_{P,F}=\eta_{Q,F}$.

Source: derived here. -/
theorem unitModels_comparison :
    unitModels P F ≫ (cohomologyComparison P Q F 0).hom = unitModels Q F := by
  change (F.toRightDerivedZero ≫ (nativeDerivedIso P F 0).hom) ≫
      (cohomologyComparison P Q F 0).hom =
    F.toRightDerivedZero ≫ (nativeDerivedIso Q F 0).hom
  rw [Category.assoc, nativeDerivedIso_comparison]

/-- **Augmentation edge comparison.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $F:C\to D$
additive.

$\theta_{P,Q,F,X}^0\pi_P\ell_P=\pi_Q\ell_Q$.

Source: derived here. -/
@[reassoc]
theorem augmentationEdge_comparison (X : C) :
    ((P X).toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P X).cocomplex)).hom) ≫
        (cohomologyComparison P Q F 0).hom.app X =
    (Q X).toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (Q X).cocomplex)).hom := by
  rw [← unitModels_app, ← unitModels_app]
  exact congrArg (fun τ => τ.app X) (unitModels_comparison P Q F)

/-- **Unit models app is iso.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $F:C\to D$
additive. Assume $X$ is injective; for positive degrees take $n\in\mathbb N$.

$X\text{ injective}\Longrightarrow\eta_{P,F,X}\text{ is invertible}$.

Source: derived here. -/
instance unitModels_app_isIso (X : C) [Injective X] : IsIso ((unitModels P F).app X) := by
  change IsIso (F.toRightDerivedZero.app X ≫ (nativeDerivedIso P F 0).hom.app X)
  infer_instance

/-- **Injective point iso.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $F:C\to D$
additive. Assume $X$ is injective; for positive degrees take $n\in\mathbb N$.

$FX\cong H^0(FP_X)$.

Source: derived here. -/
def injectivePointIso (X : C) [Injective X] :
    F.obj X ≅ (cohomologyModels P F 0).obj X :=
  asIso ((unitModels P F).app X)

@[simp]
theorem injectivePointIso_hom (X : C) [Injective X] :
    (injectivePointIso P F X).hom = (unitModels P F).app X := rfl

/-- **Cohomology models is zero injective succ.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $F:C\to D$
additive. Assume $X$ is injective; for positive degrees take $n\in\mathbb N$.

$X\text{ injective}\Longrightarrow H^{n+1}(FP_X)=0$.

Source: derived here. -/
theorem cohomologyModels_isZero_injective_succ (n : ℕ) (X : C) [Injective X] :
    IsZero ((cohomologyModels P F (n + 1)).obj X) :=
  (F.isZero_rightDerived_obj_injective_succ n X).of_iso
    ((nativeDerivedIso P F (n + 1)).app X).symm

/-- **Injective point iso naturality.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $F:C\to D$
additive. Assume both $X$ and $Y$ are injective and let $f:X\to Y$.

$\eta_Y F(f)=H^0(Fm_P(f))\eta_X$.

Source: derived here. -/
@[reassoc]
theorem injectivePointIso_naturality {X Y : C} [Injective X] [Injective Y] (f : X ⟶ Y) :
    F.map f ≫ (injectivePointIso P F Y).hom =
      (injectivePointIso P F X).hom ≫ (cohomologyModels P F 0).map f :=
  unitModels_naturality P F f

end CategoryTheory.InjectiveResolution.Selected
