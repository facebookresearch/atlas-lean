/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalizationNaturality

/-!
# Derived coefficient defects under reflection

For $α:F\to G$, put $a_n=L\mathrm R^nα$, $b_n=L\mathrm R^n(RLα)$.
Units identify their kernel and cokernel functors, with compatible inclusions
and projections. Their support, upper vanishing, and exact dimension agree.
Support means some nonzero value at an object; dimension $d$ means uniform
zero above $d$ and a nonzero value in degree $d$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Unit naturality and kernel/cokernel universal properties.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uE vE uD vD

namespace CategoryTheory.Adjunction

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : E ⥤ D} {R : D ⥤ E}
  [L.Additive] [R.Additive] [PreservesFiniteLimits L]
  [R.Full] [R.Faithful] (adj : L ⊣ R)

include adj

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  (F G : C ⥤ E) [F.Additive] [G.Additive]

/-- **Kernel comparison.** For $α:F\to G$, $n\ge0$, put
$a=L\mathrm R^nα$, $b=L\mathrm R^n(RLα)$. Units induce
$k:\ker a\cong\ker b$ as functors $C\to D$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** The kernel universal property and endpoint unit isomorphisms. -/
def rightDerivedLocalizationKernelIso (α : F ⟶ G) (n : ℕ) :
    kernel (whiskerRight (NatTrans.rightDerived α n) L) ≅
      kernel
        (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L) :=
  kernel.mapIso
    (f := whiskerRight (NatTrans.rightDerived α n) L)
    (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)
    (adj.rightDerivedLocalizationUnitIso F n)
    (adj.rightDerivedLocalizationUnitIso G n)
    (adj.rightDerivedLocalizationUnitIso_naturality F G α n).symm

/-- **Cokernel comparison.** For $α:F\to G$, $n\ge0$, put
$a=L\mathrm R^nα$, $b=L\mathrm R^n(RLα)$. Units induce
$c:\operatorname{coker}a\cong\operatorname{coker}b$ as functors $C\to D$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** The cokernel universal property and endpoint unit isomorphisms. -/
def rightDerivedLocalizationCokernelIso (α : F ⟶ G) (n : ℕ) :
    cokernel (whiskerRight (NatTrans.rightDerived α n) L) ≅
      cokernel
        (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L) :=
  cokernel.mapIso
    (f := whiskerRight (NatTrans.rightDerived α n) L)
    (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)
    (adj.rightDerivedLocalizationUnitIso F n)
    (adj.rightDerivedLocalizationUnitIso G n)
    (adj.rightDerivedLocalizationUnitIso_naturality F G α n).symm

/-- **Kernel inclusion.** For $α:F\to G$, $n\ge0$, put
$a=L\mathrm R^nα$, $b=L\mathrm R^n(RLα)$. For the comparison
$k:\ker a\cong\ker b$, inclusions $i_a,i_b$, and canonical unit
$u_F:L\mathrm R^nF\cong L\mathrm R^n(RLF)$, $i_b\circ k=u_F\circ i_a$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** The defining kernel lift. -/
@[reassoc (attr := simp)]
theorem rightDerivedLocalizationKernelIso_hom_ι (α : F ⟶ G) (n : ℕ) :
    (adj.rightDerivedLocalizationKernelIso F G α n).hom ≫
        kernel.ι
          (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L) =
      kernel.ι (whiskerRight (NatTrans.rightDerived α n) L) ≫
        (adj.rightDerivedLocalizationUnitIso F n).hom := by
  simp [rightDerivedLocalizationKernelIso, kernel.mapIso, kernel.map]

/-- **Cokernel projection.** For $α:F\to G$, $n\ge0$, put
$a=L\mathrm R^nα$, $b=L\mathrm R^n(RLα)$. For the comparison
$c:\operatorname{coker}a\cong\operatorname{coker}b$, projections $π_a,π_b$,
and unit $u_G:L\mathrm R^nG\cong L\mathrm R^n(RLG)$,
$c\circ π_a=π_b\circ u_G$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** The defining cokernel descent. -/
@[reassoc (attr := simp)]
theorem rightDerivedLocalizationCokernelIso_π_hom (α : F ⟶ G) (n : ℕ) :
    cokernel.π (whiskerRight (NatTrans.rightDerived α n) L) ≫
        (adj.rightDerivedLocalizationCokernelIso F G α n).hom =
      (adj.rightDerivedLocalizationUnitIso G n).hom ≫
        cokernel.π
          (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L) := by
  simp [rightDerivedLocalizationCokernelIso, cokernel.mapIso, cokernel.map]

/-- **Kernel support.** For $α:F\to G$, put
$K_n=\ker(L\mathrm R^nα)$, $K'_n=\ker(L\mathrm R^n(RLα))$. Then
$\{n:\exists X, K_n(X)\ne0\}=\{n:\exists X, K'_n(X)\ne0\}$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.
Indices are nonnegative integers and $X\in C$.

**Source.** Degreewise canonical kernel comparison. -/
theorem rightDerived_localization_kernel_support (α : F ⟶ G) :
    FunctorFamily.support
        (fun n => kernel (whiskerRight (NatTrans.rightDerived α n) L)) =
      FunctorFamily.support
        (fun n => kernel
          (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)) := by
  apply FunctorFamily.support_natIso
  intro n
  exact adj.rightDerivedLocalizationKernelIso F G α n

/-- **Cokernel support.** For $α:F\to G$, put
$Q_n=\operatorname{coker}(L\mathrm R^nα)$,
$Q'_n=\operatorname{coker}(L\mathrm R^n(RLα))$. Then
$\{n:\exists X, Q_n(X)\ne0\}=\{n:\exists X, Q'_n(X)\ne0\}$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.
Indices are nonnegative integers and $X\in C$.

**Source.** Degreewise canonical cokernel comparison. -/
theorem rightDerived_localization_cokernel_support (α : F ⟶ G) :
    FunctorFamily.support
        (fun n => cokernel (whiskerRight (NatTrans.rightDerived α n) L)) =
      FunctorFamily.support
        (fun n => cokernel
          (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)) := by
  apply FunctorFamily.support_natIso
  intro n
  exact adj.rightDerivedLocalizationCokernelIso F G α n

/-- **Upper kernel vanishing.** For $α:F\to G$, put
$K_n=\ker(L\mathrm R^nα)$, $K'_n=\ker(L\mathrm R^n(RLα))$.
For $d\ge0$, uniform zero $K_n(X)=0$ for all $n>d,X$ holds iff it
holds for $K'$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Kernel comparison in every degree and object. -/
theorem rightDerived_localization_kernel_vanishesAbove_iff
    (α : F ⟶ G) (d : ℕ) :
    FunctorFamily.VanishesAbove
        (fun n => kernel (whiskerRight (NatTrans.rightDerived α n) L)) d ↔
      FunctorFamily.VanishesAbove
        (fun n => kernel
          (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)) d := by
  apply FunctorFamily.vanishesAbove_natIso_iff
  intro n
  exact adj.rightDerivedLocalizationKernelIso F G α n

/-- **Upper cokernel vanishing.** For $α:F\to G$, put
$Q_n=\operatorname{coker}(L\mathrm R^nα)$,
$Q'_n=\operatorname{coker}(L\mathrm R^n(RLα))$. For $d\ge0$,
uniform zero $Q_n(X)=0$ for all $n>d,X$ holds iff it holds for $Q'$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Cokernel comparison in every degree and object. -/
theorem rightDerived_localization_cokernel_vanishesAbove_iff
    (α : F ⟶ G) (d : ℕ) :
    FunctorFamily.VanishesAbove
        (fun n => cokernel (whiskerRight (NatTrans.rightDerived α n) L)) d ↔
      FunctorFamily.VanishesAbove
        (fun n => cokernel
          (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)) d := by
  apply FunctorFamily.vanishesAbove_natIso_iff
  intro n
  exact adj.rightDerivedLocalizationCokernelIso F G α n

/-- **Exact kernel dimension.** For $α:F\to G$, put
$K_n=\ker(L\mathrm R^nα)$, $K'_n=\ker(L\mathrm R^n(RLα))$.
For $d\ge0$, uniform zero above $d$ and a nonzero $K_d(X)$ for some $X$
hold iff the corresponding conditions hold for $K'$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Degreewise kernel comparison, including the nonzero witness. -/
theorem rightDerived_localization_kernel_hasDimension_iff
    (α : F ⟶ G) (d : ℕ) :
    FunctorFamily.HasDimension
        (fun n => kernel (whiskerRight (NatTrans.rightDerived α n) L)) d ↔
      FunctorFamily.HasDimension
        (fun n => kernel
          (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)) d := by
  apply FunctorFamily.hasDimension_natIso_iff
  intro n
  exact adj.rightDerivedLocalizationKernelIso F G α n

/-- **Exact cokernel dimension.** For $α:F\to G$, put
$Q_n=\operatorname{coker}(L\mathrm R^nα)$,
$Q'_n=\operatorname{coker}(L\mathrm R^n(RLα))$. For $d\ge0$, uniform
zero above $d$ and a nonzero $Q_d(X)$ for some $X$ hold iff they hold for $Q'$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Degreewise cokernel comparison, including the nonzero witness. -/
theorem rightDerived_localization_cokernel_hasDimension_iff
    (α : F ⟶ G) (d : ℕ) :
    FunctorFamily.HasDimension
        (fun n => cokernel (whiskerRight (NatTrans.rightDerived α n) L)) d ↔
      FunctorFamily.HasDimension
        (fun n => cokernel
          (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)) d := by
  apply FunctorFamily.hasDimension_natIso_iff
  intro n
  exact adj.rightDerivedLocalizationCokernelIso F G α n

end CategoryTheory.Adjunction
