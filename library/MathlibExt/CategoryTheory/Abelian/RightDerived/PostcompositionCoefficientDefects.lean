/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension

/-!
# Defects of homology-preserving target coefficients

For $τ:U\to V$, put $a_n=\mathrm R^n(τF)$, $b_n=τ_{\mathrm R^nF}$.
Comparisons $e_U:\mathrm R^n(UF)\cong U\mathrm R^nF$,
$e_V:\mathrm R^n(VF)\cong V\mathrm R^nF$ identify their kernel and cokernel
functors, compatibly with inclusions and projections. Their support and
upper-vanishing profiles agree; exact dimension $d$ also requires a nonzero
value in degree $d$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes.

**Source.** Target-comparison naturality and defect universal properties.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive]
  (U V : D ⥤ E) [U.Additive] [V.Additive]
  [U.PreservesHomology] [V.PreservesHomology] (τ : U ⟶ V)

/-- **Target kernel comparison.** For $τ:U\to V$, $n\ge0$, put
$a=\mathrm R^n(τF)$, $b=τ_{\mathrm R^nF}$. Comparisons
$e_U:\mathrm R^n(UF)\cong U\mathrm R^nF$,
$e_V:\mathrm R^n(VF)\cong V\mathrm R^nF$ induce $k:\ker a\cong\ker b$
as functors $C\to E$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes.

**Source.** The square $e_V\circ a=b\circ e_U$ and the kernel universal property. -/
def rightDerivedPostcompositionKernelIso (n : ℕ) :
    kernel (NatTrans.rightDerived (whiskerLeft F τ) n) ≅
      kernel (whiskerLeft (F.rightDerived n) τ) :=
  kernel.mapIso
    (f := NatTrans.rightDerived (whiskerLeft F τ) n)
    (whiskerLeft (F.rightDerived n) τ)
    (F.rightDerivedCompIso U n) (F.rightDerivedCompIso V n)
    (by
      apply NatTrans.ext'
      funext X
      simpa only [NatTrans.comp_app] using
        (rightDerivedCompIso_hom_naturality_target_app F U V τ n X))

/-- **Target cokernel comparison.** For $τ:U\to V$, $n\ge0$, put
$a=\mathrm R^n(τF)$, $b=τ_{\mathrm R^nF}$. Comparisons
$e_U:\mathrm R^n(UF)\cong U\mathrm R^nF$,
$e_V:\mathrm R^n(VF)\cong V\mathrm R^nF$ induce
$c:\operatorname{coker}a\cong\operatorname{coker}b$ as functors $C\to E$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes.

**Source.** The square $e_V\circ a=b\circ e_U$ and the cokernel universal property. -/
def rightDerivedPostcompositionCokernelIso (n : ℕ) :
    cokernel (NatTrans.rightDerived (whiskerLeft F τ) n) ≅
      cokernel (whiskerLeft (F.rightDerived n) τ) :=
  cokernel.mapIso
    (f := NatTrans.rightDerived (whiskerLeft F τ) n)
    (whiskerLeft (F.rightDerived n) τ)
    (F.rightDerivedCompIso U n) (F.rightDerivedCompIso V n)
    (by
      apply NatTrans.ext'
      funext X
      simpa only [NatTrans.comp_app] using
        (rightDerivedCompIso_hom_naturality_target_app F U V τ n X))

/-- **Target kernel inclusion.** Put $a=\mathrm R^n(τF)$,
$b=τ_{\mathrm R^nF}$. For $k:\ker a\cong\ker b$, inclusions $i_a,i_b$,
and $e_U:\mathrm R^n(UF)\cong U\mathrm R^nF$, $i_b\circ k=e_U\circ i_a$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes;
$τ:U\to V$ natural and $n\ge0$.

**Source.** The defining lift through $e_U$. -/
@[reassoc (attr := simp)]
theorem rightDerivedPostcompositionKernelIso_hom_ι (n : ℕ) :
    (F.rightDerivedPostcompositionKernelIso U V τ n).hom ≫
        kernel.ι (whiskerLeft (F.rightDerived n) τ) =
      kernel.ι (NatTrans.rightDerived (whiskerLeft F τ) n) ≫
        (F.rightDerivedCompIso U n).hom := by
  simp [rightDerivedPostcompositionKernelIso, kernel.mapIso, kernel.map]

/-- **Target cokernel projection.** Put $a=\mathrm R^n(τF)$,
$b=τ_{\mathrm R^nF}$. For $c:\operatorname{coker}a\cong\operatorname{coker}b$,
projections $π_a,π_b$, and $e_V:\mathrm R^n(VF)\cong V\mathrm R^nF$,
$c\circ π_a=π_b\circ e_V$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes;
$τ:U\to V$ natural and $n\ge0$.

**Source.** The defining descent through $e_V$. -/
@[reassoc (attr := simp)]
theorem rightDerivedPostcompositionCokernelIso_π_hom (n : ℕ) :
    cokernel.π (NatTrans.rightDerived (whiskerLeft F τ) n) ≫
        (F.rightDerivedPostcompositionCokernelIso U V τ n).hom =
      (F.rightDerivedCompIso V n).hom ≫
        cokernel.π (whiskerLeft (F.rightDerived n) τ) := by
  simp [rightDerivedPostcompositionCokernelIso, cokernel.mapIso, cokernel.map]

/-- **Target kernel support.** Put $K_n=\ker\mathrm R^n(τF)$,
$K'_n=\ker(τ_{\mathrm R^nF})$. Then
$\{n:\exists X, K_n(X)\ne0\}=\{n:\exists X, K'_n(X)\ne0\}$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes;
$τ:U\to V$ natural, nonnegative indices and $X\in C$.

**Source.** Kernel comparisons in every degree. -/
theorem rightDerived_postcomposition_kernel_support :
    FunctorFamily.support
        (fun n => kernel (NatTrans.rightDerived (whiskerLeft F τ) n)) =
      FunctorFamily.support
        (fun n => kernel (whiskerLeft (F.rightDerived n) τ)) := by
  apply FunctorFamily.support_natIso
  intro n
  exact F.rightDerivedPostcompositionKernelIso U V τ n

/-- **Target cokernel support.** Put $Q_n=\operatorname{coker}\mathrm R^n(τF)$,
$Q'_n=\operatorname{coker}(τ_{\mathrm R^nF})$. Then
$\{n:\exists X, Q_n(X)\ne0\}=\{n:\exists X, Q'_n(X)\ne0\}$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes;
$τ:U\to V$ natural, nonnegative indices and $X\in C$.

**Source.** Cokernel comparisons in every degree. -/
theorem rightDerived_postcomposition_cokernel_support :
    FunctorFamily.support
        (fun n => cokernel (NatTrans.rightDerived (whiskerLeft F τ) n)) =
      FunctorFamily.support
        (fun n => cokernel (whiskerLeft (F.rightDerived n) τ)) := by
  apply FunctorFamily.support_natIso
  intro n
  exact F.rightDerivedPostcompositionCokernelIso U V τ n

/-- **Target upper kernel vanishing.** Put $K_n=\ker\mathrm R^n(τF)$,
$K'_n=\ker(τ_{\mathrm R^nF})$. For $d\ge0$, uniform zero $K_n(X)=0$ for
all $n>d,X$ holds iff it holds for $K'$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes;
$τ:U\to V$ natural.

**Source.** Degreewise kernel comparison. -/
theorem rightDerived_postcomposition_kernel_vanishesAbove_iff (d : ℕ) :
    FunctorFamily.VanishesAbove
        (fun n => kernel (NatTrans.rightDerived (whiskerLeft F τ) n)) d ↔
      FunctorFamily.VanishesAbove
        (fun n => kernel (whiskerLeft (F.rightDerived n) τ)) d := by
  apply FunctorFamily.vanishesAbove_natIso_iff
  intro n
  exact F.rightDerivedPostcompositionKernelIso U V τ n

/-- **Target upper cokernel vanishing.** Put
$Q_n=\operatorname{coker}\mathrm R^n(τF)$,
$Q'_n=\operatorname{coker}(τ_{\mathrm R^nF})$. For $d\ge0$, uniform zero
$Q_n(X)=0$ for all $n>d,X$ holds iff it holds for $Q'$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes;
$τ:U\to V$ natural.

**Source.** Degreewise cokernel comparison. -/
theorem rightDerived_postcomposition_cokernel_vanishesAbove_iff (d : ℕ) :
    FunctorFamily.VanishesAbove
        (fun n => cokernel (NatTrans.rightDerived (whiskerLeft F τ) n)) d ↔
      FunctorFamily.VanishesAbove
        (fun n => cokernel (whiskerLeft (F.rightDerived n) τ)) d := by
  apply FunctorFamily.vanishesAbove_natIso_iff
  intro n
  exact F.rightDerivedPostcompositionCokernelIso U V τ n

/-- **Target exact kernel dimension.** Put $K_n=\ker\mathrm R^n(τF)$,
$K'_n=\ker(τ_{\mathrm R^nF})$. For $d\ge0$, uniform zero above $d$ and a
nonzero $K_d(X)$ for some $X$ hold iff they hold for $K'$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes;
$τ:U\to V$ natural.

**Source.** Degreewise comparison, including the nonzero witness. -/
theorem rightDerived_postcomposition_kernel_hasDimension_iff (d : ℕ) :
    FunctorFamily.HasDimension
        (fun n => kernel (NatTrans.rightDerived (whiskerLeft F τ) n)) d ↔
      FunctorFamily.HasDimension
        (fun n => kernel (whiskerLeft (F.rightDerived n) τ)) d := by
  apply FunctorFamily.hasDimension_natIso_iff
  intro n
  exact F.rightDerivedPostcompositionKernelIso U V τ n

/-- **Target exact cokernel dimension.** Put
$Q_n=\operatorname{coker}\mathrm R^n(τF)$,
$Q'_n=\operatorname{coker}(τ_{\mathrm R^nF})$. For $d\ge0$, uniform zero
above $d$ and a nonzero $Q_d(X)$ for some $X$ hold iff they hold for $Q'$.

**Hypotheses.** $C,D,E$ abelian; injective resolutions in $C$; additive
$F:C\to D$, $U,V:D\to E$ preserving homology of short complexes;
$τ:U\to V$ natural.

**Source.** Degreewise comparison, including the nonzero witness. -/
theorem rightDerived_postcomposition_cokernel_hasDimension_iff (d : ℕ) :
    FunctorFamily.HasDimension
        (fun n => cokernel (NatTrans.rightDerived (whiskerLeft F τ) n)) d ↔
      FunctorFamily.HasDimension
        (fun n => cokernel (whiskerLeft (F.rightDerived n) τ)) d := by
  apply FunctorFamily.hasDimension_natIso_iff
  intro n
  exact F.rightDerivedPostcompositionCokernelIso U V τ n

end CategoryTheory.Functor
