/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalBoundedExistence
public import MathlibExt.Algebra.Homology.ProductTotalBoundedRecordedResolutionModel
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedInjectiveRightDerivedPlusComparison

/-!
# The original bounded product-total model and the right-derived unit

Let $M$ be the original integer bicomplex in $C^{\mathrm{op}}$, with
nonnegative second degree, first degree at least $b$, and injective cells
after unop. Its recorded homology rows resolve those of the original
complex $A$. The original row-zero augmentation therefore supplies a
quasi-isomorphism $A^{\mathrm{unop}}\to\operatorname{Tot}(M)^{\mathrm{unop}}$.
Both complexes are bounded below, and the original total terms are injective.

For every additive $F:C\to D$, the existing bounded injective-model
comparison gives the full bounded derived-category isomorphism from
$F(\operatorname{Tot}(M)^{\mathrm{unop}})$ to $R^+F(A^{\mathrm{unop}})$.
The comparison retains the original total augmentation in the actual unit
identity. No model quasi-isomorphism or comparison isomorphism is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC wC uD vD wD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
variable (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))

/-- **The same original total, with existence earned from support.** The
chosen total is the ordinary total of $M$ in the opposite category followed
by unop. The support hypothesis supplies its existence.

Source: derived here.
-/
include hneg hbelow in
def boundedOriginalProductTotal : CochainComplex C ℤ :=
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  (M.total (.down ℤ)).unop

/-- **The original total has the original lower bound.** Its terms below
$b$ vanish by the actual diagonal support of $M$.

Source: derived here.
-/
lemma boundedOriginalProductTotal_isStrictlyGE :
    (boundedOriginalProductTotal M hneg bound hbelow).IsStrictlyGE bound := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  exact productTotalOriginal_isStrictlyGE M hneg bound hbelow

/-- **The original total terms are injective.** The inputs are the
original injective cells after unop, and the conclusion follows from their
actual product charts.

Source: derived here.
-/
lemma boundedOriginalProductTotal_X_injective
    (hI : ∀ p q : ℤ, Injective (unop ((M.X p).X q))) (n : ℤ) :
    Injective ((boundedOriginalProductTotal M hneg bound hbelow).X n) := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  exact productTotalOriginalTerm_injective M hneg hI n

/-- **The original bounded total object.** It is the same complex, placed
in the full subcategory by its earned lower bound.

Source: derived here.
-/
include hneg hbelow in
def boundedOriginalProductTotalPlus : CochainComplex.Plus C :=
  ⟨boundedOriginalProductTotal M hneg bound hbelow,
    ⟨bound, boundedOriginalProductTotal_isStrictlyGE M hneg bound hbelow⟩⟩

variable (A : ChainComplex Cᵒᵖ ℤ)
variable (hA : ∀ i : ℤ, i < bound → IsZero (A.X i))

/-- **The original bounded input complex.** Its point is exactly
$A^{\mathrm{unop}}$, with the supplied termwise bound on the original $A$.

Source: derived here.
-/
include hA in
def boundedOriginalProductTotalInputPlus : CochainComplex.Plus C := by
  have h : A.unop.IsStrictlyGE bound := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (hA i hi).unop
  exact ⟨A.unop, ⟨bound, h⟩⟩

variable (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

/-- **The original total augmentation in the bounded category.** The map
is unop of the original row-zero total augmentation, with neither endpoint
nor its underlying cochain map replaced.

Source: derived here.
-/
include α w in
def boundedOriginalProductTotalAugmentation :
    boundedOriginalProductTotalInputPlus bound A hA ⟶
      boundedOriginalProductTotalPlus M hneg bound hbelow := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  exact ObjectProperty.homMk
    ((unopFunctor C (.down ℤ)).map (rowZeroTotalAugmentationToOriginal M A α w).op)

local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)

variable (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
variable (hR : ∀ q : ℤ, (R q).complex = B q)
variable (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
variable (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
variable (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q)

/-- **Quasi-isomorphism of the original bounded augmentation.** This is
earned from the actual recorded resolution data and the actual lower
support, without any exact-countable-product assumption.

Source: derived here.
-/
include R hR π hπ hzero in
lemma boundedOriginalProductTotalAugmentation_quasiIso :
    QuasiIso (boundedOriginalProductTotalAugmentation M hneg bound hbelow A hA α w).hom := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  exact productTotalRowZeroCoaugmentation_quasiIso_of_bounded_recordedResolutions
    M hneg bound hbelow A α w R hR π hπ hzero

variable [EnoughInjectives C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]
variable (hI : ∀ p q : ℤ, Injective (unop ((M.X p).X q)))

local notation "K" => boundedOriginalProductTotalInputPlus bound A hA
local notation "J" => boundedOriginalProductTotalPlus M hneg bound hbelow
local notation "u" => boundedOriginalProductTotalAugmentation M hneg bound hbelow A hA α w
local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "QD" => (DerivedCategory.Plus.Q : CochainComplex.Plus D ⥤ DerivedCategory.Plus D)
local notation "HD" => DerivedCategory.Plus.homologyFunctor D

/-- **The full original-model right-derived comparison.** The actual
source unit, total and augmentation earn the isomorphism in the bounded
derived category for any additive $F$, including its original complex-level
target. No exactness of $F$ is required.

Source: derived here.
-/
include w R hR π hπ hzero hI in
def boundedOriginalProductTotalRightDerivedPlusIso :
    QD.obj (F.mapCochainComplexPlus.obj J) ≅ F.rightDerivedFunctorPlus.obj (QC.obj K) := by
  letI : QuasiIso u.hom :=
    boundedOriginalProductTotalAugmentation_quasiIso M hneg bound hbelow A hA α w R hR π hπ hzero
  letI : ∀ n : ℤ, Injective (J.obj.X n) := fun n =>
    boundedOriginalProductTotal_X_injective M hneg bound hbelow hI n
  exact F.boundedInjectiveModelDerivedPlusIso u

/-- **The actual complex-level unit identity.** Mapping the original
augmentation by $F$ and then using the comparison gives exactly the native
bounded right-derived unit on the original input complex.

Source: derived here.
-/
lemma boundedOriginalProductTotalRightDerivedPlusIso_unit :
    QD.map (F.mapCochainComplexPlus.map u) ≫
        (boundedOriginalProductTotalRightDerivedPlusIso M hneg bound hbelow A hA α w
          R hR π hπ hzero F hI).hom = F.rightDerivedFunctorPlusUnit.app K := by
  letI : QuasiIso u.hom :=
    boundedOriginalProductTotalAugmentation_quasiIso M hneg bound hbelow A hA α w R hR π hπ hzero
  letI : ∀ n : ℤ, Injective (J.obj.X n) := fun n =>
    boundedOriginalProductTotal_X_injective M hneg bound hbelow hI n
  exact F.boundedInjectiveModelDerivedPlusIso_unit u

/-- **Ordinary homology of the same original model computes $R^+F$.**
Apply the existing given-model cohomology chart to the same original total
and its earned augmentation, retaining the original $H^n(FJ)$ object.

Source: derived here.
-/
include w R hR π hπ hzero hI in
def boundedOriginalProductTotalRightDerivedPlusHomologyIso (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj J.obj).homology n ≅
      (HD n).obj (F.rightDerivedFunctorPlus.obj (QC.obj K)) := by
  letI : QuasiIso u.hom :=
    boundedOriginalProductTotalAugmentation_quasiIso M hneg bound hbelow A hA α w R hR π hπ hzero
  letI : ∀ n : ℤ, Injective (J.obj.X n) := fun n =>
    boundedOriginalProductTotal_X_injective M hneg bound hbelow hI n
  exact F.boundedInjectiveModelRightDerivedPlusCohomologyIso u n

/-- **The actual ordinary cohomology-unit identity.** The original
cochain augmentation gives precisely the native cohomology unit after the
same original total homology chart.

Source: derived here.
-/
lemma boundedOriginalProductTotalRightDerivedPlusHomologyIso_unit (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u.hom) n ≫
        (boundedOriginalProductTotalRightDerivedPlusHomologyIso M hneg bound hbelow A hA α w
          R hR π hπ hzero F hI n).hom = F.rightDerivedPlusCohomologyUnit K n := by
  letI : QuasiIso u.hom :=
    boundedOriginalProductTotalAugmentation_quasiIso M hneg bound hbelow A hA α w R hR π hπ hzero
  letI : ∀ n : ℤ, Injective (J.obj.X n) := fun n =>
    boundedOriginalProductTotal_X_injective M hneg bound hbelow hI n
  exact F.boundedInjectiveModelRightDerivedPlusCohomologyIso_unit u n

end HomologicalComplex₂
