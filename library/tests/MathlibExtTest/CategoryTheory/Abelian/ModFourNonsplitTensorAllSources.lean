/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonsplitEpicTensorKernel
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Actual quotient tensor epimorphisms at arbitrary original sources

The actual quotient $p:\mathbb Z/4\to\mathbb Z/2$ remains epic after tensoring
with every original module. Native closedness and braiding supply the required
right-tensor preservation of epimorphisms. The epic-source kernel and image
quotient criteria therefore apply to every original source, with no flatness
or original/mapped-source projectivity requirement.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonsplitTensorAllSources

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourNonsplitEpicTensorKernel

private instance : unitTensorCoefficient.Additive := by infer_instance
private instance : T.Additive := by infer_instance

private instance actual_component_epi (X : C) : Epi (quotientTensorCoefficient.app X) := by
  letI : (MonoidalCategory.tensorRight X).PreservesEpimorphisms :=
    Functor.PreservesEpimorphisms.of_iso (BraidedCategory.tensorLeftIsoTensorRight X)
  change Epi ((MonoidalCategory.tensorRight X).map p)
  infer_instance

/-- **The actual quotient tensor component is epic at every original module.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}_R^0$, $M=\mathbb Z/2$,
free $P=R$, actual reduction $p:P\to M$, $A=P\otimes_R-$,
$T=M\otimes_R-$ and $\alpha=p\otimes-$.
For every original $X\in C$, the actual $\alpha_X$ is epic. Native closedness
makes left tensoring a left adjoint; native braiding transports epimorphism
preservation to right tensoring. No flatness of $M$ or projectivity of $X$ is used.

Source: derived here. -/
lemma quotientTensorCoefficient_component_epi (X : C) : Epi (quotientTensorCoefficient.app X) :=
  inferInstance

/-- **The actual nonsplit tensor square compares readout kernels for every original source.**
For $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, actual $A=R\otimes_R-$,
$T=M\otimes_R-$, $\alpha=p\otimes-$, arbitrary original $X$, integer
complex $K$ and $n\in\mathbb Z$, the native kernels satisfy
$\ker r_{\alpha,X,K,n}=\ker r_{\mathrm{id}_T,X,K,n}$.
The preceding actual source epimorphism and the identity target component earn
the equality, without flatness or original/mapped-source projectivity.

Source: derived here. -/
lemma nonsplit_tensor_all_source_kernels (X : C) (K : CochainComplex C ℤ) (n : ℤ) :
    (coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient X K n).ker =
      (coefficientHomologyReadout T T (𝟙 T) X K n).ker :=
  coefficientArrow_epic_source_retracted_target_kernel_eq unitTensorCoefficient T T T
    quotientTensorCoefficient (𝟙 T) quotientTensorSquare X K n (𝟙 T)
    (by change (𝟙 T) ≫ (𝟙 T) = 𝟙 T; exact Category.id_comp (𝟙 T))

/-- **The actual nonsplit tensor image quotient is bijective for every original source.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, actual $A=R\otimes_R-$,
$T=M\otimes_R-$, $\alpha=p\otimes-$, arbitrary original $X$, integer
complex $K$ and $n\in\mathbb Z$. The specified native factor from the
original quotient by $\ker r_\alpha$ to $\operatorname{range}(r_{\mathrm{id}_T})$
is bijective. Its value on $[x]$ is the actual compared range generator.
The source epimorphism and target identity prove the statement; the known lack
of a source section at free $P=R$ remains compatible with this criterion.

Source: derived here. -/
lemma nonsplit_tensor_all_source_range_factor_bijective
    (X : C) (K : CochainComplex C ℤ) (n : ℤ) :
    Function.Bijective (coefficientArrow_epic_source_range_factor unitTensorCoefficient T T T
      quotientTensorCoefficient (𝟙 T) quotientTensorSquare X K n) :=
  coefficientArrow_epic_source_range_factor_bijective unitTensorCoefficient T T T
    quotientTensorCoefficient (𝟙 T) quotientTensorSquare X K n (𝟙 T)
    (by change (𝟙 T) ≫ (𝟙 T) = 𝟙 T; exact Category.id_comp (𝟙 T))

end MathlibExtTest.ModFourNonsplitTensorAllSources
