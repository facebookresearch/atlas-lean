/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorDiagramCokernelElementCharts

/-!
# Actual projection readers for native operator limit comparisons

Existence of the relevant diagram limits is the only limit hypothesis.
The native kernel and cokernel comparisons retain their actual projections;
the cokernel comparison is not asserted to be invertible or epic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable [HasLimitsOfShape J (ModuleCat.{vM} R)]

/-- **The actual limit functor preserves zero coefficient morphisms.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Assume the actual limits of shape \(J\) in \(\mathrm{Mod}_R\) exist.

Assuming the module category has limits of shape \(J\), the native functor
\(\lim:(J\to\mathrm{Mod}_R)\to\mathrm{Mod}_R\) sends zero to zero. Its
projections determine the map, so no assumed additive assignment is needed.

Source: derived here.
-/
theorem limitFunctor_preservesZeroMorphisms :
    (lim : (J ⥤ ModuleCat.{vM} R) ⥤ ModuleCat.{vM} R).PreservesZeroMorphisms := by
  constructor
  intro F G
  apply limit.hom_ext
  intro j
  simp only [lim, limMap_π, NatTrans.app_zero, comp_zero, zero_comp]

attribute [local instance] limitFunctor_preservesZeroMorphisms

/-- **The native kernel limit comparison retains each original projection.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\). Assume the actual
limits of shape \(J\) in \(\mathrm{Mod}_R\) exist.

For \(F:J\to\mathrm{Mod}_R\), \(b:F\to F\), and \(j\in J\), the native
\(\kappa:\lim\ker b\to\ker(\lim b)\) satisfies
\(\kappa\iota_{\ker\lim b}\pi_j=\pi_j(\iota_{\ker b})_j\).
Every term is the native map on the actual diagram objects.

Source: derived here.
-/
theorem kernelLimitComparison_projection (F : J ⥤ ModuleCat.{vM} R)
    (b : F ⟶ F) (j : J) :
    kernelComparison b (lim : (J ⥤ ModuleCat.{vM} R) ⥤ ModuleCat.{vM} R) ≫
        kernel.ι (limMap b) ≫ limit.π F j =
      limit.π (kernel b) j ≫ (kernel.ι b).app j := by
  rw [← Category.assoc, kernelComparison_comp_ι]
  exact limMap_π (kernel.ι b) j

/-- **The native cokernel limit comparison retains each actual class projection.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\). Assume the actual
limits of shape \(J\) in \(\mathrm{Mod}_R\) exist.

For \(F,b,j\), put \(\gamma:\operatorname{coker}(\lim b)\to\lim\operatorname{coker}b\).
Then \(\pi_{\operatorname{coker}\lim b}\gamma\pi_j=\pi_j(\pi_b)_j\).
This is an exact reader equation; no cokernel preservation conclusion is included.

Source: derived here.
-/
theorem cokernelLimitComparison_projection (F : J ⥤ ModuleCat.{vM} R)
    (b : F ⟶ F) (j : J) :
    cokernel.π (limMap b) ≫
        cokernelComparison b (lim : (J ⥤ ModuleCat.{vM} R) ⥤ ModuleCat.{vM} R) ≫
          limit.π (cokernel b) j =
      limit.π F j ≫ (cokernel.π b).app j := by
  rw [← Category.assoc, π_comp_cokernelComparison]
  exact limMap_π (cokernel.π b) j

/-- **Original limit elements give the original pointwise cokernel classes.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\). Assume the actual
limits of shape \(J\) in \(\mathrm{Mod}_R\) exist.

For \(q\in\lim F\), \(\gamma\) above, and \(j\in J\), the pointwise chart
reads \(\chi_j(\pi_j\gamma([q]))=[\pi_j(q)]\) in
\(F_j/\operatorname{range}(b_j)\). Thus any class obstruction is a concrete one.

Source: derived here.
-/
theorem cokernelLimitComparison_class_value (F : J ⥤ ModuleCat.{vM} R)
    (b : F ⟶ F) (j : J) (q : limit F) :
    (cokernelElementChart F b j).hom
        (limit.π (cokernel b) j
          (cokernelComparison b (lim : (J ⥤ ModuleCat.{vM} R) ⥤ ModuleCat.{vM} R)
            (cokernel.π (limMap b) q))) =
      (b.app j).hom.range.mkQ (limit.π F j q) := by
  have hs := congrArg (fun f : limit F ⟶ (cokernel b).obj j => f q)
    (cokernelLimitComparison_projection F b j)
  rw [hs]
  exact cokernelElementChart_project_value F b j (limit.π F j q)

end MathlibExt.OperatorDiagram
