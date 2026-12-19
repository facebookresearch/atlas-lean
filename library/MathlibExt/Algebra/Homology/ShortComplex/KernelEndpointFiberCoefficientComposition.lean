/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberCoefficients

/-!
# Successive coefficient images of native kernel fiber differences

Let `H : C ⥤ D` and `K : D ⥤ E` be additive. The original, singly mapped
and twice mapped last maps have kernels. Applying `K` to the first
compared difference and then its kernel comparison gives the native
kernel difference of the twice mapped lifts. The resulting expression
is independent of whether the coefficients are applied successively
or as the composite `H ⋙ K`.

Only the displayed kernels are required. The formulas use
diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {S : ShortComplex C} [HasKernel S.g] {P : C}
  (H : C ⥤ D) [H.Additive] [HasKernel (H.map S.g)]
  (K : D ⥤ E) [K.Additive] [HasKernel (K.map (H.map S.g))]

/-- Twice comparing the mapped difference gives the native difference of twice mapped lifts.

\(K(H(d_K(x,z)))\star K(\kappa_H)\star\kappa_K
=d_{K(H(S))}(K_*(H_*(x)),K_*(H_*(z)))\).

Source: derived here. -/
theorem kernelFiberDifference_map_twice {y : P ⟶ S.X₃} (x z : S.endpointFiber y) :
    (K.map (H.map (kernelFiberDifference x z)) ≫ K.map (kernelComparison S.g H)) ≫
        kernelComparison (H.map S.g) K =
      kernelFiberDifference (endpointFiberMap K (endpointFiberMap H x))
        (endpointFiberMap K (endpointFiberMap H z)) := by
  rw [← K.map_comp, kernelFiberDifference_map_comparison,
    kernelFiberDifference_map_comparison]

/-- The direct composite comparison gives the same kernel difference as two comparisons.

\((H\circ K)(d_K(x,z))\star\kappa_{H\circ K}
=K(H(d_K(x,z)))\star K(\kappa_H)\star\kappa_K\).

Source: derived here. -/
theorem kernelFiberDifference_composite_comparison {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    (H ⋙ K).map (kernelFiberDifference x z) ≫ kernelComparison S.g (H ⋙ K) =
      (K.map (H.map (kernelFiberDifference x z)) ≫ K.map (kernelComparison S.g H)) ≫
        kernelComparison (H.map S.g) K := by
  apply (cancel_mono (kernel.ι (K.map (H.map S.g)))).mp
  simp only [Category.assoc, kernelComparison_comp_ι, ← K.map_comp, ← H.map_comp,
    kernelFiberDifference_ι]

/-- Successive coefficient equality of lifts is exactly vanishing of the twice compared difference.

\(K_*(H_*(x))=K_*(H_*(z))\Longleftrightarrow
K(H(d_K(x,z)))\star K(\kappa_H)\star\kappa_K=0\).

Source: derived here. -/
theorem kernelFiberMap_twice_eq_iff {y : P ⟶ S.X₃} (x z : S.endpointFiber y) :
    endpointFiberMap K (endpointFiberMap H x) = endpointFiberMap K (endpointFiberMap H z) ↔
      (K.map (H.map (kernelFiberDifference x z)) ≫ K.map (kernelComparison S.g H)) ≫
        kernelComparison (H.map S.g) K = 0 := by
  rw [kernelFiberDifference_map_twice, kernelFiberDifference_eq_zero_iff]

end CategoryTheory.ShortComplex
