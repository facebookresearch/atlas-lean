/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernel
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Vanishing of the composition-comparison cokernel

The cokernel chart turns zero-object detection into the computed residual
preimage condition. If the left factor is strict, the same condition is
strictness of the composite. Neither vanishing nor strictness is assumed
when constructing the chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hF : F ≤ G.comap f) (hG : G ≤ H.comap g)

/-- The comparison cokernel is a zero object precisely when the represented
residual quotient is subsingleton.
-/
theorem compositionCokernel_isZero_iff_residual :
    IsZero (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ↔
      Subsingleton (f.CompositionResidual g F G H) :=
  (f.compositionResidualCokernelIso g F G H hF hG).isZero_iff.trans
    (ModuleCat.isZero_of_iff_subsingleton (R := R))

/-- The comparison cokernel vanishes precisely when every vector sent into
H by g∘f is a sum of a vector sent into G by f and a vector in ker(g∘f).
-/
theorem compositionCokernel_isZero_iff_preimage :
    IsZero (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ↔
      H.comap (g.comp f) = G.comap f ⊔ (g.comp f).ker :=
  (f.compositionCokernel_isZero_iff_residual g F G H hF hG).trans
    (f.compositionResidual_subsingleton_iff_preimage g F G H hF hG)

/-- For a strict left factor, strictness of the composite is equivalent to
vanishing of the comparison cokernel.
-/
theorem isStrictAt_comp_iff_isZero_compositionCokernel (hf : f.IsStrictAt F G) :
    (g.comp f).IsStrictAt F H ↔
      IsZero (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) :=
  (f.isStrictAt_comp_iff_residual g F G H hF hG hf).trans
    (f.compositionCokernel_isZero_iff_residual g F G H hF hG).symm

end LinearMap
