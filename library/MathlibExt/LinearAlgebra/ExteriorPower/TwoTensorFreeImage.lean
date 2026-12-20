/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorDual
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.SetTheory.Cardinal.Order

/-!
# A basis-free statement for the signed image of a free module

The image of signed degree-two unshuffle on a free module is the
intersection of the kernels of all quadratic dual evaluations. A basis
and an order are chosen only inside the proof. The statement requires
neither finite rank nor a characteristic restriction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M] [Module.Free R M]

/-- On a free module, quadratic dual annihilation characterizes the signed exterior image.

\(t\in\operatorname{im}\delta\iff\forall\varphi,\ E_{\varphi\varphi}(t)=0\).

Source: derived here. -/
theorem mem_range_twoTensorUnshuffle_iff_dual_diagonal_of_free (t : M ⊗[R] M) :
    t ∈ LinearMap.range (twoTensorUnshuffle R M) ↔
      ∀ φ : Module.Dual R M,
        ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ φ)) t = 0 := by
  classical
  letI : LinearOrder (Module.Free.ChooseBasisIndex R M) :=
    linearOrderOfSTO WellOrderingRel
  exact mem_range_twoTensorUnshuffle_iff_dual_diagonal R (Module.Free.chooseBasis R M) t

/-- The free-module signed image is the intersection of all quadratic dual kernels.

\(\operatorname{im}\delta=\bigcap_{\varphi}\ker E_{\varphi\varphi}\).

Source: derived here. -/
theorem range_twoTensorUnshuffle_eq_iInf_dual_diagonal_of_free :
    LinearMap.range (twoTensorUnshuffle R M) =
      ⨅ φ : Module.Dual R M,
        LinearMap.ker ((TensorProduct.lid R R).toLinearMap.comp
          (TensorProduct.map φ φ)) := by
  ext t
  simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using
    mem_range_twoTensorUnshuffle_iff_dual_diagonal_of_free R M t

/-- Signed degree-two unshuffle is injective for every free module.

\(\operatorname{Injective}(\delta_M)\quad(M\text{ free})\).

Source: derived here. -/
theorem twoTensorUnshuffle_injective_of_free : Function.Injective (twoTensorUnshuffle R M) := by
  classical
  letI : LinearOrder (Module.Free.ChooseBasisIndex R M) :=
    linearOrderOfSTO WellOrderingRel
  exact twoTensorUnshuffle_injective R (Module.Free.chooseBasis R M)

end exteriorPower
