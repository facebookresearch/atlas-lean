/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Bilinear.IntComposition
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
A signed integer bilinear map has two coordinates. A nonidentity additive
postcomposition combines them after the actual tensor lift.
-/

open scoped TensorProduct

noncomputable section

namespace IntCompositionBoundaryConsumer

private def values (x y : ℤ) : ℤ × ℤ := (x * y, 2 * x * y)

private lemma additive_left (x z y : ℤ) :
    values (x + z) y = values x y + values z y := by
  apply Prod.ext <;> dsimp [values] <;> ring

private lemma additive_right (x y z : ℤ) :
    values x (y + z) = values x y + values x z := by
  apply Prod.ext <;> dsimp [values] <;> ring

private def biadditive : ℤ →+ ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (values x) (additive_right x))
    (fun x z => AddMonoidHom.ext fun y => additive_left x z y)

private def bilinear : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ × ℤ :=
  AddMonoidHom.intBilinearOfAdd values additive_left additive_right

private def tensorMap : (ℤ ⊗[ℤ] ℤ) →+ ℤ × ℤ :=
  (TensorProduct.lift bilinear).toAddMonoidHom

private def postMap : (ℤ × ℤ) →+ ℤ :=
  ((3 : ℤ) • LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ).toAddMonoidHom

-- Both public separately additive conversions retain the signed coordinate values.
example :
    AddMonoidHom.toIntBilinear biadditive 3 (-4) = (-12, -24) ∧
    AddMonoidHom.intBilinearOfAdd values additive_left additive_right 3 (-4) = (-12, -24) := by
  constructor
  · rw [AddMonoidHom.toIntBilinear_apply]
    norm_num [biadditive, values]
  · rw [AddMonoidHom.intBilinearOfAdd_apply]
    norm_num [values]

-- The tensor image is nonzero and the actual nonidentity postmap combines its coordinates.
example : tensorMap ((3 : ℤ) ⊗ₜ[ℤ] (-4 : ℤ)) = (-12, -24) ∧
    postMap (1, 0) = 3 ∧
    AddMonoidHom.compIntTensorBilinear postMap tensorMap 3 (-4) = -12 := by
  have ht : tensorMap ((3 : ℤ) ⊗ₜ[ℤ] (-4 : ℤ)) = (-12, -24) := by
    change TensorProduct.lift bilinear ((3 : ℤ) ⊗ₜ[ℤ] (-4 : ℤ)) = _
    rw [TensorProduct.lift.tmul]
    norm_num [bilinear, AddMonoidHom.intBilinearOfAdd_apply, values]
  refine ⟨ht, ?_, ?_⟩
  · norm_num [postMap, smul_eq_mul]
  · rw [AddMonoidHom.compIntTensorBilinear_apply, ht]
    norm_num [postMap, smul_eq_mul]

end IntCompositionBoundaryConsumer
