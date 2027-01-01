/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.AWPairingComparisonProperty



/-! # Evaluating an Alexander–Whitney comparison on pure tensors -/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe s x
open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped TensorProduct

namespace CategoryTheory

/-- If `a`, `b`, `c` and the pairings `m`, `m'` satisfy `actualAWComparisonProperty`, then for
every map `ev` out of the degree `p + q` part of `D'` and all `x` and `y`, the value of `ev` on
the image under `c` of the Alexander–Whitney pairing of `x` and `y` is its value on the
Alexander–Whitney pairing of `a x` and `b y`. -/
theorem actualAWComparison_evaluation
    {A B D A' B' D' : CosimplicialObject AddCommGrpCat.{s}}
    (a : CosimplicialCup.CofaceComparison A A') (b : CosimplicialCup.CofaceComparison B B')
    (c : CosimplicialCup.CofaceComparison D D')
    (m : ∀ n, A.obj (SimplexCategory.mk n) ⊗ B.obj (SimplexCategory.mk n) ⟶ D.obj (SimplexCategory.mk n))
    (m' : ∀ n, A'.obj (SimplexCategory.mk n) ⊗ B'.obj (SimplexCategory.mk n) ⟶ D'.obj (SimplexCategory.mk n))
    (h : CosimplicialCup.actualAWComparisonProperty a b c m m')
    (p q : ℕ) {X : Type x} (ev : D'.obj (SimplexCategory.mk (p + q)) → X)
    (x : A.obj (SimplexCategory.mk p)) (y : B.obj (SimplexCategory.mk q)) :
    ev ((c.app (p + q)).hom
      ((CosimplicialCup.awPair A B D m p q (p + q) rfl).hom (x ⊗ₜ[ℤ] y))) =
    ev ((CosimplicialCup.awPair A' B' D' m' p q (p + q) rfl).hom
      ((a.app p).hom x ⊗ₜ[ℤ] (b.app q).hom y)) := by
  exact congrArg ev (ConcreteCategory.congr_hom (h p q) (x ⊗ₜ[ℤ] y))

end CategoryTheory
