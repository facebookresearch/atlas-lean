/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Faces

/-!
# Endpoint faces on coefficients
-/

open CategoryTheory
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
open MathlibExt.CategoryTheory.DGBarDiagonalModels

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k) (V : Coeff A)

example : face A V 0 0 = initial A V 0 :=
  (face_castSucc A V 0 0).trans (straight_zero A V 0)

example (x : (coeffValue A V).X 0) (a : A.X.X 1) (w : (tensorPower A.X 1).X 1) :
    ((face A V 1 (Fin.last 2)).f 2).hom
        (tensorElement (coeffValue A V) _ (zero_add 2) x (snoc A.X 1 rfl w a)) =
      -tensorElement (coeffValue A V) _ rfl (leftAct (point A) V a x (add_zero 1)) w := by
  rw [face_last, terminal_apply A V 1 (add_zero 1)]
  simp only [zero_add, one_mul, Int.negOnePow_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_zsmul]
