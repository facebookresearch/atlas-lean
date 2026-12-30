/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Words

/-!
# Signs on a word with odd last letter
-/

open CategoryTheory MonoidalCategory CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

universe u

variable {k : Type u} [CommRing k] (A : Cochains k)

example (x : (tensorPower A 2).X (-1)) (a : A.X 1) :
    ((cyclicRotation A 2).hom.f 0).hom (snoc A 2 (by decide) x a) =
      -tensorElement A (tensorPower A 2) (by decide : 1 + -1 = (0 : ℤ)) a x := by
  rw [rotate_snoc, mul_one, Int.negOnePow_neg, Int.negOnePow_one,
    Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]

example {K L : Cochains k} (f : Cochain K L (-1)) (x : K.X 1) (a : A.X 1) :
    ((first A f).v 2 1 (by decide)).hom (tensorElement K A rfl x a) =
      tensorElement L A (zero_add 1) ((f.v 1 0 (by decide)).hom x) a :=
  first_apply f _ _ (by decide : (1 : ℤ) + -1 = 0) x a
