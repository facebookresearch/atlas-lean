/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Total

/-!
# Totalization in lengths zero and one
-/

open CategoryTheory CochainComplex.HomComplex
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence Columns

universe u

variable {k : Type u} [CommRing k] (X Y : Columns k)

example (x : (X.term 0).X 0) :
    (X.total.d 0 1).hom (X.inc 0 0 rfl x) =
      X.inc 1 0 rfl (((X.term 0).d 0 1).hom x) :=
  X.d_zero (r := 0) (s := 1) (i := 0) (j := 1) rfl rfl rfl x

example (f : ∀ l, Cochain (X.term l) (Y.term l) 1) (x : (X.term 1).X 1) :
    ((transform f).v 0 1 rfl).hom (X.inc 0 1 rfl x) =
      -(Y.inc 1 1 rfl (((f 1).v 1 2 rfl).hom x)) := by
  refine (transform_inc (r := 0) (s := 1) (i := 1) (j := 2) f 1 rfl rfl rfl x).trans ?_
  rw [show ((1 : ℤ) * ↑(1 : ℕ)).negOnePow = -1 from rfl,
    Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
