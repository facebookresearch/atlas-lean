/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IndexSixMinusFiveLattice

open MetaMathlibExt

example : Nat.card (Zsqrtd (-5) ⧸ Submodule.span ℤ ({2,⟨1,3⟩} : Set (Zsqrtd (-5)))) = 6 :=
  minus_five_index_six_lattice_product.2.1
