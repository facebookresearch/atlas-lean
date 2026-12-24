/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoUnimodularOverlatticesOfTheIndexFiveBinaryDotProductLattice

open MetaMathlibExt

example :
    let L := (Submodule.span ℤ ({(2, 1), (1, 3)} : Set (ℝ × ℝ))).toAddSubgroup
    let S := (Submodule.span ℤ ({(1, 0), (0, 1)} : Set (ℝ × ℝ))).toAddSubgroup
    L.relIndex S = 5 :=
  two_unimodular_overlattices_of_the_index_five_binary_dot_product_lattice.1
