/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheNormFormContentMissesOneCosetInANonmaximalQuadraticOrder

open MetaMathlibExt Ideal

example :
    let R := Zsqrtd 13
    let I : Ideal R := span {2, ⟨1, 1⟩}
    (span {(4 : R)}).toAddSubgroup.relIndex (I * I.map (starRingEnd R)).toAddSubgroup = 2 :=
  (the_norm_form_content_misses_one_coset_in_a_nonmaximal_quadratic_order
    13 (by decide)).2.2.2.2.2.2.1
