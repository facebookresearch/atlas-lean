/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicIndexValuationsInDedekindsCubic

example :
    let s := (Finset.univ : Finset (ZMod 32 × ZMod 32)).filter fun z =>
      let b := z.1
      let c := z.2
      let v := (2 * b ^ 3 + b ^ 2 * c - b * c ^ 2 + 2 * c ^ 3).val
      2 ^ 4 ∣ v ∧ ¬2 ^ 5 ∣ v
    s.card = 144 := by
  intro s
  have h := MetaMathlibExt.dyadic_index_valuations_in_dedekinds_cubic.2 5 4 (by decide)
  change s.card * 64 = 9216 at h
  omega
