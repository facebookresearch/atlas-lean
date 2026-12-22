/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RandomCodingUnionBound

open InformationTheory

-- With one message the RCU bound gives exactly zero, even when every input is tied.
example (p : PMF Bool) (W : Bool → PMF Bool) :
    ∃ (c : Fin 1 → Bool) (d : Bool → Fin 1),
      (∑ i, ∑ y, if d y ≠ i then (W (c i) y).toReal else 0) ≤ 0 := by
  simpa using random_coding_union_bound p W 1 (by decide)
