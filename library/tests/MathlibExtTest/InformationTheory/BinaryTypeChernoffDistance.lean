/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinaryTypeChernoffDistance

open InformationTheory

-- Swapping the two different bits of a length-two word preserves its composition.
example (W : Bool → Bool → ℝ) (hp : ∀ x y, 0 < W x y) (hn : ∀ x, ∑ y, W x y = 1) :=
  binary_type_chernoff_distance W hp hn (fun i : Fin 2 => decide (i=0))
    (fun i : Fin 2 => decide (i=1)) (by decide)
