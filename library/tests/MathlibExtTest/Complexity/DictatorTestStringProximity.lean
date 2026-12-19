/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DictatorTestStringProximity

open BooleanCube Finset
open scoped BigOperators

example (C : Set (Fin 2 → Bool)) {R : Type*} [Fintype R] [Nonempty R]
    (q : R → Fin 3 → (Fin 2 → Bool) → Bool) (D : R → (Fin 3 → Bool) → Bool) :=
  dictator_test_string_proximity C q D
