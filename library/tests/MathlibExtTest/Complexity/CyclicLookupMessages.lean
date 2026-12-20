/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CyclicLookupMessages
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example : ∃ (send : ZMod 5 → (ZMod 5 → Bool) → Fin 2 → Bool)
    (one : ZMod 5 → (ZMod 5 → Bool) → Bool)
    (read : ZMod 5 → ZMod 5 → (Fin 2 → Bool) → Bool → Bool),
    ∀ i j x, read i j (send j x) (one i x) = x (i+j) := cyclic_lookup_messages 5
