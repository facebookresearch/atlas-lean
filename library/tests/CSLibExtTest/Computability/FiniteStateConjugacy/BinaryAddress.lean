/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.FiniteStateConjugacy.BinaryAddress

open Cslib.FiniteStateConjugacy

-- The low bits of a negative coordinate propagate a negative carry.
example : address 3 (-1, 2) = [(1, 0), (1, 1), (1, 0)] := by decide

-- Sites agreeing at the first digit can be distinguished on a longer word.
example : address 1 (0, 0) = address 1 (2, 0) ∧ address 2 (0, 0) ≠ address 2 (2, 0) := by
  decide
