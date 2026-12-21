/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiophantineTupleLocalObstructions

open MetaMathlibExt

-- In particular, even moduli in the same class 2 mod 4 are excluded.
example {a b : ℕ} (ha : a % 4 = 2) (hb : b % 4 = 2) : ¬ IsSquare (a * b + 1) := by
  intro h
  have := (diophantine_pair_residue_obstructions h).1 ha; omega
