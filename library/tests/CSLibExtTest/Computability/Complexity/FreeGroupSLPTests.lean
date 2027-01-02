/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.FreeGroupSLP.Decide
meta import CSLibExt.Computability.Complexity.FreeGroupSLP.Decide

/-!
# The compressed word problem for free groups

Programs with trivial and with nontrivial value, and references that name no earlier rule.
-/

open Cslib.Complexity.FreeGroupSLP

-- The generators `x₀` and `x₁` and their inverses, and the rules one and two places back.
private meta def x (i : ℕ) (s : Bool) : Factor := (i, false, s)

private meta def ref (d : ℕ) (s : Bool) : Factor := (d, true, s)

#guard isOne []
#guard isOne [[]]
#guard !isOne [[x 0 true]]
#guard isOne [[x 0 true, x 0 false]]
-- The commutator of `x₀` and `x₁`, and its product with its inverse.
#guard !isOne [[x 0 true, x 1 true, x 0 false, x 1 false]]
#guard isOne [[x 0 true, x 1 true, x 0 false, x 1 false],
  [x 1 true, x 0 true, x 1 false, x 0 false], [ref 2 true, ref 1 true]]
#guard !isOne [[x 0 true, x 1 true, x 0 false, x 1 false],
  [x 1 true, x 0 true, x 1 false, x 0 false], [ref 2 true, ref 1 false]]
-- `(x₀ x₁) ^ 8` times inverse powers of `x₀ x₁` with exponents adding up to `8` and to `7`.
#guard isOne [[x 0 true, x 1 true], [ref 1 true, ref 1 true], [ref 1 true, ref 1 true],
  [ref 1 true, ref 1 true, ref 2 false, ref 2 false, ref 1 false]]
#guard !isOne [[x 0 true, x 1 true], [ref 1 true, ref 1 true], [ref 1 true, ref 1 true],
  [ref 1 true, ref 1 true, ref 2 false, ref 3 false, ref 1 false]]
-- A reference that names no earlier rule is the identity.
#guard isOne [[ref 1 true, ref 5 false]]
