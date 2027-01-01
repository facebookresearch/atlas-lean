/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Defs

/-!
# A Boolean as an element of `ZMod 2`

The map sending `true` to `1` and `false` to `0` in `ZMod 2`, kept in this low-level module so
that the Reed-Solomon decoding definitions and the quantum complexity developments share one
definition. It keeps the name under which the Reed-Solomon definitions introduced it.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes

/-- The bit `b` as an element of `ZMod 2`. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

end MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes
