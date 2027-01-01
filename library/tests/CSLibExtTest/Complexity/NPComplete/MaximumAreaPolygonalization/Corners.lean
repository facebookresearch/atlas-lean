/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Corners

/-!
# The weave of a one-cell array
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes Streets

example (b : List Bool) : Weave (diagram 1 1 b) (network 1 1 b) := weave _ _ _

example (m k : ℕ) (b : List Bool) (v : Z) :
    Function.Injective ((Cable.bundles v (network m k b)).paths (diagram m k b)).atVertex :=
  (weave m k b).distinct v
