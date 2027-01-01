/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Seats

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (bond : Point → Point → Prop) (j) :
    (P.mat bond).exchange (P.mark bond j) = P.mark bond j :=
  (P.mat bond).fixed (P.unused_mark bond j)
