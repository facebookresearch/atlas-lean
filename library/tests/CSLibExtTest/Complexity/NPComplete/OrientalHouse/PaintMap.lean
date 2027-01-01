/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.PaintMap

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (x : P.Corner) (a k l) (h : P.coreAt x.1.val x.2 (seedAt a k))
    (g : P.coreAt x.1.val x.2 (seedAt a l)) : k = l := (P.single_seed (x := x) h g).2
