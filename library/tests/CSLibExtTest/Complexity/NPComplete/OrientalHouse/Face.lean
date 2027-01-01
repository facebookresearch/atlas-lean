/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Face

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Core

-- Row-major cells one and two cross from one white block to the next.
example (h : (6 : ℕ) ≤ 6) (s : Fin 12) :
    (sewing 6 true).seams.contour (seedCorner h true s 1) = seedCorner h true s 2 :=
  seed_steps h s true 2
