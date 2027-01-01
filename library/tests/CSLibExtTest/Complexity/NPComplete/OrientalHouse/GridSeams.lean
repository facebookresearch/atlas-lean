/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.GridSeams

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (edge) (good : P.GraftRule edge) (j) :
    (P.mat (P.full edge)).exchange (P.jackSide (.mark j)) = P.jackSide (.mark j) :=
  ((P.joins edge good).paired (.mark j)).2.2
