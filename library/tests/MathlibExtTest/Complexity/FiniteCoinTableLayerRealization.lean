/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FiniteCoinTableLayerRealization
public meta import MathlibExt.Complexity.FiniteCoinTableLayerRealization

open CoinLayers
private def table : Finset (Finset (Fin 3)) := {∅,{0},{0,1},{1,2}}
#guard layer table 0 == 1
#guard layer table 1 == 1
#guard layer table 2 == 2
#guard layer table 3 == 0
