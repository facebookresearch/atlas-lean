/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    unitLengthTreeGridEmbeddingDec :=
  satDec_polyManyOneRed_unitLengthTreeGridEmbedding
