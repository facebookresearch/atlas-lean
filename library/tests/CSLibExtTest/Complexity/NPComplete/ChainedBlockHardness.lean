/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChainedBlockHardness
import CSLibExt.Complexity.NPComplete.ChainedBlockMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# The reduction and the existing verifier together give NP-completeness
-/

open MetaMathlibExt.Complexity.NPComplete.ChainedBlock Cslib.Complexity

example : NPComplete chainedBlockDec :=
  NPComplete.mk chainedBlock_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_chainedBlock)
