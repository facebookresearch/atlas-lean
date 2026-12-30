/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Data
public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Packing

/-!
# Floor sum comparison on [393216, 524288)

Keep each block in a separate module so that the kernel can release the
intermediate integers before checking the next block.
-/

namespace MetaMathlibExt.LogPrimeEnvelope

set_option maxRecDepth 30000 in
/-- The packed test succeeds for the block of length 131072 starting at 393216. -/
public theorem band3 : good 393216 131072 pos neg steps = true := by
  decide +kernel

end MetaMathlibExt.LogPrimeEnvelope
