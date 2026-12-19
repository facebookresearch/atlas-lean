/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.SubspaceSignature

/-! Tests for `MathlibExt.RingTheory.PoincareDuality.SubspaceSignature`. -/

@[expose] public section

open MathlibExt.RingTheory.PoincareDuality

#check @SubspaceSignature.sigNeg_restrict
#check @SubspaceSignature.sigPos_restrict_eq_finrank_iff
#check @SubspaceSignature.nondegenerate_restrict_iff
#check @SubspaceSignature.sigPos_add_sigNeg_restrict
#check @SubspaceSignature.sigPos_restrict_sup
#check @SubspaceSignature.sigNeg_restrict_sup
#check @SubspaceSignature.nondegenerate_restrict_sup_iff
#check @SubspaceSignature.mapEquiv
#check @SubspaceSignature.mapEquiv_apply
#check @SubspaceSignature.sigPos_restrict_map
#check @SubspaceSignature.sigNeg_restrict_map
#check @SubspaceSignature.nondegenerate_restrict_map_iff
