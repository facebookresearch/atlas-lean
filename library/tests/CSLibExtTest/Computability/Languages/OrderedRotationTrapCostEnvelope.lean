/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OrderedRotationTrapCostEnvelope
public meta import CSLibExt.Computability.Languages.OrderedRotationTrapCostEnvelope

open RotateTrap
#guard cost 2 3 1 3 .trap == 19 && cost 2 3 1 3 .balanced == 18
