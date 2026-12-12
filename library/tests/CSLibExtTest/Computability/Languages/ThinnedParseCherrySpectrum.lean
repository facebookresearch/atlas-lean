/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ThinnedParseCherrySpectrum
public meta import CSLibExt.Computability.Languages.ThinnedParseCherrySpectrum

open CherrySpectrum
#guard AnchorClade.width (.fork (.fork .tip .tip) .tip) == 3
#guard (thin 1 (.fork (.fork .tip .tip) .tip)).2.2 == 1
