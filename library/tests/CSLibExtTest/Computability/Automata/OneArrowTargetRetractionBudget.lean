/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.OneArrowTargetRetractionBudget
public meta import CSLibExt.Computability.Automata.OneArrowTargetRetractionBudget

open ArrowImage
#guard (List.range 4).map (run [(0,1),(1,2)]) == [2,2,2,3]
