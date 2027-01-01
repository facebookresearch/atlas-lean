/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ContractedLeafParseReportCensus
public meta import CSLibExt.Computability.Languages.ContractedLeafParseReportCensus

open PruneShape TreeFrontier.Shape
example : count (fork leaf (fork leaf (fork leaf leaf))) = 1 := by decide
example : count (fork (fork leaf leaf) (fork leaf leaf)) = 2 := by decide
