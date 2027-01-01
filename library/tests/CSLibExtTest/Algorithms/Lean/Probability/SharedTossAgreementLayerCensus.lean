/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SharedTossAgreementLayerCensus
public meta import CSLibExt.Algorithms.Lean.Probability.SharedTossAgreementLayerCensus

open Finset
#guard (powersetCard 1 (univ : Finset (Fin 3))).card == 3
#guard (powersetCard 0 (univ : Finset (Fin 3))).card == 1
