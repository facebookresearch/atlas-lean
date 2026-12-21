/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.PermutationAgreementLoadSpectrum
public meta import CSLibExt.Algorithms.Lean.Probability.PermutationAgreementLoadSpectrum

open AgreementLoads
#guard reading (fun b : Bool => b) 1 == 2
#guard reading (fun b : Bool => b) 2 == 1
#guard reading (fun _ : Bool => false) 2 == 0
