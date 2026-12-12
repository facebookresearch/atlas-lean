/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseLeafFarnessMassObservability
public meta import CSLibExt.Computability.Languages.ParseLeafFarnessMassObservability

open LeafFarness
#guard distance (fun e : Bool => ({e} : Finset Bool)) (fun _ => 3) true false == 6
