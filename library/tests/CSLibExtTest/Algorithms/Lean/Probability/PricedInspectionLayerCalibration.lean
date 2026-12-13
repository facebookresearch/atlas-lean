/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.PricedInspectionLayerCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.PricedInspectionLayerCalibration

open PriceSwap Finset
#guard bill (fun b : Bool => if b then 3 else 1) (fun S => if S=∅ then 1 else 0) ∅ [true,false] == 3
