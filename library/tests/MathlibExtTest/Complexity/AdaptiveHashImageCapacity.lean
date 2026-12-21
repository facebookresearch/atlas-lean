/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AdaptiveHashImageCapacity
public meta import MathlibExt.Complexity.AdaptiveHashImageCapacity

open HashCapacity
#guard capacity (fun i => i%3) (Finset.range 10) {0} == 4
#guard capacity (fun i => i%3) (Finset.range 10) {0,2} == 7
#guard capacity (fun i => i%3) (Finset.range 10) ∅ == 0
