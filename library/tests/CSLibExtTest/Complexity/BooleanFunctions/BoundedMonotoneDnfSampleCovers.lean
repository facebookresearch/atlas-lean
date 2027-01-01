/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.BoundedMonotoneDnfSampleCovers
public meta import CSLibExt.Complexity.BooleanFunctions.BoundedMonotoneDnfSampleCovers

open SampleTerms Finset
example : Serves 1 ({{false}} : Finset (Finset Bool)) {{true},{true,false}} {true} := by
  unfold Serves; decide
example : ¬Serves 0 ({{false}} : Finset (Finset Bool)) {{true}} ∅ := by unfold Serves; decide
