/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseOrientationInversionEnumerator
public meta import CSLibExt.Computability.Languages.ParseOrientationInversionEnumerator

open LeafFlip FreeMagma
#guard [3,1,2,1].inversionCount == 4
#guard word (.mul (.of 3) (.of 1)) (true,(),()) == [1,3]
#guard gen 2 (.mul (.of 3) (.of 1)) == 3
#guard wins (.mul (.of 1) (.of 1)) == 2
#guard wins (.mul (.of 3) (.of 1)) == 1
