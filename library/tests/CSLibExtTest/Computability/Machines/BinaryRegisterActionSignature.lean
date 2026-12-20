/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.BinaryRegisterActionSignature
public meta import CSLibExt.Computability.Machines.BinaryRegisterActionSignature

open RegisterSignature
#guard run [some true,none,some false] 7 == 14
#guard run [none,some false] 7 == 6
#guard signature [some false,none] == signature []
#guard signature [none,some false] != signature []
