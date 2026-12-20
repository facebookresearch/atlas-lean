/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.UnguardedTripleMarking
public meta import CSLibExt.Computability.Machines.UnguardedTripleMarking

open TripleMark TripleMark.Letter
#guard pass [a,b,a,c,b,c] == none
#guard pass [a,a,b,b,c,c] == some [a,b,c]
#guard pass [a,a,b,c,b,c] == some [a,b,c]
