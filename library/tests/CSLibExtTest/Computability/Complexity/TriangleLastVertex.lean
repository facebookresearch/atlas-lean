/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.TriangleLastVertex
public meta import CSLibExt.Computability.Complexity.TriangleLastVertex

open TriangleScan
#guard report (fun _ _ => true) 4 == [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
#guard report (fun i j => (i+j)%2 == 1) 8 == []
#guard (candidates 2).isEmpty
