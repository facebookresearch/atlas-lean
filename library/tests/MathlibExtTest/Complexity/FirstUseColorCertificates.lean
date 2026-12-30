/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FirstUseColorCertificates
public meta import MathlibExt.Complexity.FirstUseColorCertificates

open FirstColors
private def x (i : Fin 4) := i.val%2+3
#guard (List.finRange 4).map (first x) == [0,1,0,1]
#guard palette x == [(0,3),(1,4)]
