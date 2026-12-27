/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.BoundedDepthTestErrorOptimum
public meta import MathlibExt.Complexity.BoundedDepthTestErrorOptimum

open QueryFit
private def o (x : Fin 3) (_ : Unit) := decide (x=2)
#guard best o (fun x => decide (x≠0)) 0 Finset.univ == 1
#guard best o (fun x => decide (x≠0)) 2 Finset.univ == 1
#guard best o (fun x => decide (x=2)) 1 Finset.univ == 0
