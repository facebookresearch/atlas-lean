/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.UniformWitnessBranchMassError
public meta import MathlibExt.Complexity.UniformWitnessBranchMassError

open BranchMass
open BinaryTree (node nil)
private def fair : BinaryTree ℚ := node (1/3) nil (node (1/2) nil nil)
#guard loss fair 3 == 0
#guard budget fair == 0
#guard loss (node 0 nil nil) 2 == 2
#guard loss (uniform (node 0 nil (node 1 nil nil))) 3 == 0
