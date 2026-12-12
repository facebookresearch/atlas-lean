/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ReadOncePairDistanceEnumerator
public meta import MathlibExt.Complexity.ReadOncePairDistanceEnumerator

open PairShell BinaryTree
private def t : PairShell.Tree := node (· && ·) nil nil
#guard measure t ((true,false),(true,true)) == ((true,false),1)
#guard measure t ((false,true),(true,false)) == ((false,false),2)
example : (entry t (true,false)).coeff 1=2 := ((census t).1 (true,false) 1).trans (by decide)
