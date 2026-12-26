/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
/-
Copyright (c) 2021 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Kim Morrison, Adam Topaz, Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Standard-simplex coordinates and representable subcomplexes

Keep the original import path for the former backport from Mathlib PR #42435.
Mathlib now supplies the two `objEquiv` coordinate laws, Yoneda evaluation of a
representing isomorphism, the constant-vertex degeneracy law, and
`SSet.Subcomplex.ofSimplexRepresentableBy` with its three identity and inclusion laws.
-/
