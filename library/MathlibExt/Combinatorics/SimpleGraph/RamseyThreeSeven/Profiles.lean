/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Coverage
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Catalogues

/-!
Disjointness profiles for admissible neighborhood rows of the classified cores.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset

/-- Compute the initial options and the capacity masks at the finitely many offsets used below. -/
@[expose] public def Prepared.ofCore (r : Array Nat) (k lo d : Nat) : Prepared r k lo d where
  rows := options (tests r k) lo
  seed := Array.ofFn (fun j : Fin (d + 1) => slackMask (tests r k) k [] j.val)
  rows_eq := rfl
  seed_eq := by intro j; simp [j.isLt]

/-- Initial state for Exclude17From11 extensions. -/
@[expose] public def preparedExclude17From11 :=
  Prepared.ofCore #[514, 257, 136, 68, 800, 208, 1064, 1060, 1042, 1041, 960] 5 3 4

/-- Initial state for Exclude17From12 extensions. -/
@[expose] public def preparedExclude17From12 :=
  Prepared.ofCore #[2178, 1089, 656, 608, 2084, 1048, 266, 261, 3264, 3084, 802, 785] 5 3 3

/-- Initial state for From11A extensions. -/
@[expose] public def preparedFrom11A :=
  Prepared.ofCore #[96, 1028, 514, 272, 136, 1537, 385, 1616, 1608, 420, 418] 5 2 3

/-- Initial state for From11B extensions. -/
@[expose] public def preparedFrom11B :=
  Prepared.ofCore #[288, 80, 136, 1284, 1154, 1089, 546, 532, 521, 1472, 568] 5 2 3

/-- Initial state for From11C extensions. -/
@[expose] public def preparedFrom11C :=
  Prepared.ofCore #[384, 68, 34, 1296, 648, 1540, 1538, 1041, 521, 368, 232] 5 2 3

/-- Initial state for From11D extensions. -/
@[expose] public def preparedFrom11D :=
  Prepared.ofCore #[384, 1028, 66, 1120, 800, 152, 524, 545, 1041, 1232, 778] 5 2 3

/-- Initial state for From11E extensions. -/
@[expose] public def preparedFrom11E :=
  Prepared.ofCore #[514, 257, 136, 68, 800, 208, 1064, 1060, 1042, 1041, 960] 5 2 3

/-- Initial state for From11F extensions. -/
@[expose] public def preparedFrom11F :=
  Prepared.ofCore #[640, 320, 1552, 1312, 164, 88, 1058, 1041, 522, 261, 204] 5 2 3

/-- Initial state for From11G extensions. -/
@[expose] public def preparedFrom11G :=
  Prepared.ofCore #[1536, 1296, 1160, 580, 546, 208, 296, 292, 194, 25, 7] 5 2 3

/-- Initial state for From12A extensions. -/
@[expose] public def preparedFrom12A :=
  Prepared.ofCore #[2178, 1089, 656, 608, 2084, 1048, 266, 261, 3264, 3084, 802, 785] 5 2 2

/-- Initial state for From12B extensions. -/
@[expose] public def preparedFrom12B :=
  Prepared.ofCore #[2592, 1296, 1120, 2192, 522, 261, 2820, 1800, 226, 209, 2182, 1097] 5 2 2

/-- Initial state for From12C extensions. -/
@[expose] public def preparedFrom12C :=
  Prepared.ofCore #[3104, 784, 2568, 1284, 162, 81, 928, 3152, 2122, 1094, 649, 389] 5 2 2

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
