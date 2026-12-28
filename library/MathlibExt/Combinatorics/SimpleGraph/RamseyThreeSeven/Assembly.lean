/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11AA
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11AB
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11AC
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11AD
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11AE
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11BA
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11BB
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11BC
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11CA
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11CB
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11CC
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11DA
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11DB
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11DC
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11EA
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11EB
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11EC
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11ED
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11F
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From11G
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.Exclude17From11
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From12AA
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From12AB
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From12AC
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From12BA
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From12BB
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.From12C
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Extensions.Exclude17From12

/-!
Complete tables assembled from the separately checked first-row partitions.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset

/-- All first-row partitions for this 11-vertex core. -/
public def case16From11A : Table #[96, 1028, 514, 272, 136, 1537, 385, 1616, 1608, 420,
    418] 5 4 2 13 c16 :=
  Table.ofParts preparedFrom11A [partFrom11AA, partFrom11AB, partFrom11AC, partFrom11AD,
    partFrom11AE] (by decide +kernel)

/-- All first-row partitions for this 11-vertex core. -/
public def case16From11B : Table #[288, 80, 136, 1284, 1154, 1089, 546, 532, 521, 1472,
    568] 5 4 2 13 c16 :=
  Table.ofParts preparedFrom11B [partFrom11BA, partFrom11BB, partFrom11BC] (by decide +kernel)

/-- All first-row partitions for this 11-vertex core. -/
public def case16From11C : Table #[384, 68, 34, 1296, 648, 1540, 1538, 1041, 521, 368,
    232] 5 4 2 13 c16 :=
  Table.ofParts preparedFrom11C [partFrom11CA, partFrom11CB, partFrom11CC] (by decide +kernel)

/-- All first-row partitions for this 11-vertex core. -/
public def case16From11D : Table #[384, 1028, 66, 1120, 800, 152, 524, 545, 1041, 1232,
    778] 5 4 2 13 c16 :=
  Table.ofParts preparedFrom11D [partFrom11DA, partFrom11DB, partFrom11DC] (by decide +kernel)

/-- All first-row partitions for this 11-vertex core. -/
public def case16From11E : Table #[514, 257, 136, 68, 800, 208, 1064, 1060, 1042, 1041,
    960] 5 4 2 14 c16 :=
  Table.ofParts preparedFrom11E [partFrom11EA, partFrom11EB, partFrom11EC,
    partFrom11ED] (by decide +kernel)

/-- All first-row partitions for this 11-vertex core. -/
public def case16From11F : Table #[640, 320, 1552, 1312, 164, 88, 1058, 1041, 522, 261,
    204] 5 4 2 13 c16 :=
  Table.ofParts preparedFrom11F [partFrom11FA, partFrom11FB, partFrom11FC] (by decide +kernel)

/-- All first-row partitions for this 11-vertex core. -/
public def case16From11G : Table #[1536, 1296, 1160, 580, 546, 208, 296, 292, 194, 25,
    7] 5 4 2 13 c16 :=
  Table.ofParts preparedFrom11G [partFrom11GA, partFrom11GB] (by decide +kernel)

/-- All first-row partitions for this 11-vertex core. -/
public def case17From11E : Table #[514, 257, 136, 68, 800, 208, 1064, 1060, 1042, 1041,
    960] 5 5 3 19 [] :=
  Table.ofParts preparedExclude17From11 [partExclude17From11A, partExclude17From11B]
    (by decide +kernel)

/-- All first-row partitions for this 12-vertex core. -/
public def case16From12A : Table #[2178, 1089, 656, 608, 2084, 1048, 266, 261, 3264, 3084, 802,
    785] 5 3 2 10 c16 :=
  Table.ofParts preparedFrom12A [partFrom12AA, partFrom12AB, partFrom12AC] (by decide +kernel)

/-- All first-row partitions for this 12-vertex core. -/
public def case16From12B : Table #[2592, 1296, 1120, 2192, 522, 261, 2820, 1800, 226, 209, 2182,
    1097] 5 3 2 9 c16 :=
  Table.ofParts preparedFrom12B [partFrom12BA, partFrom12BB] (by decide +kernel)

/-- All first-row partitions for this 12-vertex core. -/
public def case16From12C : Table #[3104, 784, 2568, 1284, 162, 81, 928, 3152, 2122, 1094, 649,
    389] 5 3 2 9 c16 :=
  Table.ofParts preparedFrom12C [partFrom12CA, partFrom12CB] (by decide +kernel)

/-- All first-row partitions for this 12-vertex core. -/
public def case17From12A : Table #[2178, 1089, 656, 608, 2084, 1048, 266, 261, 3264, 3084, 802,
    785] 5 4 3 15 [] :=
  Table.ofParts preparedExclude17From12 [partExclude17From12A, partExclude17From12B]
    (by decide +kernel)

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
