/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.PendInternalCongruence
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesQEulerProductPowPrimePowCongruence
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountCongruences
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountInfiniteFamily
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountTwentySevenMulAddNineteen
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1F4Dissection
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesOneDivF1F2Dissection
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF3CubeDivF1Sub

/-!
# Congruences for POND and PEND partitions

Statements from James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).

A POND partition is an integer partition in which the odd parts cannot be distinct: every
odd part that occurs has multiplicity at least `2`; even parts are unrestricted. A PEND
partition is defined in the same way with the roles of odd and even parts exchanged.
The paper's shorthand `f_k = (q^k; q^k)_∞ = ∏_{m ≥ 1} (1 - q^{k m})` is `qEulerProduct k`,
written `𝔣 k` below. Quotients of `f_k` in the paper are stated with denominators cleared.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

-- For the internal congruence used in this family, see `PendInternalCongruence`.

/-- **3-dissection of $f_4 / f_1$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_3^4 f_4 f_{18}^2 f_{36}^2 = f_1 f_3 f_{12} f_{18}^6 + q f_1 f_6^2 f_9^3 f_{36}^3 +
2 q^2 f_1 f_3 f_6 f_{18}^3 f_{36}^3$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_3^4 f_{18}^2 f_{36}^2$ shows that this is equivalent to
$f_4 / f_1 = f_{12} f_{18}^4 / (f_3^3 f_{36}^2) + q f_6^2 f_9^3 f_{36} / (f_3^4 f_{18}^2) +
2 q^2 f_6 f_{18} f_{36} / f_3^3$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 13 (`jis-2024-24.4.7-lem-13`). -/
public theorem_wanted f4_div_f1_dissection :
    𝔣 3 ^ 4 * 𝔣 4 * 𝔣 18 ^ 2 * 𝔣 36 ^ 2 =
      𝔣 1 * 𝔣 3 * 𝔣 12 * 𝔣 18 ^ 6
      + X * 𝔣 1 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 36 ^ 3
      + 2 * X ^ 2 * 𝔣 1 * 𝔣 3 * 𝔣 6 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3

end

end MetaMathlibExt
