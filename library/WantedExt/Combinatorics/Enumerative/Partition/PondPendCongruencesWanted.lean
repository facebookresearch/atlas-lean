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
public import MathlibExt.Combinatorics.Enumerative.Partition.FourthEulerThreeDissection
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

end

end MetaMathlibExt
