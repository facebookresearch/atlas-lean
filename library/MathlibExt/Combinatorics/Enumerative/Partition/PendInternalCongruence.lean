/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountTwentySevenMulAddNineteen

/-! # An internal congruence for partitions with no singly occurring even part

In the series for indices $9n+1$, separate a series in $q^3$ from the factor $\psi(q)$.
Extracting the terms with index $1$ modulo three then recovers the series for $3n+1$.
See [Sellers, Theorem 4, p. 3, proof on pp. 12–13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Sellers/sellers21.pdf#page=12).
-/

namespace MetaMathlibExt

open PowerSeries

/-- **Internal congruence modulo 3 for PEND partitions.** Let $\mathrm{pend}(m)$ be the number
of PEND partitions of $m$. For every natural number $n$,
$\mathrm{pend}(27n + 10) \equiv \mathrm{pend}(3n + 1) \pmod{3}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 4 (`jis-2024-24.4.7-thm-4`). -/
public theorem pendCount_internal_congruence (n : ℕ) :
    pendCount (27 * n + 10) ≡ pendCount (3 * n + 1) [MOD 3] := by
  obtain ⟨a, ha⟩ := pendCount_nine_mul_add_one_dissection
  have h := congrArg (coeff (3 * n + 1)) ha
  rw [coeff_mk, map_add, coeff_expand_of_not_dvd _ _ a (by omega), zero_add, ← pow_one X,
    coeff_X_pow_mul, coeff_expand_mul, coeff_mk] at h
  apply (ZMod.natCast_eq_natCast_iff _ _ 3).mp
  simpa only [show 9 * (3 * n + 1) + 1 = 27 * n + 10 by omega] using h

end MetaMathlibExt
