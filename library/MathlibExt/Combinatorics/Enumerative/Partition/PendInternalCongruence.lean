/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
-- Reuse the PEND series at 9n+1 and the three-dissection of Ramanujan's psi.
import all MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountTwentySevenMulAddNineteen
import Mathlib.Tactic.Abel

/-! # An internal congruence for partitions with no singly occurring even part

In the series for indices $9n+1$, separate a series in $q^3$ from the factor $\psi(q)$.
Extracting the terms with index $1$ modulo three then recovers the series for $3n+1$.
See [Sellers, Theorem 4, p. 3, proof on pp. 12–13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Sellers/sellers21.pdf#page=12).
-/

namespace MetaMathlibExt

open PowerSeries
local notation "R" => (ZMod 3)⟦X⟧

private lemma pend_slice_returns : slice 1 (slice 0 (slice 1 pendSeries)) = slice 1 pendSeries := by
  let k : Rˣ := u 2 ^ 4 / u 4 ^ 2
  have split : slice 0 (slice 1 pendSeries) = triple (k : R) * (psi : R) := by
    rw [slice_zero_one, triple_cube, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    apply congrArg Units.val
    dsimp only [k, psi]
    rw [← u_cube 2 (by decide), ← u_cube 4 (by decide)]
    apply Additive.ofMul.injective
    simp only [div_eq_mul_inv, ofMul_mul, ofMul_pow, ofMul_inv]; abel
  have nextDigit : slice 1 (psi : R) = (psiB : R) := by
    rw [psi_split, map_add, slice_triple 1 _ (by decide), slice_X 1 _ (by decide)]
    simp
  rw [split, slice_mul_triple 1 _ _ (by decide), nextDigit, slice_one, ← Units.val_mul]
  apply congrArg Units.val
  dsimp only [k, psiB]
  rw [← u_cube 6 (by decide), ← u_cube 4 (by decide), ← u_cube 2 (by decide)]
  apply Additive.ofMul.injective
  simp only [div_eq_mul_inv, ofMul_mul, ofMul_pow, ofMul_inv]; abel

/-- **Internal congruence modulo 3 for PEND partitions.** Let $\mathrm{pend}(m)$ be the number
of PEND partitions of $m$. For every natural number $n$,
$\mathrm{pend}(27n + 10) \equiv \mathrm{pend}(3n + 1) \pmod{3}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 4 (`jis-2024-24.4.7-thm-4`). -/
public theorem pendCount_internal_congruence (n : ℕ) :
    pendCount (27 * n + 10) ≡ pendCount (3 * n + 1) [MOD 3] := by
  have h := congrArg (coeff n) pend_slice_returns
  simp only [coeff_slice, pendSeries, coeff_map, coeff_mk, Int.coe_castRingHom, Int.cast_natCast]
    at h
  apply (ZMod.natCast_eq_natCast_iff _ _ 3).mp
  simpa only [show 3 * (3 * (3 * n + 1) + 0) + 1 = 27 * n + 10 by omega] using h

end MetaMathlibExt
