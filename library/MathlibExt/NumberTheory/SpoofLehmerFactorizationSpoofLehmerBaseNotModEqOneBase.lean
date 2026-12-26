/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.NumberTheory.SpoofLehmerFactorization
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.NumberTheory.SpoofLehmerFactorizationSpoofLehmerBaseNotModEqOnePrime

/-!
# Bases of a spoof Lehmer factorization are not one modulo one another

If $x_1 \cdots x_r$, the spoof factorization with bases $x_1, \dots, x_r$ and all exponents one,
is a nontrivial spoof $k$-Lehmer factorization for some integer $k$, then no base is one modulo any
base, the same base included (`spoofLehmer_base_not_modEq_one_base`).
-/

namespace MetaMathlibExt

-- This combines `spoofLehmer_base_not_modEq_one_prime` (primes dividing the evaluation) with
-- `isTrivialSpoof_of_isSpoofLehmer_of_one_mem` (a base one makes the factorization trivial).
/-- **Bases of a nontrivial spoof Lehmer factorization are not $1$ modulo one another.** Let
$x_1, \dots, x_r$ be natural numbers and let $F = x_1 \cdots x_r$ be the spoof factorization with
these bases, all with exponent $1$. If $F$ is a nontrivial spoof $k$-Lehmer factorization for some
integer $k$, then $x_i \not\equiv 1 \pmod{x_j}$ for all $i$ and $j$, including $i = j$.

Source: Grant Molnar and Guntas Singh, *Spoof Lehmer Factorizations*, INTEGERS 26 (2026),
Article A33, Corollary 1 (`integers-2026-A33-cor-1`). -/
public theorem spoofLehmer_base_not_modEq_one_base (x : Multiset ℕ) (k : ℤ)
    (hL : IsSpoofLehmer k (spoofOfBases x))
    (hnt : ¬ IsTrivialSpoof (spoofOfBases x)) :
    ∀ a ∈ x, ∀ b ∈ x, ¬ a ≡ 1 [MOD b] := by
  intro a ha b hb hab
  have hmem (c : ℕ) (hc : c ∈ x) : (c, 1) ∈ spoofOfBases x := Multiset.mem_map_of_mem _ hc
  -- A base equal to `1` would make the factorization trivial, so `b ≠ 1`.
  have hb1 : b ≠ 1 := fun h1 =>
    hnt (isTrivialSpoof_of_isSpoofLehmer_of_one_mem _ ⟨k, hL⟩ ⟨(b, 1), hmem b hb, h1⟩)
  -- A prime factor `p` of `b` divides the evaluation, and `a ≡ 1` modulo `p`.
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb1
  have hbeval : (b : ℤ) ∣ spoofEval (spoofOfBases x) := by
    unfold spoofEval
    simpa using Multiset.dvd_prod
      (Multiset.mem_map_of_mem (fun q : ℕ × ℕ => (q.1 : ℤ) ^ q.2) (hmem b hb))
  have hpeval : (p : ℤ) ∣ spoofEval (spoofOfBases x) :=
    (Int.natCast_dvd_natCast.mpr hpb).trans hbeval
  exact (spoofLehmer_base_not_modEq_one_prime x k hL hnt).1 p hp hpeval a ha (hab.of_dvd hpb)

end MetaMathlibExt
