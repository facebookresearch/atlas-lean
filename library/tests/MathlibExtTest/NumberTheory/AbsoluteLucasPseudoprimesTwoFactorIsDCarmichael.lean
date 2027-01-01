/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesTwoFactorIsDCarmichael
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for two-prime-factor $D$-Carmichael numbers

The instances below are derived here from the statement of `twoFactor_isDCarmichael`, under the
stated prime $k$-tuples conjecture: $323 = 17 \cdot 19$ is the $5$-Carmichael number
$(10x + 7)(10x + 9)$ at $x = 1$, the forms $5x + 17$ and $5x + 19$ make a universal $5$-form with
signs $-1, 1$, and their values $107$ and $109$ at $x = 18$ give the primary $5$-Carmichael number
$11663$.
-/

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory
namespace AbsoluteLucasPseudoprimesTwoFactorIsDCarmichael

/-- The prime $k$-tuples hypothesis in the form used by the theorem. -/
private def PrimeTuples : Prop :=
  ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
    {x : ℕ | ∀ ab ∈ l,
      0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite

/-- $323 = 17 \cdot 19$ is $5$-Carmichael, at $x = 1$ of the characterization. -/
private theorem isDCarmichael_five_323 (hk : PrimeTuples) : IsDCarmichael 5 323 :=
  (((twoFactor_isDCarmichael (D := 5) hk).2 323).mpr
    ⟨1, le_rfl, by norm_num, by norm_num, by norm_num⟩).1

-- The number $323$ has exactly two prime factors.
example (hk : PrimeTuples) : (323 : ℕ).primeFactorsList.length = 2 :=
  (((twoFactor_isDCarmichael (D := 5) hk).2 323).mpr
    ⟨1, le_rfl, by norm_num, by norm_num, by norm_num⟩).2

-- The forms $5x + 17$ and $5x + 19$ make a universal $5$-form with signs $-1, 1$.
example (hk : PrimeTuples) : IsUniversalLinearDForm 5 [-1, 1] [(5, 17), (5, 19)] :=
  ((twoFactor_isDCarmichael hk).1 17 19 (by norm_num) (by norm_num) (by norm_num)
    (isDCarmichael_five_323 hk)).1

-- At $x = 18$ the factors are the primes $107$ and $109$, and $107 \cdot 109 = 11663$ is
-- primary $5$-Carmichael.
example (hk : PrimeTuples) : IsPrimaryDCarmichael 5 11663 := by
  have h := ((twoFactor_isDCarmichael hk).1 17 19 (by norm_num) (by norm_num) (by norm_num)
    (isDCarmichael_five_323 hk)).2.2.1 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

-- Infinitely many primary $5$-Carmichael numbers have signs $-1, 1$.
example (hk : PrimeTuples) :
    {n : ℕ | IsPrimaryDCarmichael 5 n ∧
      n.primeFactorsList.map (fun r => jacobiSym 5 r) = [-1, 1]}.Infinite :=
  ((twoFactor_isDCarmichael hk).1 17 19 (by norm_num) (by norm_num) (by norm_num)
    (isDCarmichael_five_323 hk)).2.2.2

end AbsoluteLucasPseudoprimesTwoFactorIsDCarmichael
end MathlibExtTest.NumberTheory
