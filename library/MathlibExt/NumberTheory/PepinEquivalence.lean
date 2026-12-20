/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Pépin's equivalence for Fermat numbers of positive index

## References

* J. M. Grau and A. M. Oller-Marcén, *A primality test for $Kp^n+1$ numbers*, Theorem 1.
-/

namespace Nat

/-- **Pépin's fixed-base test.** For $n>0$, the Fermat number $F_n$ is prime if and only if
$3^{(F_n-1)/2}\equiv-1\pmod{F_n}$. The index zero is excluded because $F_0=3$.

Source: J. M. Grau and A. M. Oller-Marcén, [*A primality test for $Kp^n+1$ numbers*](https://arxiv.org/pdf/1011.4836v3), Theorem 1, p. 1. The source states $n>1$; the case $n=1$ is derived here. -/
public theorem fermatNumber_prime_iff_pepin {n : ℕ} (hn : 0 < n) :
    (fermatNumber n).Prime ↔ (3 : ZMod (fermatNumber n)) ^ ((fermatNumber n - 1) / 2) = -1 := by
  refine ⟨fun hp => ?_, pepin_primality' n⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let F := fermatNumber (k + 1)
  have : Fact F.Prime := ⟨hp⟩
  have hf : F = 4 ^ (2 ^ k) + 1 := by
    dsimp [F, fermatNumber]; rw [pow_succ', pow_mul]; rfl
  have h4 : F % 4 = 1 := by
    have hd : 4 ∣ 4 ^ (2 ^ k) := dvd_pow_self _ (pow_ne_zero _ (by decide))
    rw [hf, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
  have h3 : F % 3 = 2 := by
    have h := ((show 4 ≡ 1 [MOD 3] by decide).pow (2 ^ k)).add_right 1
    simpa only [hf, Nat.ModEq, one_pow, Nat.reduceAdd, Nat.reduceMod] using h
  have hl : legendreSym F 3 = -1 := by
    change legendreSym F ((3 : ℕ) : ℤ) = -1
    rw [← legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : 3 ≠ 2), legendreSym.mod]
    norm_cast
    rw [h3]
    norm_num
  change (3 : ZMod F) ^ ((F - 1) / 2) = -1
  rw [show (F - 1) / 2 = F / 2 by omega]
  simpa only [hl, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using (legendreSym.eq_pow F 3).symm

end Nat
