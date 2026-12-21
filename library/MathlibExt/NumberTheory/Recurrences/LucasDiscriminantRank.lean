/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumComplete

/-!
# Lucas ranks at powers of odd primes dividing the discriminant

We derive the ranks from `lucasRankOfAppearance_properties`: the exact power of $p$ dividing
$U_p$ determines the last exponent at which the rank is still $p$.
-/

namespace MetaMathlibExt.LucasUniform

private theorem rank_pow_of_exact_dvd (L : LucasSequenceParams) {p d : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (hq : ¬ (p : ℤ) ∣ L.q) (hD : (p : ℤ) ∣ L.p ^ 2 - 4 * L.q)
    (hd : 0 < d) (hdiv : (p : ℤ) ^ d ∣ lucasU L p)
    (hnext : ¬ (p : ℤ) ^ (d + 1) ∣ lucasU L p) (i : ℕ) (hi : 1 ≤ i) :
    lucasRankOfAppearance L (p ^ i) = p ^ (i - d + 1) := by
  obtain ⟨hcrit, -, hrank, -, hlift, -⟩ := lucasRankOfAppearance_properties L
  have hr := hrank p hp hD hq
  rw [← Nat.cast_pow] at hdiv hnext
  have hbase : lucasRankOfAppearance L (p ^ d) = lucasRankOfAppearance L p := by
    refine le_antisymm ?_ ?_
    · rw [hr]
      exact lucasRankOfAppearance_le_of_dvd L hp.pos hdiv
    · obtain ⟨hpos, hmin⟩ := lucasRankOfAppearance_spec L ⟨p, hp.pos, hdiv⟩
      rw [Nat.cast_pow] at hmin
      exact lucasRankOfAppearance_le_of_dvd L hpos ((dvd_pow_self _ hd.ne').trans hmin)
  have hne : lucasRankOfAppearance L (p ^ (d + 1)) ≠ lucasRankOfAppearance L p := by
    intro heq
    have hc := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hq
    apply hnext
    apply (hcrit _ p (pow_pos hp.pos _) hp.pos ?_).mpr (dvd_of_eq (heq.trans hr))
    rw [Nat.cast_pow]
    exact Int.isCoprime_iff_gcd_eq_one.mp hc.pow_left
  rw [hlift p d hp h2 hq hbase hne i hi, hr, pow_succ]

/-- Let $U(P,Q)$ be a Lucas sequence with integer parameters, $Q \ne 0$, and let $p$ be a
prime dividing $P^2 - 4Q$ but not $Q$. If $p \ge 5$ or if $p = 3$ and $9 \nmid P^2 - Q$, then
for each $i \ge 1$ the least positive index $n$ with $p^i \mid U_n$ is $p^i$.

Source: derived here from the rank properties and the congruence for $U_p$ modulo $p^2$. -/
public theorem rank_odd (L : LucasSequenceParams) (p : ℕ) (hp : p.Prime)
    (hq : ¬ (p : ℤ) ∣ L.q) (hD : (p : ℤ) ∣ L.p ^ 2 - 4 * L.q)
    (hgood : 5 ≤ p ∨ (p = 3 ∧ ¬ (9 : ℤ) ∣ L.p ^ 2 - L.q)) (i : ℕ) (hi : 1 ≤ i) :
    lucasRankOfAppearance L (p ^ i) = p ^ i := by
  have h2 : p ≠ 2 := by omega
  obtain ⟨hcrit, -, hrank, -⟩ := lucasRankOfAppearance_properties L
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hc := Int.isCoprime_iff_gcd_eq_one.mp (hpZ.coprime_iff_not_dvd.mpr hq)
  have hiff (s : ℕ) (hs : 0 < s) : (p : ℤ) ∣ lucasU L s ↔ p ∣ s := by
    rw [hcrit p s hp.pos hs hc, hrank p hp hD hq]
  have hsq : ¬ (p : ℤ) ^ 2 ∣ lucasU L p := by
    rcases hgood with h5 | ⟨rfl, h9⟩
    · intro h
      have hmod := two_pow_mul_lucasU_prime_modEq_sq L hp hD (.inl h5)
      have hmul := hmod.dvd_iff.mp (dvd_mul_of_dvd_right h _)
      rw [sq, mul_dvd_mul_iff_left hpZ.ne_zero] at hmul
      have hP := hpZ.dvd_of_dvd_pow hmul
      rw [← lucasU_two L, hiff 2 (by decide), Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] at hP
      exact h2 hP
    · rw [lucasU_three]
      exact h9
  have hdiv := (hiff p hp.pos).mpr (dvd_refl p)
  simpa only [Nat.sub_add_cancel hi] using
    rank_pow_of_exact_dvd L hp h2 hq hD Nat.one_pos (by rwa [pow_one]) hsq i hi

/-- Let $U(P,Q)$ be a Lucas sequence with integer parameters, $Q \ne 0$, $3 \nmid Q$ and
$3 \mid P^2 - 4Q$. If $d = v_3(P^2 - Q) \ge 2$, with $v_3(0) = 0$, then for every $i \ge 1$
the least positive index $n$ with $3^i \mid U_n$ is $3^{\max(i+1-d,1)}$.

Source: derived here from the rank properties and $U_3 = P^2 - Q$. -/
public theorem rank_three (L : LucasSequenceParams) (hq : ¬ (3 : ℤ) ∣ L.q)
    (hD : (3 : ℤ) ∣ L.p ^ 2 - 4 * L.q) (d : ℕ) (hd : 2 ≤ d)
    (hv : padicValInt 3 (L.p ^ 2 - L.q) = d) (i : ℕ) (hi : 1 ≤ i) :
    lucasRankOfAppearance L (3 ^ i) = 3 ^ max (i + 1 - d) 1 := by
  have hzero : L.p ^ 2 - L.q ≠ 0 := by
    intro h
    rw [h, padicValInt.zero] at hv
    omega
  rw [show max (i + 1 - d) 1 = i - d + 1 by omega]
  refine rank_pow_of_exact_dvd L Nat.prime_three (by decide) hq hD (by omega) ?_ ?_ i hi
  · rw [lucasU_three, ← hv]
    exact padicValInt_dvd _
  · rw [lucasU_three, padicValInt_dvd_iff, hv]
    simp [hzero]

end MetaMathlibExt.LucasUniform
