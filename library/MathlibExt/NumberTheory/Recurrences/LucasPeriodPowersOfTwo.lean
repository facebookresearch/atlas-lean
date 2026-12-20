/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
import Mathlib.RingTheory.Coprime.Lemmas
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo

/-!
# Parity of Lucas sums and returns modulo powers of two

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, pp. 1–41,
  Theorem 2.14 (p. 22). The return lift uses the doubling identities in Lemma 1.1 (pp. 3–4).
  <https://math.colgate.edu/~integers/y36/y36.pdf>
-/

namespace MetaMathlibExt

-- Each successive pair contributes one odd term and one even term.
private theorem sum_pairs_mod_two (L : LucasSequenceParams) (hp : Even L.p) (hq : Odd L.q)
    (t : ℕ) : (∑ i ∈ Finset.Icc 1 (2 * t), lucasU L i) ≡ (t : ℤ) [ZMOD 2] := by
  have hq₂ : ¬ (2 : ℤ) ∣ L.q := by obtain ⟨b, hb⟩ := hq; omega
  have hg : ¬ 2 ∣ Int.gcd L.p L.q := fun h =>
    hq₂ ((Int.ofNat_dvd.mpr h).trans (Int.gcd_dvd_right ..))
  have hpar := ((lucasU_mod_two L hg).2.2.1 hp hq).1
  induction t with
  | zero => simp [Int.ModEq]
  | succ t ih =>
    have hodd : ¬ (2 : ℤ) ∣ lucasU L (2 * t + 1) := fun h => by
      have := (hpar _).mp h
      omega
    have heven : (2 : ℤ) ∣ lucasU L (2 * t + 2) := (hpar _).mpr (by omega)
    have h₁ : lucasU L (2 * t + 1) ≡ 1 [ZMOD 2] := by change _ % 2 = 1; omega
    have h₂ := Int.modEq_zero_iff_dvd.mpr heven
    rw [Nat.mul_succ, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Nat.cast_succ]
    simpa only [add_zero] using (ih.add h₁).add h₂

private theorem two_dvd_lucasV (L : LucasSequenceParams) (hp : Even L.p) (n : ℕ) :
    2 ∣ lucasV L n := by
  induction n using Nat.twoStepInduction with
  | zero => exact dvd_refl 2
  | one => exact even_iff_two_dvd.mp hp
  | more n h₀ h₁ =>
    exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₀ _)

/-- **Doubling a Lucas return modulo a power of two.** Let $U$ be the Lucas sequence with even
$P$ and nonzero $Q$. For natural numbers $n,k$, if $(U_n,U_{n+1})$ is congruent to $(0,1)$
modulo $2^{k+1}$, then $(U_{2n},U_{2n+1})$ is congruent to $(0,1)$ modulo $2^{k+2}$. -/
public theorem lucasU_double_return_two_pow (L : LucasSequenceParams) (hp : Even L.p) {n k : ℕ}
    (hreturn : (2 : ℤ) ^ (k + 1) ∣ lucasU L n ∧ (2 : ℤ) ^ (k + 1) ∣ lucasU L (n + 1) - 1) :
    (2 : ℤ) ^ (k + 2) ∣ lucasU L (2 * n) ∧ (2 : ℤ) ^ (k + 2) ∣ lucasU L (2 * n + 1) - 1 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hreturn
  have hb' : lucasU L (n + 1) = 1 + 2 ^ (k + 1) * b := by omega
  obtain ⟨hd, ho, -⟩ := lucasU_two_mul_and_lucasU_dvd L
  rw [hd n, ho n, pow_succ (2 : ℤ) (k + 1)]
  constructor
  · exact mul_dvd_mul ⟨a, ha⟩ (two_dvd_lucasV L hp n)
  · refine ⟨b + 2 ^ k * (b ^ 2 - L.q * a ^ 2), ?_⟩
    rw [ha, hb', pow_succ' (2 : ℤ) k]
    ring

private theorem pow_two_return (L : LucasSequenceParams) (hp : Even L.p) (hq : Odd L.q) (k : ℕ) :
    (2 : ℤ) ^ (k + 1) ∣ lucasU L (2 ^ (k + 1)) ∧
      (2 : ℤ) ^ (k + 1) ∣ lucasU L (2 ^ (k + 1) + 1) - 1 := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, lucasU, mul_one, mul_zero, sub_zero]
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨⟨a, by omega⟩, ⟨2 * a ^ 2 - b - 1, by rw [ha, hb]; ring⟩⟩
  | succ k ih =>
    simpa only [pow_succ' (2 : ℕ) (k + 1)] using lucasU_double_return_two_pow L hp ih

-- The recurrence argument also holds without the source's nondegeneracy hypothesis.
set_option linter.unusedVariables false in
/-- **Lucas sums and powers of two for even $P$ and odd $Q$.** Let $U$ be the Lucas sequence
$U_0 = 0$, $U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$ with $(P, Q)$ nondegenerate, $P$ even and
$Q$ odd, and let $S$ be the set of positive integers $m$ coprime to $Q$ such that the period of
$U$ modulo $m$ divides $m$. If $n \equiv 2 \pmod 4$, then $U_1 + \cdots + U_n$ is odd and not
divisible by $n$. For every $k \ge 0$, $2^k$ is the least element of $S$ divisible by $2^k$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.14
(`integers-2024-A36-thm-2-14`). -/
public theorem lucasU_sum_odd_of_even_p (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : Even params.p) (hq : Odd params.q) :
    (∀ n, n % 4 = 2 → Odd (∑ i ∈ Finset.Icc 1 n, lucasU params i) ∧
      ¬ (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i) ∧
    ∀ k, IsLeast {x | 2 ^ k ∣ x ∧ x ∈ lucasPeriodSet params} (2 ^ k) := by
  constructor
  · intro n hn
    have he : (2 : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (show 2 ∣ n by omega)
    have hs := sum_pairs_mod_two params hp hq (n / 2)
    rw [show 2 * (n / 2) = n by omega] at hs
    rw [Int.ModEq] at hs
    have ho : Odd (∑ i ∈ Finset.Icc 1 n, lucasU params i) := Int.odd_iff.mpr (by omega)
    exact ⟨ho, fun h => by have := he.trans h; rw [Int.odd_iff] at ho; omega⟩
  · intro k
    refine ⟨⟨dvd_refl _, pow_pos (by decide) _, ?_, ?_⟩, fun x hx => Nat.le_of_dvd hx.2.1 hx.1⟩
    · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hq.isCoprime_two.symm.pow_left (m := k)
    · rw [lucasUPeriod_dvd_iff, Nat.cast_pow, Nat.cast_ofNat]
      cases k with
      | zero => simp
      | succ k => exact pow_two_return params hp hq k

end MetaMathlibExt
