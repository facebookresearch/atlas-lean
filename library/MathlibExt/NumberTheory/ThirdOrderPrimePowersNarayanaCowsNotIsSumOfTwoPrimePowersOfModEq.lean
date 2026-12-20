/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NarayanaSequence
public import MathlibExt.NumberTheory.ThirdOrderPrimePowers
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Ring

/-!
# Narayana's cows numbers that are not sums of two prime powers

`narayanaCows_not_isSumOfTwoPrimePowers_of_modEq` shows that infinitely many indices $k$ have a
Narayana's cows term that is not a sum of two prime powers. In particular, every sufficiently large
$k \equiv 137042 \pmod{718391520}$ has this property. The proof uses parity and a modular covering
argument.

## References

* Baczkowski and Keener, *Third-Order Recurrence Sequences with Infinitely Many
  Terms not Equal to the Sum of Two Prime Powers*, Journal of Integer Sequences 29 (2026),
  Article 26.2.3, Theorem 7 (`jis-2026-26.2.3-thm-7`).
* The progression and covering arguments adapt the Lean proofs in
  `MathlibExt.NumberTheory.PadovanInfiniteNotSumOfTwoPrimePowers`.
-/

namespace MetaMathlibExt

namespace narayanaCows_not_isSumOfTwoPrimePowers

private abbrev firstIndex : ℕ := 137042
private abbrev progressionStep : ℕ := 718391520

/-- Advance the triple of consecutive terms by one step modulo `m`. -/
private def step (m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.2.1, s.2.2, (s.2.2 + s.1) % m)

private def state (m n : ℕ) : ℕ × ℕ × ℕ :=
  (step m)^[n] (0, 1 % m, 1 % m)

/-- Recurrence of Narayana's cows sequence at `n + 3`. -/
private theorem narayanaCowsSequence_add_three (n : ℕ) :
    narayanaCowsSequence (n + 3) =
      narayanaCowsSequence (n + 2) + narayanaCowsSequence n := rfl

private theorem state_eq (m n : ℕ) :
    state m n = (narayanaCowsSequence n % m, narayanaCowsSequence (n + 1) % m,
      narayanaCowsSequence (n + 2) % m) := by
  induction n with
  | zero => simp [state, narayanaCowsSequence]
  | succ n ih =>
    rw [state, Function.iterate_succ_apply']
    change step m (state m n) = _
    simp only [ih, step, show n + 1 + 2 = n + 3 by omega, narayanaCowsSequence_add_three,
      ← Nat.add_mod]

/-- A return to the initial state modulo `m` certifies the corresponding
residue at every index of the progression. -/
private theorem progression_modEq (t m period r : ℕ) (hdiv : period ∣ progressionStep)
    (hperiod : state m period = state m 0) (hr : (state m (firstIndex % period)).1 = r)
    (hlt : r < m) : narayanaCowsSequence (firstIndex + t * progressionStep) ≡ r [MOD m] := by
  obtain ⟨q, hq⟩ := hdiv
  have hindex :
      firstIndex + t * progressionStep =
        firstIndex % period + period * (firstIndex / period + t * q) := by
    rw [hq]
    conv_lhs => rw [← Nat.mod_add_div firstIndex period]
    ring
  have hfixed : (step m)^[period] (state m 0) = state m 0 := hperiod
  have hs : state m (firstIndex + t * progressionStep) = state m (firstIndex % period) := by
    rw [hindex, state, Function.iterate_add_apply, Function.iterate_mul]
    exact congrArg ((step m)^[firstIndex % period]) (Function.iterate_fixed hfixed _)
  have h := congrArg Prod.fst (state_eq m (firstIndex + t * progressionStep))
  rw [hs, hr] at h
  change narayanaCowsSequence (firstIndex + t * progressionStep) % m = r % m
  rw [Nat.mod_eq_of_lt hlt]
  exact h.symm

private abbrev oddModuli : List ℕ := [3, 7, 13, 85, 241]
private abbrev oddModulus : ℕ := oddModuli.prod
private abbrev residue : ℕ := 2554843

set_option maxRecDepth 1000000 in
private theorem state_period_85 : state 85 8928 = state 85 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
private theorem state_period_241 : state 241 9680 = state 241 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
private theorem progression_odd_modulus (t : ℕ) :
    narayanaCowsSequence (firstIndex + t * progressionStep) ≡ residue [MOD oddModulus] := by
  have h (m : ℕ) (hm : m ∈ oddModuli) :
      narayanaCowsSequence (firstIndex + t * progressionStep) ≡ residue [MOD m] := by
    simp only [oddModuli, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact progression_modEq t 3 8 1 (by decide) (by decide) (by decide) (by decide)
    · exact progression_modEq t 7 57 4 (by decide) (by decide) (by decide) (by decide)
    · exact progression_modEq t 13 168 5 (by decide) (by decide) (by decide) (by decide)
    · exact progression_modEq t 85 8928 83 (by decide) state_period_85 (by decide) (by decide)
    · exact progression_modEq t 241 9680 2 (by decide) state_period_241 (by decide) (by decide)
  have hcoprime : oddModuli.Pairwise Nat.Coprime := by decide
  have combined :=
    (Nat.modEq_list_map_prod_iff (s := id) hcoprime).mpr h
  simpa only [List.map_id] using combined

/-- For each possible exponent of 2 modulo 24, one row forces a divisor of
the other prime power and rules out powers of that prime modulo a second modulus.
The last entry in each row is the period of that prime's powers modulo the second modulus. -/
private theorem covering :
    ∀ i : Fin 24, ∃ row ∈ [(3, 7, 6), (3, 13, 3), (5, 7, 6), (5, 13, 4), (7, 3, 1),
        (13, 3, 1), (17, 15, 4), (241, 3, 1)],
      let (p, m, period) := row
      p.Prime ∧ p ∣ oddModulus ∧ residue ≡ 2 ^ (i : ℕ) [MOD p] ∧
      m ∣ oddModulus ∧ 0 < period ∧ p ^ period ≡ 1 [MOD m] ∧
      ∀ j : Fin period, ¬ residue ≡ 2 ^ (i : ℕ) + p ^ (j : ℕ) [MOD m] := by
  decide +kernel

/-- A natural number that is odd and congruent to the progression residue modulo the odd
modulus is not a sum of two prime powers, even allowing exponent zero. -/
private theorem not_isSumOfTwoPrimePowers_of_residues {n : ℕ}
    (h2 : n ≡ 1 [MOD 2]) (hmod : n ≡ residue [MOD oddModulus]) :
    ¬ IsSumOfTwoPrimePowers (n : ℤ) := by
  intro h
  obtain ⟨p, q, a, b, hp, hq, heq⟩ := h.exists_nat_eq_add_pow
  subst n
  rcases hp.eq_two_or_odd with rfl | hoddP
  · -- Reduce the power of two modulo 24, read off the covering row for its
    -- exponent, and rule out the forced prime's powers modulo the row's modulus.
    have ha : 2 ^ a ≡ 2 ^ (a % 24) [MOD oddModulus] := by
      calc
        2 ^ a = 2 ^ (a % 24 + 24 * (a / 24)) :=
          congrArg (2 ^ ·) (Nat.mod_add_div a 24).symm
        _ = 2 ^ (a % 24) * (2 ^ 24) ^ (a / 24) := by rw [pow_add, pow_mul]
        _ ≡ 2 ^ (a % 24) [MOD oddModulus] := by
          simpa using (((by decide : 2 ^ 24 ≡ 1 [MOD oddModulus]).pow (a / 24)).mul_left
            (2 ^ (a % 24)))
    let i : Fin 24 := ⟨a % 24, Nat.mod_lt _ (by decide)⟩
    obtain ⟨⟨P, m, period⟩, _, hP, hPdvd, hr, hmdvd, hpos, hcycle, hex⟩ := covering i
    have hz : 2 ^ a + q ^ b ≡ 2 ^ a + 0 [MOD P] := by
      simpa only [add_zero] using ((hmod.of_dvd hPdvd).trans hr).trans (ha.of_dvd hPdvd).symm
    have hprime_eq := Nat.prime_eq_prime_of_dvd_pow hP hq
      (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ hz))
    subst q
    have hb : P ^ b ≡ P ^ (b % period) [MOD m] := by
      calc
        P ^ b = P ^ (b % period + period * (b / period)) :=
          congrArg (P ^ ·) (Nat.mod_add_div b period).symm
        _ = P ^ (b % period) * (P ^ period) ^ (b / period) := by rw [pow_add, pow_mul]
        _ ≡ P ^ (b % period) [MOD m] := by
          simpa using ((hcycle.pow (b / period)).mul_left (P ^ (b % period)))
    let j : Fin period := ⟨b % period, Nat.mod_lt _ hpos⟩
    exact hex j ((hmod.of_dvd hmdvd).symm.trans ((ha.of_dvd hmdvd).add hb))
  rcases hq.eq_two_or_odd with rfl | hoddQ
  · -- Same exclusion with the two prime powers swapped.
    rw [add_comm] at hmod
    have ha : 2 ^ b ≡ 2 ^ (b % 24) [MOD oddModulus] := by
      calc
        2 ^ b = 2 ^ (b % 24 + 24 * (b / 24)) :=
          congrArg (2 ^ ·) (Nat.mod_add_div b 24).symm
        _ = 2 ^ (b % 24) * (2 ^ 24) ^ (b / 24) := by rw [pow_add, pow_mul]
        _ ≡ 2 ^ (b % 24) [MOD oddModulus] := by
          simpa using (((by decide : 2 ^ 24 ≡ 1 [MOD oddModulus]).pow (b / 24)).mul_left
            (2 ^ (b % 24)))
    let i : Fin 24 := ⟨b % 24, Nat.mod_lt _ (by decide)⟩
    obtain ⟨⟨P, m, period⟩, _, hP, hPdvd, hr, hmdvd, hpos, hcycle, hex⟩ := covering i
    have hz : 2 ^ b + p ^ a ≡ 2 ^ b + 0 [MOD P] := by
      simpa only [add_zero] using ((hmod.of_dvd hPdvd).trans hr).trans (ha.of_dvd hPdvd).symm
    have hprime_eq := Nat.prime_eq_prime_of_dvd_pow hP hp
      (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ hz))
    subst p
    have hb : P ^ a ≡ P ^ (a % period) [MOD m] := by
      calc
        P ^ a = P ^ (a % period + period * (a / period)) :=
          congrArg (P ^ ·) (Nat.mod_add_div a period).symm
        _ = P ^ (a % period) * (P ^ period) ^ (a / period) := by rw [pow_add, pow_mul]
        _ ≡ P ^ (a % period) [MOD m] := by
          simpa using ((hcycle.pow (a / period)).mul_left (P ^ (a % period)))
    let j : Fin period := ⟨a % period, Nat.mod_lt _ hpos⟩
    exact hex j ((hmod.of_dvd hmdvd).symm.trans ((ha.of_dvd hmdvd).add hb))
  have hp' : p ≡ 1 [MOD 2] := hoddP
  have hq' : q ≡ 1 [MOD 2] := hoddQ
  have heven := ((hp'.pow a).add (hq'.pow b)).symm.trans h2
  simp only [one_pow] at heven
  exact absurd heven (by decide)

end narayanaCows_not_isSumOfTwoPrimePowers

open narayanaCows_not_isSumOfTwoPrimePowers in
/-- **Narayana's cows numbers that are not sums of two prime powers.**
Let $(N_n)_{n \ge 0}$ be Narayana's cows sequence, given by $N_0 = 0$, $N_1 = N_2 = 1$ and
$N_{n+3} = N_{n+2} + N_n$. The following holds: there are infinitely many $k \in \mathbb{N}$ such
that $N_k$ is not a sum of two prime powers, and moreover there is $K \in \mathbb{N}$ such that for
every $k \ge K$ with

$$k \equiv 137042 \pmod{718391520},$$

$N_k$ is not a sum of two prime powers.

An integer $n$ is a sum of two prime powers if $n = p^a + q^b$ for some primes $p, q$ and some
$a, b \in \mathbb{N}$; since exponents may be $0$, the number $1 = p^0$ counts as a prime power.

Source: Baczkowski and Keener, *Third-Order Recurrence Sequences with Infinitely Many Terms not
Equal to the Sum of Two Prime Powers*, Journal of Integer Sequences 29 (2026), Article 26.2.3,
Theorem 7. -/
public theorem narayanaCows_not_isSumOfTwoPrimePowers_of_modEq :
    Set.Infinite {k : ℕ | ¬ IsSumOfTwoPrimePowers (narayanaCowsSequence k : ℤ)} ∧
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → k ≡ 137042 [MOD 718391520] →
        ¬ IsSumOfTwoPrimePowers (narayanaCowsSequence k : ℤ) := by
  have core : ∀ t : ℕ, ¬ IsSumOfTwoPrimePowers
      (narayanaCowsSequence (firstIndex + t * progressionStep) : ℤ) := fun t =>
    not_isSumOfTwoPrimePowers_of_residues
      (progression_modEq t 2 7 1 (by decide) (by decide) (by decide) (by decide))
      (progression_odd_modulus t)
  refine ⟨?_, firstIndex, ?_⟩
  · apply Set.infinite_of_injective_forall_mem (f := fun t => firstIndex + t * progressionStep)
    · intro t s h
      exact Nat.mul_right_cancel (by decide) (Nat.add_left_cancel h)
    · exact core
  · intro k hk hclass
    obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add hk).mp hclass.symm
    rw [Nat.mul_comm 718391520 t]
    exact core t

end MetaMathlibExt
