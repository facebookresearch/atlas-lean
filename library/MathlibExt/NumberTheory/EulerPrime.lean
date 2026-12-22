/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

/-!
# Euler primes of odd perfect numbers

Source: Dris, JIS VOL15, <https://cs.uwaterloo.ca/journals/JIS/VOL15/Dris/dris8.tex>,
SHA-256 `2dbbefa4b1d575ae9a14a4e8db3f03ad9303edb97cca2ba8e97afa06e61e89fb`.
Concept `jis_term_8a265222f4ab4cd0e9790206`, semantic concept
`jis_sem_df73e0f1e0c2e718a31e630a`.

Statement provenance for `euler_odd_perfect_form`: T. McCormack and J. Zelinsky,
*Weighted Versions of the Arithmetic-Mean-Geometric Mean Inequality and Zaremba's
Function*, arXiv:2312.11661v3, arXiv source archive SHA-256
`e3b37ff5b8d68c8411933361a4ee0d7395d98f386bb47b3ea1ba9b6fd34b67c1`,
decompressed `main.tex` SHA-256
`86b578e704fe4998f7f8013d41a6a7ebd174987e163c9008e5a65aa184d984a4`.
Around line 680 of `main.tex`, the paper states that
an odd perfect `n` has the form `n = q^s m^2` with `q` prime,
`q ≡ s ≡ 1 (mod 4)`, and `(q, m) = 1`. This is a statement source only; the Lean
proof below follows the standard route via multiplicativity of `σ`, parity of
geometric prime-power divisor sums, uniqueness of the single even factor (since
`2 * n ≡ 2 (mod 4)`), and collecting every other prime exponent into a square.
The statement is conditional and does not assert that an odd perfect number exists.
-/

/-! Auxiliary parity facts for the Euler-form proof below. These are local helpers
only; the public API of this module consists of `EulerianForm`, `IsEulerPrime`,
their projections, `euler_odd_perfect_form`, the divisor fact
`two_minFac_le_succ_of_euler`, and their combination by exponents,
`euler_odd_perfect_factorization`, at the end of the file.
Elementary parity steps reuse Mathlib (`Odd.mul`, `Odd.pow`, `Even.add_odd`,
`Odd.add_odd`, `Even.add_one`, `Odd.add_one`, `Nat.not_even_iff_odd`, `odd_one`); only
the facts below need local proofs. -/

private theorem prod_odd_of_all_odd {f : ℕ → ℕ} : ∀ (s : Finset ℕ),
    (∀ p ∈ s, Odd (f p)) → Odd (Finset.prod s f) := by
  intro s
  refine Finset.induction ?b ?st s
  · intro h
    simp only [Finset.prod_empty]
    exact odd_one
  · intro a t hat ih h
    have ha : Odd (f a) := h a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, Odd (f p) := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have ihp := ih ht
    have hp : Finset.prod (insert a t) f = f a * Finset.prod t f :=
      Finset.prod_insert hat
    rw [hp]
    exact Odd.mul ha ihp

private theorem geom_odd_iff_even {p e : ℕ} (hp : Odd p) :
    Odd (Finset.sum (Finset.range (e + 1)) (fun i => p ^ i)) ↔ Even e := by
  induction e with
  | zero =>
    have hsum : Finset.sum (Finset.range (0 + 1)) (fun i => p ^ i) = 1 := by
      rw [Finset.sum_range_succ]; simp
    rw [hsum]
    constructor
    · intro _; exact ⟨0, rfl⟩
    · intro _; exact odd_one
  | succ e ih =>
    have hpow : Odd (p ^ (e + 1)) := Odd.pow hp
    have hsum_succ : Finset.sum (Finset.range (e + 1 + 1)) (fun i => p ^ i) =
        Finset.sum (Finset.range (e + 1)) (fun i => p ^ i) + p ^ (e + 1) := by
      rw [Finset.sum_range_succ]
    rw [hsum_succ]
    by_cases hS : Even (Finset.sum (Finset.range (e + 1)) (fun i => p ^ i))
    · have hOddSum : Odd (Finset.sum (Finset.range (e + 1)) (fun i => p ^ i) +
          p ^ (e + 1)) := Even.add_odd hS hpow
      have hNotOddS : ¬ Odd (Finset.sum (Finset.range (e + 1)) (fun i => p ^ i)) :=
        fun ho => Nat.not_even_iff_odd.mpr ho hS
      have hNotEvenE : ¬ Even e := fun he => hNotOddS (ih.mpr he)
      have hOddE : Odd e := Nat.not_even_iff_odd.mp hNotEvenE
      have hEvenSucc : Even (e + 1) := Odd.add_one hOddE
      constructor
      · intro _; exact hEvenSucc
      · intro _; exact hOddSum
    · have hOddS : Odd (Finset.sum (Finset.range (e + 1)) (fun i => p ^ i)) :=
        Nat.not_even_iff_odd.mp hS
      have hEvenE : Even e := ih.mp hOddS
      have hEvenSum : Even (Finset.sum (Finset.range (e + 1)) (fun i => p ^ i) +
          p ^ (e + 1)) := Odd.add_odd hOddS hpow
      have hNotOddSum : ¬ Odd (Finset.sum (Finset.range (e + 1)) (fun i => p ^ i) +
          p ^ (e + 1)) := fun ho => Nat.not_even_iff_odd.mpr ho hEvenSum
      have hOddSucc : Odd (e + 1) := Even.add_one hEvenE
      have hNotEvenSucc : ¬ Even (e + 1) := Nat.not_even_iff_odd.mpr hOddSucc
      constructor
      · intro ho; exact absurd ho hNotOddSum
      · intro he; exact absurd he hNotEvenSucc

@[expose] public section

/-- **Eulerian form of an odd perfect number.** For natural numbers $N$, $q$, $k$ and $n$, the
quadruple $(N, q, k, n)$ is in Eulerian form when $N$ is an odd perfect number, $q$ is prime,
$N = q^k n^2$, $q \equiv 1 \pmod 4$, $k \equiv 1 \pmod 4$, and $q$ and $n$ are coprime. -/
public def EulerianForm (N q k n : ℕ) : Prop :=
  Nat.Perfect N ∧ Odd N ∧ Nat.Prime q ∧ N = q ^ k * n ^ 2 ∧
    q % 4 = 1 ∧ k % 4 = 1 ∧ Nat.Coprime q n

/-- **Euler prime of an odd perfect number.** A natural number $q$ is an Euler prime of a natural
number $N$ when there are natural numbers $k$ and $n$ such that $(N, q, k, n)$ is in Eulerian
form: $N$ is an odd perfect number, $q$ is prime, $N = q^k n^2$, $q \equiv 1 \pmod 4$,
$k \equiv 1 \pmod 4$, and $q$ and $n$ are coprime. -/
public def IsEulerPrime (N q : ℕ) : Prop :=
  ∃ k n, EulerianForm N q k n

public theorem EulerianForm_perfect {N q k n : ℕ}
    (h : EulerianForm N q k n) : Nat.Perfect N :=
  h.1

public theorem EulerianForm_odd {N q k n : ℕ}
    (h : EulerianForm N q k n) : Odd N :=
  h.2.1

public theorem EulerianForm_prime {N q k n : ℕ}
    (h : EulerianForm N q k n) : Nat.Prime q :=
  h.2.2.1

public theorem EulerianForm_eq {N q k n : ℕ}
    (h : EulerianForm N q k n) : N = q ^ k * n ^ 2 :=
  h.2.2.2.1

public theorem EulerianForm_mod4_q {N q k n : ℕ}
    (h : EulerianForm N q k n) : q % 4 = 1 :=
  h.2.2.2.2.1

public theorem EulerianForm_mod4_k {N q k n : ℕ}
    (h : EulerianForm N q k n) : k % 4 = 1 :=
  h.2.2.2.2.2.1

public theorem EulerianForm_coprime {N q k n : ℕ}
    (h : EulerianForm N q k n) : Nat.Coprime q n :=
  h.2.2.2.2.2.2

public theorem IsEulerPrime_intro {N q k n : ℕ}
    (h : EulerianForm N q k n) : IsEulerPrime N q :=
  ⟨k, n, h⟩

public theorem IsEulerPrime_iff {N q : ℕ} :
    IsEulerPrime N q ↔ ∃ k n, EulerianForm N q k n :=
  Iff.rfl

public theorem IsEulerPrime_perfect {N q : ℕ}
    (h : IsEulerPrime N q) : Nat.Perfect N := by
  obtain ⟨k, n, hW⟩ := h
  exact EulerianForm_perfect hW

public theorem IsEulerPrime_odd {N q : ℕ}
    (h : IsEulerPrime N q) : Odd N := by
  obtain ⟨k, n, hW⟩ := h
  exact EulerianForm_odd hW

public theorem IsEulerPrime_prime {N q : ℕ}
    (h : IsEulerPrime N q) : Nat.Prime q := by
  obtain ⟨k, n, hW⟩ := h
  exact EulerianForm_prime hW

public theorem IsEulerPrime_factor_eq {N q : ℕ}
    (h : IsEulerPrime N q) : ∃ k n, N = q ^ k * n ^ 2 := by
  obtain ⟨k, n, hW⟩ := h
  exact ⟨k, n, EulerianForm_eq hW⟩

public theorem IsEulerPrime_exists_factor {N q : ℕ}
    (h : IsEulerPrime N q) :
    ∃ k n, N = q ^ k * n ^ 2 ∧ q % 4 = 1 ∧ k % 4 = 1 ∧
      Nat.Coprime q n := by
  obtain ⟨k, n, hW⟩ := h
  exact ⟨k, n, EulerianForm_eq hW, EulerianForm_mod4_q hW,
    EulerianForm_mod4_k hW, EulerianForm_coprime hW⟩

/-- **Euler's theorem on odd perfect numbers.** Every odd perfect number $n$ can be written as
$n = q^s m^2$ with natural numbers $q$, $s$ and $m$, where $q$ is prime, $q \equiv 1 \pmod 4$,
$s \equiv 1 \pmod 4$, and $q$ and $m$ are coprime.

The statement is conditional: whether an odd perfect number exists remains open. -/
public theorem euler_odd_perfect_form (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) :
    ∃ q s m : ℕ,
      q.Prime ∧ n = q ^ s * m ^ 2 ∧ Nat.ModEq 4 q 1 ∧
        Nat.ModEq 4 s 1 ∧ q.Coprime m := by
  have hpos : 0 < n := by have h2 := hperf.2; omega
  have hn0 : n ≠ 0 := by omega
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self _ hn0
  have hsum2 : Finset.sum n.divisors (fun d => d) = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have h2n_mod4 : (2 * n) % 4 = 2 := by obtain ⟨k, hk⟩ := hodd; omega
  have hnot4dvd : ¬ 4 ∣ 2 * n := by intro hdiv; obtain ⟨t, ht⟩ := hdiv; omega
  have hsum_eq_prod : Finset.sum n.divisors (fun d => d) =
      Finset.prod n.primeFactors
        (fun p => Finset.sum (Finset.range (n.factorization p + 1))
          (fun i => p ^ i)) :=
    Nat.sum_divisors hn0
  have hprod_eq_2n : Finset.prod n.primeFactors
      (fun p => Finset.sum (Finset.range (n.factorization p + 1))
        (fun i => p ^ i)) =
      2 * n := by rw [← hsum_eq_prod, hsum2]
  have heven_2n : Even (2 * n) := ⟨n, by ring⟩
  have hprod_even : Even (Finset.prod n.primeFactors
      (fun p => Finset.sum (Finset.range (n.factorization p + 1))
        (fun i => p ^ i))) := by
    rw [hprod_eq_2n]; exact heven_2n
  have hprime_dvd : ∀ p ∈ n.primeFactors, p ∣ n := by
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).2.1
  have hprime_prime : ∀ p ∈ n.primeFactors, p.Prime := by
    intro p hp; exact (Nat.mem_primeFactors.mp hp).1
  have hprime_odd : ∀ p ∈ n.primeFactors, Odd p := by
    intro p hp
    have hp_dvd := hprime_dvd p hp
    apply Nat.not_even_iff_odd.mp
    intro heven_p
    obtain ⟨t, ht⟩ := hp_dvd
    have hev_mul : Even (p * t) := Even.mul_right heven_p t
    have hteq : p * t = n := ht.symm
    rw [hteq] at hev_mul
    exact Nat.not_even_iff_odd.mpr hodd hev_mul
  have hgeom : ∀ p ∈ n.primeFactors,
      Odd (Finset.sum (Finset.range (n.factorization p + 1)) (fun i => p ^ i)) ↔
        Even (n.factorization p) := by
    intro p hp
    have hp_odd := hprime_odd p hp
    exact geom_odd_iff_even hp_odd
  have hexists_even : ∃ q ∈ n.primeFactors,
      Even (Finset.sum (Finset.range (n.factorization q + 1))
        (fun i => q ^ i)) := by
    by_contra hcon
    have hall_odd : ∀ p ∈ n.primeFactors,
        Odd (Finset.sum (Finset.range (n.factorization p + 1))
          (fun i => p ^ i)) := by
      intro p hp
      apply Nat.not_even_iff_odd.mp
      intro he
      exact hcon ⟨p, hp, he⟩
    have hodd_prod := prod_odd_of_all_odd n.primeFactors hall_odd
    exact Nat.not_even_iff_odd.mpr hodd_prod hprod_even
  obtain ⟨q, hq_mem, hq_even⟩ := hexists_even
  have hq_prime : q.Prime := hprime_prime q hq_mem
  have hprod_q : Finset.prod n.primeFactors
      (fun r => Finset.sum (Finset.range (n.factorization r + 1))
        (fun i => r ^ i)) =
      Finset.sum (Finset.range (n.factorization q + 1)) (fun i => q ^ i) *
        Finset.prod (n.primeFactors.erase q)
          (fun r => Finset.sum (Finset.range (n.factorization r + 1))
            (fun i => r ^ i)) :=
    (Finset.mul_prod_erase n.primeFactors _ hq_mem).symm
  have huniq : ∀ p ∈ n.primeFactors,
      Even (Finset.sum (Finset.range (n.factorization p + 1))
        (fun i => p ^ i)) →
        p = q := by
    intro p hp heven_p
    by_contra hne
    have hp_ne_q : p ≠ q := hne
    have hp_erase : p ∈ n.primeFactors.erase q :=
      Finset.mem_erase.mpr ⟨hp_ne_q, hp⟩
    have hprod_p : Finset.prod (n.primeFactors.erase q)
        (fun r => Finset.sum (Finset.range (n.factorization r + 1))
          (fun i => r ^ i)) =
        Finset.sum (Finset.range (n.factorization p + 1)) (fun i => p ^ i) *
          Finset.prod ((n.primeFactors.erase q).erase p)
            (fun r => Finset.sum (Finset.range (n.factorization r + 1))
              (fun i => r ^ i)) :=
      (Finset.mul_prod_erase (n.primeFactors.erase q) _ hp_erase).symm
    have hprod_eq : Finset.prod n.primeFactors
        (fun r => Finset.sum (Finset.range (n.factorization r + 1))
          (fun i => r ^ i)) =
        Finset.sum (Finset.range (n.factorization q + 1)) (fun i => q ^ i) *
          (Finset.sum (Finset.range (n.factorization p + 1)) (fun i => p ^ i) *
            Finset.prod ((n.primeFactors.erase q).erase p)
              (fun r => Finset.sum (Finset.range (n.factorization r + 1))
                (fun i => r ^ i))) := by rw [hprod_q, hprod_p]
    obtain ⟨a, ha⟩ := heven_p
    obtain ⟨b, hb⟩ := hq_even
    have h4dvd : 4 ∣ Finset.prod n.primeFactors
        (fun r => Finset.sum (Finset.range (n.factorization r + 1))
          (fun i => r ^ i)) :=
      ⟨b * (a * Finset.prod ((n.primeFactors.erase q).erase p)
        (fun r => Finset.sum (Finset.range (n.factorization r + 1))
          (fun i => r ^ i))),
        by rw [hprod_eq, ha, hb]; ring⟩
    rw [hprod_eq_2n] at h4dvd
    exact hnot4dvd h4dvd
  have hodd_ne : ∀ p ∈ n.primeFactors, p ≠ q →
      Odd (Finset.sum (Finset.range (n.factorization p + 1))
        (fun i => p ^ i)) := by
    intro p hp hne
    apply Nat.not_even_iff_odd.mp
    intro he
    exact hne (huniq p hp he)
  have heven_exp_ne : ∀ p ∈ n.primeFactors, p ≠ q →
      Even (n.factorization p) := by
    intro p hp hne
    exact ((hgeom p hp).mp (hodd_ne p hp hne))
  have hodd_exp_q : Odd (n.factorization q) := by
    have hNotOdd : ¬ Odd
        (Finset.sum (Finset.range (n.factorization q + 1))
          (fun i => q ^ i)) :=
      fun ho => Nat.not_even_iff_odd.mpr ho hq_even
    have hNotEven : ¬ Even (n.factorization q) :=
      fun he => hNotOdd ((hgeom q hq_mem).mpr he)
    exact Nat.not_even_iff_odd.mp hNotEven
  have hfact : n = Finset.prod n.primeFactors (fun p => p ^ n.factorization p) :=
    Nat.prod_primeFactors_pow_factorization hn0
  have hsplit : Finset.prod n.primeFactors (fun p => p ^ n.factorization p) =
      q ^ n.factorization q *
        Finset.prod (n.primeFactors.erase q)
          (fun p => p ^ n.factorization p) :=
    (Finset.mul_prod_erase n.primeFactors _ hq_mem).symm
  have hm2 : (Finset.prod (n.primeFactors.erase q)
      (fun p => p ^ (n.factorization p / 2))) ^ 2 =
      Finset.prod (n.primeFactors.erase q)
        (fun p => p ^ n.factorization p) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have heven_e : Even (n.factorization p) := heven_exp_ne p hmem.2 hmem.1
    obtain ⟨r, hr⟩ := heven_e
    have hdiv := Nat.div_add_mod (n.factorization p) 2
    have hdiv2 : (n.factorization p / 2) * 2 = n.factorization p := by omega
    rw [← pow_mul, hdiv2]
  have hn_eq : n = q ^ n.factorization q *
      (Finset.prod (n.primeFactors.erase q)
        (fun p => p ^ (n.factorization p / 2))) ^ 2 := by
    conv_lhs => rw [hfact, hsplit]
    rw [hm2]
  have hAq_even : Even
      (Finset.sum (Finset.range (n.factorization q + 1))
        (fun i => q ^ i)) := hq_even
  have hA_mod : (Finset.sum (Finset.range (n.factorization q + 1))
      (fun i => q ^ i)) % 4 = 2 := by
    have hAE := hAq_even
    obtain ⟨r, hr⟩ := hAE
    have h04 : Finset.sum (Finset.range (n.factorization q + 1)) (fun i => q ^ i) % 4 = 0 ∨
        Finset.sum (Finset.range (n.factorization q + 1)) (fun i => q ^ i) % 4 = 1 ∨
        Finset.sum (Finset.range (n.factorization q + 1)) (fun i => q ^ i) % 4 = 2 ∨
        Finset.sum (Finset.range (n.factorization q + 1)) (fun i => q ^ i) % 4 = 3 := by
      omega
    have h02 : Finset.sum (Finset.range (n.factorization q + 1)) (fun i => q ^ i) % 4 = 0 ∨
        Finset.sum (Finset.range (n.factorization q + 1)) (fun i => q ^ i) % 4 = 2 := by
      omega
    cases h02 with
    | inl h0 =>
      have hprod4 : 4 ∣ Finset.prod n.primeFactors
          (fun p => Finset.sum (Finset.range (n.factorization p + 1))
            (fun i => p ^ i)) := by
        rw [hprod_q]
        exact Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h0) _
      rw [hprod_eq_2n] at hprod4
      exact absurd hprod4 hnot4dvd
    | inr h2 => exact h2
  have hq_odd := hprime_odd q hq_mem
  have hq13 : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨k, hk⟩ := hq_odd; omega
  have hq1 : q % 4 = 1 := by
    by_contra hcon
    have hq3 : q % 4 = 3 := by omega
    obtain ⟨t, ht⟩ := hodd_exp_q
    have hdiv1 := Nat.div_add_mod (1 + q) 4
    have h1q0 : (1 + q) % 4 = 0 := by omega
    have h1q4 : 1 + q = 4 * ((1 + q) / 4) := by omega
    have hpair : ∀ k : ℕ, 4 ∣ (q ^ (2 * k) + q ^ (2 * k + 1)) := by
      intro k
      have hqp : q ^ (2 * k) + q ^ (2 * k + 1) = q ^ (2 * k) * (1 + q) := by
        have hp1 : q ^ (2 * k + 1) = q ^ (2 * k) * q := pow_succ q (2 * k)
        rw [hp1]
        ring
      refine ⟨q ^ (2 * k) * ((1 + q) / 4), ?_⟩
      rw [hqp]
      nth_rewrite 1 [h1q4]
      ring
    have hsum4 : 4 ∣ Finset.sum (Finset.range (n.factorization q + 1))
        (fun i => q ^ i) := by
      have hst : n.factorization q + 1 = 2 * (t + 1) := by omega
      have hpair_sum : ∀ u : ℕ, Finset.sum (Finset.range (2 * u))
          (fun i => q ^ i) = Finset.sum (Finset.range u)
            (fun k => (q ^ (2 * k) + q ^ (2 * k + 1))) := by
        intro u
        induction u with
        | zero => simp
        | succ v ih =>
          have e1 : 2 * (v + 1) = 2 * v + 2 := by ring
          have e2 : Finset.sum (Finset.range (2 * v + 2)) (fun i => q ^ i) =
              Finset.sum (Finset.range (2 * v)) (fun i => q ^ i) +
                (q ^ (2 * v) + q ^ (2 * v + 1)) := by
            rw [show 2 * v + 2 = (2 * v + 1) + 1 from by omega,
              Finset.sum_range_succ,
              show 2 * v + 1 = (2 * v) + 1 from by omega,
              Finset.sum_range_succ]; ring
          have e3 : Finset.sum (Finset.range (v + 1))
              (fun k => (q ^ (2 * k) + q ^ (2 * k + 1))) =
              Finset.sum (Finset.range v)
                (fun k => (q ^ (2 * k) + q ^ (2 * k + 1))) +
                (q ^ (2 * v) + q ^ (2 * v + 1)) := by
            rw [Finset.sum_range_succ]
          rw [e1, e2, e3, ih]
      have h4u : ∀ u : ℕ, 4 ∣ Finset.sum (Finset.range u)
          (fun k => (q ^ (2 * k) + q ^ (2 * k + 1))) := by
        intro u
        induction u with
        | zero => simp
        | succ v ih2 =>
          rw [Finset.sum_range_succ]
          obtain ⟨a, ha⟩ := ih2
          obtain ⟨b, hb⟩ := hpair v
          exact ⟨a + b, by rw [ha, hb]; ring⟩
      rw [hst]
      rw [hpair_sum (t + 1)]
      exact h4u (t + 1)
    obtain ⟨c, hc⟩ := hsum4
    omega
  have hqMod : Nat.ModEq 4 q 1 := by unfold Nat.ModEq; simp [hq1]
  have hqW : ∃ k, q = 4 * k + 1 := ⟨q / 4, by
    have hdiv := Nat.div_add_mod q 4; omega⟩
  obtain ⟨qk, hqk⟩ := hqW
  have hpow41 : ∀ i : ℕ, ∃ ti, q ^ i = 4 * ti + 1 := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ j ih2 =>
      obtain ⟨tj, htj⟩ := ih2
      have hs : q ^ (j + 1) = (q ^ j) * q := by rw [pow_succ]
      exact ⟨4 * tj * qk + tj + qk, by rw [hs, htj, hqk]; ring⟩
  have hS41 : ∃ T, Finset.sum (Finset.range (n.factorization q + 1))
      (fun i => q ^ i) = 4 * T + (n.factorization q + 1) := by
    induction n.factorization q with
    | zero => exact ⟨0, by rw [Finset.sum_range_succ]; simp⟩
    | succ e ih2 =>
      obtain ⟨T0, hT0⟩ := ih2
      obtain ⟨te, hte⟩ := hpow41 (e + 1)
      have hs : Finset.sum (Finset.range (e + 1 + 1)) (fun i => q ^ i) =
          Finset.sum (Finset.range (e + 1)) (fun i => q ^ i) + q ^ (e + 1) := by
        rw [Finset.sum_range_succ]
      exact ⟨T0 + te, by rw [hs, hT0, hte]; ring⟩
  have hs1 : n.factorization q % 4 = 1 := by
    obtain ⟨T, hT⟩ := hS41
    omega
  have hsMod : Nat.ModEq 4 (n.factorization q) 1 := by
    unfold Nat.ModEq; simp [hs1]
  have hm_ne : Finset.prod (n.primeFactors.erase q)
      (fun p => p ^ (n.factorization p / 2)) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num), mul_zero] at hn_eq
    exact hn0 hn_eq
  have hm_pos : 0 < Finset.prod (n.primeFactors.erase q)
      (fun p => p ^ (n.factorization p / 2)) := by omega
  have hnotdvd : ¬ q ∣ Finset.prod (n.primeFactors.erase q)
      (fun p => p ^ (n.factorization p / 2)) := by
    intro hdiv
    obtain ⟨p, hpm, hpd⟩ :=
      (hq_prime.prime.dvd_finsetProd_iff
        (fun p => p ^ (n.factorization p / 2))).mp hdiv
    have hmem := Finset.mem_erase.mp hpm
    have hp_prime := hprime_prime p hmem.2
    have heq : q = p := Nat.prime_eq_prime_of_dvd_pow hq_prime hp_prime hpd
    exact hmem.1 heq.symm
  have hcop : q.Coprime (Finset.prod (n.primeFactors.erase q)
      (fun p => p ^ (n.factorization p / 2))) :=
    (Nat.Prime.coprime_iff_not_dvd hq_prime).mpr hnotdvd
  exact ⟨q, n.factorization q, Finset.prod (n.primeFactors.erase q)
    (fun p => p ^ (n.factorization p / 2)), hq_prime, hn_eq, hqMod, hsMod, hcop⟩

private theorem sum_range_two_mul (f : ℕ → ℕ) (T : ℕ) :
    ∑ i ∈ Finset.range (2 * T), f i =
      ∑ i ∈ Finset.range T, (f (2 * i) + f (2 * i + 1)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h2 : 2 * (T + 1) = (2 * T + 1) + 1 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- For a prime `q` and an odd exponent `a`, `q + 1` divides `σ(q ^ a) = 1 + q + ⋯ + q ^ a`: the
terms pair up as `q ^ (2 * i) + q ^ (2 * i + 1) = (q + 1) * q ^ (2 * i)`. -/
private theorem succ_dvd_sigma_prime_pow (q a : ℕ) (hq : q.Prime) (ha : Odd a) :
    q + 1 ∣ (ArithmeticFunction.sigma 1) (q ^ a) := by
  obtain ⟨t, ht⟩ := ha
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  have ha2 : a + 1 = 2 * (t + 1) := by omega
  rw [ha2, sum_range_two_mul]
  refine Finset.dvd_sum fun i _ => ?_
  have hfac : q ^ (2 * i) + q ^ (2 * i + 1) = (q + 1) * q ^ (2 * i) := by
    rw [pow_succ]
    ring
  exact ⟨q ^ (2 * i), hfac⟩

/-- Let `n` be an odd perfect number with `n = q ^ a * r ^ 2`, where `q` is a prime factor of `n`
coprime to `r` and `a` is odd. Then twice the least prime factor of `n` is at most `q + 1`:
`q + 1` divides `σ(n) = 2 * n`, so `(q + 1) / 2` is a divisor of `n` that is at least `2`. -/
public theorem two_minFac_le_succ_of_euler (n q a r : ℕ) (hodd : Odd n)
    (hperf : n.Perfect) (hq : q.Prime) (hqmem : q ∈ n.primeFactors)
    (hn : n = q ^ a * r ^ 2) (ha : Odd a) (hcop : q.Coprime r) :
    2 * n.minFac ≤ q + 1 := by
  have hpos : 0 < n := hperf.2
  have hqodd : Odd q := by
    have hdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
    rcases hq.eq_two_or_odd with rfl | hmod
    · exact absurd hdvd hodd.not_two_dvd_nat
    · exact Nat.odd_iff.mpr hmod
  have hsig2n : (ArithmeticFunction.sigma 1) n = 2 * n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hcop' : (q ^ a).Coprime (r ^ 2) := hcop.pow a 2
  have hmult : (ArithmeticFunction.sigma 1) (q ^ a * r ^ 2) =
      (ArithmeticFunction.sigma 1) (q ^ a) * (ArithmeticFunction.sigma 1) (r ^ 2) :=
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_sigma hcop'.gcd_eq_one
  rw [← hn] at hmult
  have hdvd1 : (ArithmeticFunction.sigma 1) (q ^ a) ∣ 2 * n := by
    rw [← hsig2n, hmult]
    exact ⟨_, rfl⟩
  have hdvd2 : q + 1 ∣ 2 * n :=
    (succ_dvd_sigma_prime_pow q a hq ha).trans hdvd1
  obtain ⟨t, ht⟩ := hqodd
  have h2 : 2 * (t + 1) ∣ 2 * n := by
    have hq1 : q + 1 = 2 * (t + 1) := by omega
    rw [← hq1]
    exact hdvd2
  have hdvd3 : t + 1 ∣ n := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h2
  have ht2 : 2 ≤ t + 1 := by
    have h2le := hq.two_le
    have hne : q ≠ 2 := by
      intro h
      omega
    have hq3 : 3 ≤ q := by omega
    omega
  have hle : n.minFac ≤ t + 1 := Nat.minFac_le_of_dvd ht2 hdvd3
  have hq1 : q + 1 = 2 * (t + 1) := by omega
  omega


/-- **Euler's form of an odd perfect number, by exponents.** Let $n$ be an odd perfect number and
write $v_p(n)$ for the exponent of a prime $p$ in the prime factorization of $n$. Then $n$ has a
prime divisor $q$ with $q \equiv 1 \pmod 4$ and $v_q(n) \equiv 1 \pmod 4$ such that $v_p(n)$ is
even for every other prime divisor $p \ne q$ of $n$, and the least prime factor $p_1$ of $n$
satisfies $2 p_1 \le q + 1$.

Source: [J. A. B. Dris, *The abundancy index of divisors of odd perfect numbers*
(§1, p. 1)][dris2012abundancy], which credits Euler with the form $n = q^k m^2$ with $q$ prime,
$q \equiv k \equiv 1 \pmod 4$ and $\gcd(q, m) = 1$. The restatement by exponents and the bound
$2 p_1 \le q + 1$ are derived here. -/
public theorem euler_odd_perfect_factorization (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) :
    ∃ q ∈ n.primeFactors, q % 4 = 1 ∧ n.factorization q % 4 = 1 ∧
      (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) ∧ 2 * n.minFac ≤ q + 1 := by
  obtain ⟨q, k, m, hq, hn, hq4, hk4, hcop⟩ := euler_odd_perfect_form n hodd hperf
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : m ≠ 0 := by rintro rfl; apply hn0; rw [hn]; simp
  have hqm : ¬ q ∣ m := (Nat.Prime.coprime_iff_not_dvd hq).1 hcop
  have hk4' : k % 4 = 1 := hk4
  have hfac : ∀ p, n.factorization p = k * q.factorization p + 2 * m.factorization p := by
    intro p
    rw [hn, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm0),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow]
    simp
  have hvq : n.factorization q = k := by
    rw [hfac, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
    simp
  have hvp : ∀ p, p ≠ q → n.factorization p = 2 * m.factorization p := by
    intro p hp
    rw [hfac, hq.factorization]
    simp [Ne.symm hp]
  have hqmem : q ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.2 ⟨hq, ?_, hn0⟩
    rw [hn]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
  refine ⟨q, hqmem, hq4, by rw [hvq]; exact hk4', fun p _ hp => ?_, ?_⟩
  · rw [hvp p hp]
    exact even_two_mul _
  · exact two_minFac_le_succ_of_euler n q k m hodd hperf hq hqmem hn
      (Nat.odd_iff.2 (by omega)) hcop

end

end MetaMathlibExt
