/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CountingAppearancesProgressionsFreeCount
public import Mathlib.Data.Nat.Nth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin

/-!
# Recurrence for available integers modulo the first primes

The Chinese remainder theorem identifies each lift of a representative modulo the old product
with one remainder modulo the new prime. Among the lifts of each available representative,
all lifts that miss the new class remain available; the unique lift that hits it remains
available precisely when the representative is free.

## References

* Florian Pausinger, *Counting Appearances of Integers in Sets of Arithmetic Progressions*,
  INTEGERS **26** (2026), Article A50, pp. 1–10, Lemma 4.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted

/-- **The first primes.** For a natural number $k$, the $k$-tuple whose entry with index $i$, for
$0 \le i < k$, is the $(i+1)$-st prime; that is, the first $k$ primes $2, 3, 5, \dots$ in
increasing order. -/
noncomputable def firstPrimes (k : ℕ) : Fin k → ℕ :=
  fun i => Nat.nth Nat.Prime i.val

/-- **Characterization of the first primes by rank.** For natural numbers $k$ and $p$ and a
zero-based index $0 \le i < k$, the entry at index $i$ of the first $k$ primes is $p$ if and
only if $p$ is prime and there are exactly $i$ primes strictly smaller than $p$. -/
theorem firstPrimes_eq_iff {k : ℕ} {i : Fin k} {p : ℕ} :
    firstPrimes k i = p ↔ p.Prime ∧ Nat.count Nat.Prime p = i.val := by
  constructor
  · rintro rfl
    exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _⟩
  · rintro ⟨hp, hcount⟩
    rw [firstPrimes, ← hcount, Nat.nth_count hp]

-- Keep the published lower-bound binder, even though the argument also allows an empty prefix.
set_option linter.unusedVariables false in
/-- **Recurrence for the number of available integers.** Let $k \ge 1$, let $p_1, \dots, p_{k+1}$
be the first $k + 1$ primes, and let $r_1, \dots, r_{k+1}$ be any natural numbers. For $m = k$ and
$m = k + 1$, call an integer $n$ free if $n \not\equiv r_i \pmod{p_i}$ for every $i \le m$, and
available if $n \equiv r_i \pmod{p_i}$ for at most one $i \le m$; let $\mathrm{av}(m)$ and
$\mathrm{free}(m)$ be the numbers of available and of free integers $n$ with
$1 \le n \le p_1 \cdots p_m$. Then
$\mathrm{av}(k+1) = (p_{k+1} - 1) \cdot \mathrm{av}(k) + \mathrm{free}(k)$.

Source: Florian Pausinger, "Counting Appearances of Integers in
Sets of Arithmetic Progressions", Lemma 4. -/
theorem availableCount_firstPrimes_succ (k : ℕ) (hk : 1 ≤ k)
    (r : Fin (k + 1) → ℕ) :
    availableCount (firstPrimes (k + 1)) r =
      (Nat.nth Nat.Prime k - 1) *
          availableCount (firstPrimes k) (r ∘ Fin.castSucc) +
        freeCount (firstPrimes k) (r ∘ Fin.castSucc) := by
  -- The counting argument also works for the empty prefix.
  clear hk
  let P := ∏ i, firstPrimes k i
  let q := Nat.nth Nat.Prime k
  let hits := residueHitCount (firstPrimes k) (r ∘ Fin.castSucc)
  have hprime (j : ℕ) : (Nat.nth Nat.Prime j).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hP : 0 < P := Finset.prod_pos (fun i _ => (hprime i.val).pos)
  have hq : 0 < q := (hprime k).pos
  have hcop : P.Coprime q := by
    refine Nat.Coprime.prod_left (fun i _ => ?_)
    exact (Nat.coprime_primes (hprime i.val) (hprime k)).2
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime i.isLt).ne)
  have hprod : ∏ i, firstPrimes (k + 1) i = P * q := Fin.prod_univ_castSucc _
  have hsplit (n : ℕ) : residueHitCount (firstPrimes (k + 1)) r n =
      hits (intervalRep P n) + (if n % q = r (Fin.last k) % q then 1 else 0) := by
    have hrep : hits (intervalRep P n) = hits n :=
      residueHitCount_modEq _ _ (intervalRep_modEq P n)
    rw [hrep]
    dsimp only [hits, residueHitCount]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    rfl
  simpa only [availableCount, freeCount, hprod, hsplit, q, P, hits] using
    (card_filter_crt hP hq hcop
      (fun a b => hits a + (if b = r (Fin.last k) % q then 1 else 0) ≤ 1)).trans
    (card_available_pairs P q (r (Fin.last k) % q) (Nat.mod_lt _ hq) hits)

end MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted
