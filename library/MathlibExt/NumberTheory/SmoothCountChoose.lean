/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Binomial bounds for the number of smooth integers
-/

namespace Nat
open Finset

/-- **Stars-and-bars bounds for smooth numbers.**
Let $N\ge1$, $y\ge2$, and let $k$ count the primes up to $y$. Then $\Psi(N,y)$ lies between
$\binom{k+\lfloor\log_y N\rfloor}{\lfloor\log_y N\rfloor}$ and
$\binom{k+\lfloor\log_2 N\rfloor}{\lfloor\log_2 N\rfloor}$. Both bounds include $1$.

Source: A. Granville, [*Smooth numbers: computational number theory and beyond*](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf), (1.23), p. 274, and §3.1, (3.1), p. 281. -/
public theorem smooth_count_choose_sandwich {N y : ℕ} (hN : 0 < N) (hy : 2 ≤ y) :
    let k := (y+1).primesBelow.card
    (k + log y N).choose (log y N) ≤ (smoothNumbersUpTo N (y+1)).card ∧
      (smoothNumbersUpTo N (y+1)).card ≤ (k + log 2 N).choose (log 2 N) := by
  classical
  let S := (y+1).primesBelow
  let T := insert 1 S
  have h1 : 1 ∉ S := fun h => Nat.not_prime_one (mem_primesBelow.mp h).2
  let F (a : ℕ →₀ ℕ) := a.erase 1
  let D (a : ℕ →₀ ℕ) := (F a).prod (· ^ ·)
  have supp {t : ℕ} {a : ℕ →₀ ℕ} (ha : a ∈ T.finsuppAntidiag t) : (F a).support ⊆ S := by
    intro p hp
    rw [show (F a).support = a.support.erase 1 from Finsupp.support_erase] at hp
    exact (mem_insert.mp ((mem_finsuppAntidiag.mp ha).2 (mem_of_mem_erase hp))).resolve_left
      (ne_of_mem_erase hp)
  have dec {t : ℕ} {a : ℕ →₀ ℕ} (ha : a ∈ T.finsuppAntidiag t) : (D a).factorization = F a :=
    factorization_prod_pow_eq_self fun p hp => (mem_primesBelow.mp (supp ha hp)).2
  have sumT {t : ℕ} {a : ℕ →₀ ℕ} (ha : a ∈ T.finsuppAntidiag t) :
      a 1 + ∑ p ∈ S, a p = t := by simpa [T,h1] using (mem_finsuppAntidiag.mp ha).1
  have reconstruct {t : ℕ} {a : ℕ →₀ ℕ} (ha : a ∈ T.finsuppAntidiag t) :
      D a = ∏ p ∈ S, p^(a p) := by
    change (∏ p ∈ (F a).support, p^(F a p)) = _
    calc _ = ∏ p ∈ S, p^(F a p) := prod_subset (supp ha) (by
           intro p _ hh; rw [Finsupp.notMem_support_iff.mp hh, pow_zero])
         _ = _ := prod_congr rfl fun p hp => by
           rw [show F a p = a p from Finsupp.erase_ne (fun h => h1 (h ▸ hp))]
  have enc {n : ℕ} (hs : n ∈ smoothNumbers (y+1)) :
      ∏ p ∈ S, p^n.factorization p = n := by
    have H := prod_factorization_pow_eq_self (ne_zero_of_mem_smoothNumbers hs)
    apply Eq.trans _ H
    exact (prod_subset (show n.factorization.support ⊆ S by
      rw [support_factorization]; exact primeFactors_subset_of_mem_smoothNumbers hs)
      (fun p _ h => by rw [Finsupp.notMem_support_iff.mp h, pow_zero])).symm
  have cardA (t : ℕ) : (T.finsuppAntidiag t).card = (S.card+t).choose t := by
    rw [card_finsuppAntidiag_nat_eq_choose, show T.card = S.card+1 from card_insert_of_notMem h1]
    congr 1; omega
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · rw [← cardA]
    apply card_le_card_of_injOn D
    · intro a ha
      have hpos : 0 < D a := by
        rw [reconstruct ha]
        exact prod_pos fun p hp => pow_pos (mem_primesBelow.mp hp).2.pos _
      refine mem_smoothNumbersUpTo.mpr ⟨?_, mem_smoothNumbers_iff_primeFactors_subset.mpr
        ⟨hpos.ne', by rw [← support_factorization,dec ha]; exact supp ha⟩⟩
      calc D a = ∏ p ∈ S, p^(a p) := reconstruct ha
           _ ≤ ∏ p ∈ S, y^(a p) := prod_le_prod fun p hp => Nat.pow_le_pow_left
             (by have := (mem_primesBelow.mp hp).1; omega) _
           _ = y^(∑ p ∈ S, a p) := prod_pow_eq_pow_sum _ _ _
           _ ≤ y^(log y N) := Nat.pow_le_pow_right (by omega) (by have := sumT ha; omega)
           _ ≤ N := Nat.pow_log_le_self _ hN.ne'
    · intro a ha b hb hab
      have he : F a = F b := (dec ha).symm.trans ((congrArg Nat.factorization hab).trans (dec hb))
      have off {p : ℕ} (hp : p ≠ 1) : a p = b p := by
        simpa only [F,Finsupp.erase_ne hp] using DFunLike.congr_fun he p
      ext p; by_cases hp : p = 1
      · subst p; have hsum := sum_congr rfl (fun q hq => off (fun e => h1 (e ▸ hq)))
        have := sumT ha; have := sumT hb; omega
      · exact off hp
  · rw [← cardA]
    let t := log 2 N
    let E (n : ℕ) := n.factorization.update 1 (t - ∑ p ∈ S, n.factorization p)
    have maps {n : ℕ} (hn : n ∈ smoothNumbersUpTo N (y+1)) : E n ∈ T.finsuppAntidiag t := by
      obtain ⟨hle,hs⟩ := mem_smoothNumbersUpTo.mp hn
      have hle' : (∑ p ∈ S, n.factorization p) ≤ t := (le_log_iff_pow_le (by decide) hN.ne').mpr (by
        rw [← prod_pow_eq_pow_sum]; apply le_trans _ (le_trans (enc hs).le hle)
        exact prod_le_prod fun p hp => Nat.pow_le_pow_left (mem_primesBelow.mp hp).2.two_le _)
      apply mem_finsuppAntidiag.mpr; constructor
      · rw [sum_insert h1]; simp only [E, Finsupp.update_apply, ite_true]
        rw [sum_congr rfl (g := fun p => n.factorization p) (fun p hp =>
          ite_eq_right (show p ≠ 1 from fun e => h1 (e ▸ hp)))]; omega
      · refine (Finsupp.support_update_subset ..).trans (insert_subset_insert 1 ?_)
        rw [support_factorization]; exact primeFactors_subset_of_mem_smoothNumbers hs
    apply card_le_card_of_injOn E (fun _ hn => maps hn)
    intro n hn m hm he
    rw [← enc (mem_smoothNumbersUpTo.mp hn).2, ← enc (mem_smoothNumbersUpTo.mp hm).2]
    apply prod_congr rfl; intro p hp; congr 1
    have hh := DFunLike.congr_fun he p
    simpa only [E, Finsupp.update_apply, ite_eq_right (show p ≠ 1 from fun e => h1 (e ▸ hp))]
      using hh

end Nat
