/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.NumberTheory.LucasPrimality

/-! # Four steps of Stein's three-mod-four prime chain -/

namespace MetaMathlibExt

private lemma largePrime : Nat.Prime 6926049421 := by
  apply lucas_primality _ 6
  · change (6:ZMod 6926049421)^6926049420=1; reduce_mod_char
  · intro q hq H
    change q ∣ 6926049420 at H
    rw [show (6926049420:ℕ)=2*2*3*5*89*1297013 by decide] at H
    simp only [Nat.Prime.dvd_mul hq] at H
    rcases H with ((((d|d)|d)|d)|d)|d
    all_goals replace d := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp d; subst q
    all_goals norm_num only [Nat.reduceSub,Nat.reduceDiv]; reduce_mod_char; decide +kernel

/-- **Four successive factorizations in the Euclid construction for primes three modulo four.**
Beginning with 3 and 7, form four times the product of the selected primes minus one.
At each of the next four steps the middle column gives the full prime factorization and
the last entry is the unique factor congruent to three modulo four, used for the next step.

Source: W. Stein, [*Elementary Number Theory: Primes, Congruences, and Secrets*](https://wstein.org/ent/ent.pdf),
§1.2.4, Example 1.2.6, p. 14. -/
public theorem stein_four_minus_one_prime_chain :
    ∀ (s f : List ℕ) (p : ℕ), (s, f, p) ∈
      [([3, 7], [83], 83), ([3, 7, 83], [6971], 6971),
       ([3, 7, 83, 6971], [61, 796751], 796751),
       ([3, 7, 83, 6971, 796751], [5591, 6926049421], 5591)] →
      (4 * s.prod - 1).primeFactorsList = f ∧ f.filter (fun q ↦ q % 4 == 3) = [p] := by
  have cert : ∀ (l : List ℕ), (∀ x ∈ l, Nat.Prime x) → l.Pairwise (· ≤ ·) →
      l.prod.primeFactorsList = l := by
    intro l h H; exact (List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ Nat.le_antisymm) H
      (Nat.primeFactorsList_sorted _).pairwise (Nat.primeFactorsList_unique rfl h)).symm
  intro s f p H
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at H
  rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals refine ⟨?_,by decide +kernel⟩
  · exact cert [83] (by intro x hx; simp only [List.mem_singleton] at hx; subst x; norm_num)
      (by decide +kernel)
  · exact cert [6971] (by intro x hx; simp only [List.mem_singleton] at hx; subst x; norm_num)
      (by decide +kernel)
  · exact cert [61,796751] (by
      intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> norm_num) (by decide +kernel)
  · exact cert [5591,6926049421] (by
      intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · norm_num
      · exact largePrime) (by decide +kernel)

end MetaMathlibExt
