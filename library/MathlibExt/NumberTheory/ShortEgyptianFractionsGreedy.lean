/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement formulation is adapted from `lean/ComparatorChallenges/ShortEgyptianFractions.lean`
in OpenAI's `openai/math` repository (https://github.com/openai/math), revision
`3344da59991ed94f9ba711217b29c1d760badfa6`, under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). The source file carries no copyright notice
and names no individual authors. No source Lean proof is included.
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Greedy Egyptian expansions

For a proper positive rational `a / b`, choose the least denominator whose unit fraction
is no larger than `a / b`. In the nonexact case the new numerator is `a - b % a`, so induction
on the numerator terminates without reducing either fraction to lowest terms. The remainder
is smaller than the last unit fraction, which forces the denominators to increase strictly.

## References

* OpenAI, [*Short Egyptian fractions*, existence conjunct][statement].
* The classical Fibonacci–Sylvester greedy algorithm, expressed here using natural quotient
  and remainder.

[statement]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ShortEgyptianFractions.lean#L7-L24
-/

namespace EgyptianFraction

private theorem exists_greedy_tail (a : ℕ) :
    ∀ b cutoff : ℕ, 0 < a → 1 ≤ cutoff → a * cutoff < b →
      ∃ ns : List ℕ, ns.Pairwise (· < ·) ∧ (∀ n ∈ ns, cutoff < n) ∧
        (ns.map fun n => (1 : ℚ) / n).sum = (a : ℚ) / b := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b cutoff ha hcutoff hbound
    have hab : a < b := (show a ≤ a * cutoff by simpa using Nat.mul_le_mul_left a hcutoff).trans_lt
      hbound
    have hb : 0 < b := ha.trans hab
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    let q := b / a
    let r := b % a
    have hqr : a * q + r = b := Nat.div_add_mod b a
    have hra : r < a := Nat.mod_lt b ha
    have hq : cutoff ≤ q := (Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using hbound.le)
    by_cases exactStep : r = 0
    · have hmul : a * q = b := by simpa [exactStep] using hqr
      have hcutq : cutoff < q := by
        by_contra h
        have hle := Nat.mul_le_mul_left a (Nat.le_of_not_lt h)
        omega
      have hqpos : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
      have hm : (a : ℚ) * q = b := by exact_mod_cast hmul
      refine ⟨[q], by simp, by simpa, ?_⟩
      change (1 : ℚ) / (q : ℚ) + 0 = (a : ℚ) / (b : ℚ)
      rw [add_zero]
      field_simp [hbq.ne', hqpos.ne']
      nlinarith only [hm]
    · let d := q + 1
      let a' := a - r
      have hd : cutoff < d := Nat.lt_succ_of_le hq
      have hdpos : 0 < d := by omega
      have ha' : 0 < a' := by omega
      have ha'lt : a' < a := by omega
      have hmul : a * d = b + a' := by
        change a * (q + 1) = b + (a - r)
        rw [Nat.mul_succ]
        omega
      obtain ⟨ns, hs, hns, hsum⟩ :=
        ih a' ha'lt (b * d) d ha' hdpos (Nat.mul_lt_mul_of_pos_right (ha'lt.trans hab) hdpos)
      refine ⟨d :: ns, List.pairwise_cons.mpr ⟨hns, hs⟩, ?_, ?_⟩
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · exact hd
        · exact hd.trans (hns n hn)
      · have hdq : (0 : ℚ) < d := by exact_mod_cast hdpos
        have hm : (a : ℚ) * d = b + a' := by exact_mod_cast hmul
        change (1 : ℚ) / (d : ℚ) + (ns.map fun n => (1 : ℚ) / n).sum = (a : ℚ) / (b : ℚ)
        rw [hsum, Nat.cast_mul]
        field_simp [hbq.ne', hdq.ne']
        nlinarith only [hm]

/-- **Every proper positive rational has an Egyptian expansion.** For natural $1\le a<b$,
there is a finite strictly increasing list of denominators, each at least $2$, with sum of
reciprocals equal to $a/b$ in $\mathbb Q$. The input need not be in lowest terms.

Source: [*Short Egyptian fractions*, existence conjunct](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ShortEgyptianFractions.lean#L7-L24).

Sources: The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source. -/
public theorem exists_expansion_of_proper_rational (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    ∃ ns : List ℕ, ns.Pairwise (· < ·) ∧ (∀ n ∈ ns, 2 ≤ n) ∧
      (ns.map fun n => (1 : ℚ) / n).sum = (a : ℚ) / b := by
  obtain ⟨ns, hs, hn, hsum⟩ := exists_greedy_tail a b 1 ha (by decide) (by simpa using hab)
  exact ⟨ns, hs, hn, hsum⟩

end EgyptianFraction
