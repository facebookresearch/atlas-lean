/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.PrecisionAt
import MathlibExt.Probability.Statistics.KruskalWallisRankSumMoments
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected average precision of a uniformly random order, with at least one relevant document

Rank $N \ge 1$ documents, $R \ge 1$ of them relevant, in a uniformly random order. What average
precision does this ranking get on average? With the harmonic number $H_N = 1 + 1/2 + \dots + 1/N$,
the mean over the $N!$ orders is $\bigl(H_N + (R - 1)(N - H_N)/(N - 1)\bigr)/N$, with Lean's
convention $x/0 = 0$ for $N = 1$, where it is $1$.

* `averagePrecision`: for a ranked list and a set of relevant documents, the sum over the ranks of
  relevant documents of the precision of the list cut just after that rank, divided by the number of
  relevant documents. For a list of distinct documents it is the mean over all relevant documents of
  the precision of the list cut just after each of them, a relevant document that is not in the list
  counting $0$. It is $0$ when no document is relevant.
* `expect_averagePrecision`: for $N \ge 1$ documents with $R \ge 1$ of them relevant, the expected
  average precision of a uniformly random order of all $N$ documents is
  $\bigl(H_N + (R - 1)(N - H_N)/(N - 1)\bigr)/N$, with $x/0 = 0$; for $N = 1$ it is $1$.

**Reading.** For $N \ge 1$ documents with one of them relevant, a uniformly random order scores
$H_N/N$ on average: $3/4$ for $N = 2$ and $7381/25200 \approx 0.29$ for $N = 10$. With $2$ relevant
documents among $4$ it scores $49/72$, and with all $N \ge 1$ documents relevant it scores $1$
(tests).

## References

* C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge
  University Press, 2008, Section 8.4.
* Y. Bestgen, *Exact Expected Average Precision of the Random Baseline for System Evaluation*, The
  Prague Bulletin of Mathematical Linguistics 103, 2015.
-/

@[expose] public section

namespace Cslib.InformationRetrieval

open Finset
open scoped BigOperators

/-- **Average precision of a ranked list.** Let $N$ documents be numbered $0, \dots, N - 1$, let $R$
be the set of relevant documents and let a ranked list put the documents $d_1, \dots, d_k$ at the
ranks $1, \dots, k$. The average precision is $\frac{1}{|R|} \sum_{j : d_j \in R} P_j$, the sum over
the ranks $j$ of relevant documents, where $P_j = \#\{t \le j : d_t \in R\}/j$ is the precision of
the list cut just after the rank $j$: the denominator counts all relevant documents, those not in
the list included. It is $0$ when no document is relevant ($x/0 = 0$) and for the empty list. For a
list of distinct documents it is the mean over the relevant documents $d$ of the precision of the
list cut just after $d$, which is $|R \cap \{d_1, \dots, d_j\}|/j$ for $d = d_j$, and $0$ for a
relevant document that is not in the list. For a list with repeated documents both the sum and the
counts are over ranks, so that a repeated relevant document counts once per rank.

Source: introduced here, as notation, for the average precision of C. D. Manning, P. Raghavan and H.
Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, Section 8.4. -/
noncomputable def averagePrecision {N k : ℕ} (rel : Fin N → Prop) [DecidablePred rel]
    (r : Fin k → Fin N) : ℝ :=
  (∑ i : Fin k, if rel (r i) then precisionAt rel (fun j : Fin (i + 1) => r (Fin.castLE i.isLt j))
    else 0) / #{d | rel d}

/-! ### One and two positions of a uniformly random order -/

-- `KruskalWallis.permAverage`, the average over rankings, is the mean under the uniform law.
private theorem permAverage_eq_expect {N : ℕ} (f : Equiv.Perm (Fin N) → ℝ) :
    MathlibExt.Probability.Statistics.KruskalWallis.permAverage f = 𝔼 π, f π := by
  rw [MathlibExt.Probability.Statistics.KruskalWallis.permAverage, Fintype.expect_eq_sum_div_card,
    Fintype.card_perm, Fintype.card_fin]

-- Under a uniformly random order, the document at a fixed rank is uniform, from
-- `KruskalWallis.permAverage_apply`.
private theorem expect_perm_apply {N : ℕ} (i : Fin N) (f : Fin N → ℝ) :
    𝔼 π : Equiv.Perm (Fin N), f (π i) = 𝔼 a, f a := by
  rw [← permAverage_eq_expect (fun π => f (π i)),
    MathlibExt.Probability.Statistics.KruskalWallis.permAverage_apply,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin]

-- Under a uniformly random order, the documents at two fixed ranks form a uniform pair of
-- distinct documents, from `KruskalWallis.permAverage_pair`.
private theorem expect_perm_apply_two {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (g : Fin N → Fin N → ℝ) :
    𝔼 π : Equiv.Perm (Fin N), g (π i) (π j) =
      (∑ a, ∑ b with b ≠ a, g a b) / (N * (N - 1)) := by
  -- every ordered pair of distinct ranks has the same mean, by `KruskalWallis.permAverage_pair`
  have h : ∀ a b : Fin N, a ≠ b →
      𝔼 π : Equiv.Perm (Fin N), g (π a) (π b) = 𝔼 π : Equiv.Perm (Fin N), g (π i) (π j) := by
    intro a b hab
    rw [← permAverage_eq_expect, ← permAverage_eq_expect,
      MathlibExt.Probability.Statistics.KruskalWallis.permAverage_pair hij hab]
  have hsum : ∀ π : Equiv.Perm (Fin N),
      ∑ a, ∑ b with b ≠ a, g (π a) (π b) = ∑ a, ∑ b with b ≠ a, g a b := by
    intro π
    rw [← Equiv.sum_comp π (fun a => ∑ b with b ≠ a, g a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_equiv π (by simp) fun b _ => rfl
  have hcard : (∑ a : Fin N, ∑ b with b ≠ a, (1 : ℝ)) = N * (N - 1) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ∀ a : Fin N, (#{b | b ≠ a} : ℝ) = N - 1 := fun a => by
      rw [Finset.filter_ne' Finset.univ a, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (Nat.one_le_iff_ne_zero.2
          (Nat.ne_zero_of_lt i.isLt)), Nat.cast_one]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN2 : (N : ℝ) * (N - 1) ≠ 0 := by
    have h2 : 2 ≤ N := by
      rcases Nat.lt_or_ge N 2 with h | h
      · exfalso; apply hij; ext; omega
      · exact h
    have : (2 : ℝ) ≤ N := by exact_mod_cast h2
    exact mul_ne_zero (by linarith) (by linarith)
  rw [eq_div_iff hN2, ← hcard]
  calc (𝔼 π : Equiv.Perm (Fin N), g (π i) (π j)) * ∑ a : Fin N, ∑ b with b ≠ a, (1 : ℝ)
      = ∑ a : Fin N, ∑ b with b ≠ a, 𝔼 π : Equiv.Perm (Fin N), g (π a) (π b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [mul_one, h a b (Ne.symm (Finset.mem_filter.1 hb).2)]
    _ = 𝔼 π : Equiv.Perm (Fin N), ∑ a, ∑ b with b ≠ a, g (π a) (π b) := by
        rw [Finset.expect_sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.expect_sum_comm]
    _ = ∑ a, ∑ b with b ≠ a, g a b := by
        simp_rw [hsum]
        exact Fintype.expect_const _

/-- **For $N \ge 1$ documents with $R \ge 1$ of them relevant, a uniformly random order of all
documents has the expected average precision $\bigl(H_N + (R - 1)(N - H_N)/(N - 1)\bigr)/N$.** Let
$N \ge 1$ documents be numbered $0, \dots, N - 1$, $R \ge 1$ of them relevant, and let a uniformly
random order put the document $\pi(i)$ at the rank $i + 1$, each of the $N!$ orders with the
probability $1/N!$. With $H_N = 1 + 1/2 + \dots + 1/N$, the mean of the average precision over the
$N!$ orders is

$$\frac{1}{N}\Bigl(H_N + \frac{(R - 1)(N - H_N)}{N - 1}\Bigr).$$

For $N = 1$, $R = 1$ and the second term is $0 \cdot 0/0 = 0$ with $x/0 = 0$: the mean is $1$.

Source: derived here; the expected average precision of a random ranking is the
subject of Y. Bestgen, *Exact Expected Average Precision of the Random Baseline for System
Evaluation*, The Prague Bulletin of Mathematical Linguistics 103, 2015. -/
theorem expect_averagePrecision {N : ℕ} (rel : Fin N → Prop) [DecidablePred rel]
    (hR : 1 ≤ #{d | rel d}) :
    𝔼 π : Equiv.Perm (Fin N), averagePrecision rel π =
      (harmonic N + (#{d | rel d} - 1 : ℝ) * (N - harmonic N) / (N - 1)) / N := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = #{d | rel d} := ⟨_, rfl⟩
  rw [← hRdef]
  set ind : Fin N → ℝ := fun a => if rel a then 1 else 0 with hind
  have hR0 : (1 : ℝ) ≤ R := by rw [hRdef]; exact_mod_cast hR
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hR
    · exact h
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  -- the sum of the indicators is the number of relevant documents
  have hsumind : ∑ a, ind a = R := by
    simp only [hind, hRdef, Finset.natCast_card_filter]
  -- average precision as a weighted sum of products of indicators
  have hAP : ∀ π : Equiv.Perm (Fin N), averagePrecision rel π =
      (∑ i : Fin N, (1 / ((i : ℝ) + 1)) *
        ∑ j : Fin (i + 1), ind (π i) * ind (π (Fin.castLE i.isLt j))) / R := by
    intro π
    unfold averagePrecision precisionAt
    rw [hRdef]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : rel (π i)
    · simp only [hi, ite_true, Nat.add_one_ne_zero, ite_false, hind, one_mul,
        Finset.natCast_card_filter]
      push_cast
      ring
    · simp [hi, hind]
  -- the two expectations of products of indicators
  have hone : ∀ i : Fin N, 𝔼 π : Equiv.Perm (Fin N), ind (π i) * ind (π i) = R / N := by
    intro i
    have : ∀ a, ind a * ind a = ind a := fun a => by
      simp only [hind]; split_ifs <;> norm_num
    simp_rw [this]
    rw [expect_perm_apply i ind, Fintype.expect_eq_sum_div_card, hsumind, Fintype.card_fin]
  have htwo : ∀ i k : Fin N, k ≠ i →
      𝔼 π : Equiv.Perm (Fin N), ind (π i) * ind (π k) = (R * R - R) / (N * (N - 1)) := by
    intro i k hki
    rw [expect_perm_apply_two (Ne.symm hki) (fun a b => ind a * ind b)]
    congr 1
    have : ∀ a : Fin N, ∑ b with b ≠ a, ind a * ind b = ind a * R - ind a * ind a := by
      intro a
      rw [← Finset.mul_sum, ← hsumind, Finset.filter_ne' Finset.univ a,
        Finset.sum_erase_eq_sub (Finset.mem_univ a)]
      ring
    simp_rw [this]
    have hsq : ∀ a, ind a * ind a = ind a := fun a => by
      simp only [hind]; split_ifs <;> norm_num
    simp_rw [hsq]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumind]
  -- the inner sum over the first `i + 1` ranks
  have hinner : ∀ i : Fin N, ∑ j : Fin (i + 1),
      𝔼 π : Equiv.Perm (Fin N), ind (π i) * ind (π (Fin.castLE i.isLt j)) =
        (i : ℝ) * ((R * R - R) / (N * (N - 1))) + R / N := by
    intro i
    rw [Fin.sum_univ_castSucc]
    have hlast : Fin.castLE i.isLt (Fin.last (i : ℕ)) = i := Fin.ext (by simp)
    rw [hlast, hone i]
    have hlt : ∀ j : Fin (i : ℕ), Fin.castLE i.isLt (Fin.castSucc j) ≠ i := fun j h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castLE, Fin.val_castSucc] at this
      exact absurd this (Nat.ne_of_lt j.isLt)
    simp_rw [fun j => htwo i _ (hlt j)]
    simp
  have hH : ∑ i : Fin N, 1 / ((i : ℝ) + 1) = harmonic N := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((i : ℝ) + 1)) N]
    push_cast [harmonic]
    simp [one_div]
  have hH' : ∑ i : Fin N, 1 / ((i : ℝ) + 1) * i = N - harmonic N := by
    rw [← hH]
    have : ∀ i : Fin N, 1 / ((i : ℝ) + 1) * i = 1 - 1 / ((i : ℝ) + 1) := fun i => by
      field_simp
      ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib]
    simp
  have hRne : R ≠ 0 := by linarith
  simp_rw [hAP]
  rw [← Finset.expect_div, Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect, Finset.expect_sum_comm, hinner]
  have hsplit : ∑ i : Fin N, 1 / ((i : ℝ) + 1) * ((i : ℝ) * ((R * R - R) / (N * (N - 1))) + R / N) =
      (∑ i : Fin N, 1 / ((i : ℝ) + 1) * i) * ((R * R - R) / (N * (N - 1))) +
        (∑ i : Fin N, 1 / ((i : ℝ) + 1)) * (R / N) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit, hH, hH', div_eq_iff hRne, ← div_div]
  ring

end Cslib.InformationRetrieval
