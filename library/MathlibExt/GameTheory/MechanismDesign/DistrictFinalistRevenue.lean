/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Revenue lost by district qualification in a second-price auction -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DistrictFinalistRevenue

open Finset

/-- **Number of top-rank subsets confined to one district.** District $j$ contains $s_j$
bidders. If a set of $r>0$ top ranks is a uniformly random $r$-subset of the bidders, each
such subset is equally likely. The sum of district binomial coefficients counts subsets
inside one district, assuming the districts are disjoint. Divide by the binomial coefficient
for the whole population to get the collision probability. Fixed rank tie-breaking is allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, gives the second-price
payment. District qualification and its collision count are defined here. -/
def collisions {J : Type*} [Fintype J] (s : J → ℕ) (r : ℕ) := ∑ j, (s j).choose r

/-- **A rank-gap formula for finalist revenue loss.** Order bids $v_1≥\cdots≥v_N$,
with at least two nonempty districts. The highest bidder wins even after each district
qualifies only its best bidder. If $k≥2$ is the rank of the first bidder outside the top
bidder's district, the loss relative to the ordinary second-price sale is $v_2-v_k$.
This is the sum of $v_r-v_{r+1}$ for $2≤r<k$. Under a uniformly random partition with
fixed district sizes $s_j$, the expected loss weights each gap for $2≤r<N$ by
$\sum_j\binom{s_j}{r}/\binom Nr$, because $r<k$ means the top $r$ bidders share a
district. The counting statement below allows arbitrary disjoint district sets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, charges the runner-up
bid. The rank-gap identity and the district subset count are proved here. -/
theorem ranks {I J : Type*} [Fintype J] [DecidableEq I] (district : J → Finset I)
    (dis : ∀ i j, i ≠ j → Disjoint (district i) (district j)) (r : ℕ) (pos : 0 < r)
    (v : ℕ → ℝ) (n k : ℕ) (lo : 2 ≤ k) (hi : k ≤ n) :
    (univ.biUnion (fun j => (district j).powersetCard r)).card =
      collisions (fun j => (district j).card) r ∧
      v 2 - v k=∑ t ∈ Ico 2 n, if t<k then v t - v (t + 1) else 0 := by
  classical
  constructor
  · have sep : (↑(univ : Finset J) : Set J).PairwiseDisjoint
        (fun j => (district j).powersetCard r) := by
      intro i _ j _ ne; rw [Function.onFun, disjoint_left]; intro S a b
      obtain ⟨sa, size⟩ := mem_powersetCard.mp a; have sb := (mem_powersetCard.mp b).1
      obtain ⟨x, hx⟩ := card_pos.mp (size ▸ pos : 0 < S.card)
      exact disjoint_left.mp (dis i j ne) (sa hx) (sb hx)
    rw [card_biUnion sep]; simp [collisions, card_powersetCard]
  · rw [← sum_filter]; have clip : (Ico 2 n).filter (fun i => i<k)=Ico 2 k := by
      ext i; simp only [mem_filter, mem_Ico]; omega
    rw [clip]; clear clip hi
    induction k, lo using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      rw [sum_Ico_succ_top h,← ih]; ring

/-- **Mean shortfall from prefix collision probabilities.** In a finite law of auctions with
the same bid vector in every outcome, let $k$ be the rank of the first finalist outside the
winning district. If $k$ is between two and $N$ inclusive, the mean revenue loss is the sum
of the rank gaps times the tail masses $\Pr(k>r)$ for $2≤r<N$. This holds without independent
district labels. For fixed district sizes in a uniform random partition, use the
confined-subset counts divided by the number of equally likely top-rank subsets. Unnormalized
weights give the corresponding weighted sum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, gives the runner-up
payment. The expectation over district qualifications is proved here. -/
theorem mean {T : Type*} [Fintype T] (p : T → ℝ) (v : ℕ → ℝ) (k : T → ℕ) (n : ℕ)
    (bounds : ∀ t, 2 ≤ k t ∧ k t ≤ n) :
    (∑ t, p t * (v 2 - v (k t)))=
      ∑ r ∈ Ico 2 n, (v r - v (r + 1)) * (∑ t, if r < k t then p t else 0) := by
  classical
  have line t := (ranks (fun _ : Unit => (∅ : Finset Unit)) (by simp) 1 (by decide) v n (k t)
    (bounds t).1 (bounds t).2).2
  simp_rw [line, mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro t _; split_ifs <;> ring

/-- **Moving one district place from a larger to a smaller district.** For each rank
$r+1≥2$, moving one place from a district of size $a+1$ to one of size $b$, with $b≤a$,
reduces the number of confined top subsets by $\binom ar-\binom br$. Consequently, with
fixed ranked bids, at least two nonempty districts, and a uniform random partition for each
size vector, the expected revenue loss cannot increase. The exact loss reduction is the sum
of these count differences times the corresponding nonnegative rank gaps divided by the
total subset counts. It vanishes precisely when each positive rank gap has equal
binomial coefficients in the two reduced district sizes. Other districts cancel from this
difference. Only ranks up to the total population enter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, supplies the payment
rule. The seat-transfer comparison for finalist qualification is proved here. -/
theorem transfer (a b N : ℕ) (size : b ≤ a) (w : ℕ → ℝ) (nn : ∀ r, 0 ≤ w r)
    (other : ℕ → ℕ) :
    let loss := fun (x y : ℕ) =>
      ∑ r ∈ Ico 1 N, w r * ((x.choose (r + 1) : ℝ) + y.choose (r + 1) + other r)/
        (N.choose (r + 1) : ℝ)
    let diff := fun r => ((a.choose r : ℝ) - b.choose r) / (N.choose (r + 1) : ℝ)
    loss (a + 1) b - loss a (b + 1)=(∑ r ∈ Ico 1 N, w r * diff r) ∧
      loss a (b + 1) ≤ loss (a + 1) b ∧
      (loss a (b + 1)=loss (a + 1) b ↔ ∀ r ∈ Ico 1 N, 0 < w r → a.choose r=b.choose r) := by
  intro loss diff
  have eq : loss (a + 1) b - loss a (b + 1)=∑ r ∈ Ico 1 N, w r * diff r := by
    dsimp [loss, diff]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro r _
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ]; push_cast; ring
  have positive r (hr : r ∈ Ico 1 N) : (0 : ℝ) < N.choose (r + 1) := by
    exact_mod_cast Nat.choose_pos (mem_Ico.mp hr).2
  have nd r : 0 ≤ diff r :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_choose r size))
    (Nat.cast_nonneg _)
  have term r : 0 ≤ w r * diff r := mul_nonneg (nn r) (nd r)
  refine ⟨eq, by linarith [sum_nonneg (s := Ico 1 N) fun r _ => term r], ?_⟩
  constructor
  · intro ties r hr wp; have z : (∑ r ∈ Ico 1 N, w r * diff r)=0 := by linarith
    have v := (sum_eq_zero_iff_of_nonneg (fun i _ => term i)).1 z r hr
    have q := (mul_eq_zero.mp v).resolve_left wp.ne'; dsimp [diff] at q
    exact_mod_cast sub_eq_zero.mp ((div_eq_zero_iff.mp q).resolve_right (positive r hr).ne')
  · intro ties; have z (r) (hr : r ∈ Ico 1 N) : w r * diff r=0 := by
      rcases (nn r).eq_or_lt with e|e
      · simp [← e]
      · simp [diff, ties r hr e]
    rw [sum_eq_zero z] at eq; linarith

end MathlibExt.GameTheory.DistrictFinalistRevenue
