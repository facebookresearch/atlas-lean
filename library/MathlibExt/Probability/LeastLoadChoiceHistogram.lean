/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Load-level transitions with multiple bucket choices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan uses one
hash address in the static dictionary. The alternative-choice experiment and exact finite
occupancy transition law here use independent candidate addresses.
-/

@[expose] public section
namespace MathlibExt.Probability.LeastLoadChoiceHistogram
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **Candidate mass above a height.** Given the current bucket loads and the address
law of one candidate, collect the mass of buckets with at least $k$ occupants. Uniform
addresses give the usual fraction of buckets at or above this level.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan uses random
bucket assignments. This tail instead describes the pre-insertion load seen by one fresh
candidate. -/
noncomputable def tail (p : K → ℝ) (L : K → ℕ) (k : ℕ) := ∑ b with k ≤ L b,p b

/-- **One placement increases a bucket count by one.** The location is the chosen
bucket, not necessarily the first candidate. Equal-load choices may be resolved in any
fashion. Only one entry of the load vector is modified.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. The source
discusses finite dictionary storage. This update describes a multiple-choice placement rather
than a collision-free static table. -/
def bump (L : K → ℕ) (b : K) (i : K) := L i+if i=b then 1 else 0

/-- **Exact expected histogram increment.** Draw $d+1$ independent candidates from a
finite bucket law. Choose an index whose bucket has minimum load among them. For height
$k+1$, the number of buckets reaching this height increases by one just when the minimum
load is $k$. Its expected increment is the difference between the $(d+1)$-st powers of
two successive candidate tail masses. Ties can affect the selected bucket but not this
histogram formula. For a probability reading the supplied masses are nonnegative and sum
to one; the polynomial identity itself does not require normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan describes a
single hashed address. The multiple-choice minimum tail and its effect on the load histogram are
derived here. -/
theorem increment (p : K → ℝ) (L : K → ℕ) (d k : ℕ) (pick : (Fin (d + 1) → K) → Fin (d + 1))
    (best : ∀ (v : Fin (d + 1) → K) i, L (v (pick v)) ≤ L (v i)) :
    (∑ v : Fin (d + 1) → K,(∏ i,p (v i))*
      (((univ.filter (fun b ↦ k+1 ≤ bump L (v (pick v)) b)).card:ℝ)-
      (univ.filter (fun b ↦ k+1 ≤ L b)).card))=tail p L k^(d+1)-tail p L (k+1)^(d+1) := by
  classical
  have survival (t : ℕ) : (∑ v : Fin (d + 1) → K, if t ≤ L (v (pick v)) then ∏ i,p (v i) else 0)=
      tail p L t^(d+1) := by
    let f := fun i ↦ if t ≤ L i then p i else 0
    have eq (v : Fin (d + 1) → K) : (∏ i,f (v i))=
        if t ≤ L (v (pick v)) then ∏ i,p (v i) else 0 := by
      by_cases h : t ≤ L (v (pick v))
      · rw [ite_eq_left h]; apply prod_congr rfl; intro i _; exact ite_eq_left (h.trans (best v i))
      · rw [ite_eq_right h]; exact prod_eq_zero (mem_univ (pick v)) (ite_eq_right h)
    simp_rw [← eq]; rw [← Fintype.prod_sum]; simp [f,tail,sum_filter]
  have changeAt (b : K) : ((univ.filter (fun i ↦ k+1 ≤ bump L b i)).card:ℝ)-
      (univ.filter (fun i ↦ k+1 ≤ L i)).card=if L b=k then 1 else 0 := by
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,← sum_sub_distrib]
    rw [sum_eq_single b]
    · simp only [bump]; split_ifs <;> first | omega | norm_num
    · intro i _ ne; simp [bump,ne]
    · simp
  rw [← survival k,← survival (k+1),← sum_sub_distrib]; apply sum_congr rfl; intro v _
  rw [changeAt]; split_ifs <;> first | omega | ring

end MathlibExt.Probability.LeastLoadChoiceHistogram
