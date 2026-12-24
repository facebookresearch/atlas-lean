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
# Exact conditional bits from two categorical draws

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, iid biased sources and Definition 6.1, pp. 167–168. Vadhan discusses deterministic
extraction from biased coin sources. Here the alphabet can be any finite set and the
classification concerns a two-draw rule with an explicit abstention outcome.
-/

@[expose] public section
namespace MathlibExt.Probability.CategoricalPairFairAbstention
open Finset
variable {I : Type*} [Fintype I]

/-- **Signed output imbalance.** For weights `p` on a finite alphabet and a score `s` on pairs,
the double sum $\sum_i\sum_j p_ip_js_{ij}$. When `p` is a probability vector and `s` takes
values in `{-1, 0, 1}` (the two bit outputs and abstention), `imbalance p s` is the probability
of output `1` minus that of output `-1`. Vanishing is then exact conditional fairness whenever
the chance of accepting is positive; it also covers the always-abstaining rule.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, iid biased sources and Definition 6.1, pp. 167–168. Vadhan discusses iid biased sources.
Here one categorical law supplies both independent draws. -/
noncomputable def imbalance (p : I → ℝ) (s : I → I → ℝ) := ∑ i,∑ j,p i*p j*s i j

/-- **Universal fairness on pairs is skew symmetry.** For a finite alphabet, a rule
balances its positive and negative outputs for every iid categorical law precisely when its
score matrix is antisymmetric. Testing point masses fixes the diagonal; testing an equal
mixture of each pair of point masses then fixes the reverse entry. The identity also applies
to arbitrary real-valued scores, where zero expectation alone is not a fair-bit assertion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, iid biased sources and Definition 6.1, pp. 167–168. These pages contain the motivation,
von Neumann's binary rule (one antisymmetric rule) and the definition of an extractor for a class
of sources. The equivalence stated here, zero imbalance for every law exactly when the score
matrix is antisymmetric, is not on them. -/
theorem universal (s : I → I → ℝ) :
    (∀ p : I → ℝ,(∀ i, 0 ≤ p i) → (∑ i,p i)=1 → imbalance p s=0) ↔ ∀ i j,s i j= -s j i := by
  classical
  let pt := fun (a i : I) ↦ if a=i then (1:ℝ) else 0
  have point (a : I) (g : I → ℝ) : (∑ i,pt a i*g i)=g a := by simp [pt,ite_mul]
  have pair (a b : I) (g : I → ℝ) : (∑ i,((pt a i+pt b i)/2)*g i)=(g a+g b)/2 := by
    simp_rw [div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,point]
  constructor
  · intro all
    have diag i : s i i=0 := by
      have h := all (pt i) (by intro j; dsimp [pt]; split_ifs <;> norm_num) (by simp [pt])
      unfold imbalance at h; simp_rw [mul_assoc,← mul_sum,point] at h; exact h
    intro i j; let p := fun k ↦ (pt i k+pt j k)/2
    have pn k : 0 ≤ p k := by dsimp [p,pt]; split_ifs <;> norm_num
    have ps : ∑ k,p k=1 := by dsimp [p]; rw [← sum_div,sum_add_distrib]; simp [pt]
    have h := all p pn ps; unfold imbalance at h
    simp_rw [mul_assoc,← mul_sum,show ∀ f : I → ℝ,(∑ k,p k*f k)=(f i+f j)/2 from pair i j,diag] at h
    linarith
  · intro skew p _ _; have e : imbalance p s= -imbalance p s := by
      unfold imbalance
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]; apply sum_congr rfl
      intro i _; rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _
      rw [skew j i]; ring
    linarith

/-- **All unequal pairs can be accepted, and no antisymmetric rule accepts more.** For a finite
linearly ordered alphabet and a probability vector `p`, the score `ordered`, equal to `1` when
`i < j`, `-1` when `j < i` and `0` on ties, is antisymmetric. Its expected absolute value
`imbalance p (fun i j ↦ |ordered i j|)` equals `1 - ∑ i, p i ^ 2`. Every antisymmetric real
score `s` with `|s i j| ≤ 1` has expected absolute value at most that. For a score with values
in `{-1, 0, 1}`, this expected absolute value is the probability of not abstaining.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, iid biased sources and Definition 6.1, pp. 167–168. The cited passage contains von
Neumann's two-bit rule and its rate, which is the binary case of the attainment clause. The
upper bound and the general finite alphabet are not on the cited pages. -/
theorem acceptance [LinearOrder I] (p : I → ℝ) (pn : ∀ i, 0 ≤ p i) (ps : ∑ i, p i = 1) :
    let ordered := fun i j : I ↦ if i < j then (1:ℝ) else if j < i then -1 else 0
    (∀ i j,ordered i j= -ordered j i) ∧ imbalance p (fun i j ↦ |ordered i j|)=1-∑ i,(p i)^2 ∧
      ∀ s : I → I → ℝ,(∀ i j,s i j= -s j i) → (∀ i j,|s i j| ≤ 1) →
        imbalance p (fun i j ↦ |s i j|) ≤ imbalance p (fun i j ↦ |ordered i j|) := by
  intro o
  have absO i j : |o i j|=if i=j then 0 else 1 := by
    rcases lt_trichotomy i j with h|h|h <;> simp [o,h,ne_of_lt,ne_of_gt]; grind
  constructor
  · intro i j; dsimp [o]; split_ifs <;> grind
  constructor
  · have term i j : p i*p j*(if i=j then 0 else 1)=p i*p j-(if i=j then (p i)^2 else 0) := by
      split_ifs with h
      · subst j; ring
      · ring
    unfold imbalance
    simp_rw [absO,term,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,ps,mul_one]; rw [ps]
  · intro s skew bound; apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pn i) (pn j))
    change |s i j| ≤ |o i j|; rw [absO]
    by_cases e : i=j
    · subst j; simp [show s i i=0 by linarith [skew i i]]
    · simpa [e] using bound i j

end MathlibExt.Probability.CategoricalPairFairAbstention
