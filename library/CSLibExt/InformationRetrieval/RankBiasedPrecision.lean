/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Analysis.SpecificLimits.DiscountedSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-biased precision: the residual after judging the first ranks, and the reader it models

A ranking gives each rank $1, 2, \dots$ a relevance $r_1, r_2, \dots$ in $[0, 1]$. For a patience
$0 \le p < 1$, rank-biased precision weights rank $k$ by $(1 - p)p^{k - 1}$:
$\mathrm{RBP} = (1 - p) \sum_k r_k p^{k - 1}$. Only the first ranks can be judged; how far can the
judgments that are missing move the measure?

* `rbp`: rank-biased precision $(1 - p) \sum_k r_k p^{k - 1}$ of the relevances $r_1, r_2, \dots$.
* `rbp_mem_Icc`: for $0 \le p < 1$ and relevances in $[0, 1]$, rank-biased precision lies in
  $[0, 1]$.
* `rbp_residual`: for $0 \le p < 1$, after judging the first $d$ ranks, every completion of the
  judgments with relevances in $[0, 1]$ has rank-biased precision between the value with $0$ beyond
  rank $d$ and that value plus $p^d$, and the completion with $1$ beyond rank $d$ reaches the upper
  end.
* `rbp_eq_integral`: for $0 \le p < 1$ and relevances in $[0, 1]$, and a reader who looks at rank
  $1$ and goes on to each next rank with probability $p$, independently, rank-biased precision is
  the mean relevance of the last rank read; the mean total relevance read is rank-biased precision
  divided by $1 - p$, and the mean number of ranks read is $1/(1 - p)$.

**Reading.** With patience $1/2$, one relevant document at rank $1$ gives rank-biased precision
$1/2$, and the reader looks at $2$ ranks on average; every rank relevant gives $1$ for every
patience. With patience $4/5$, the judgments of the first $10$ ranks fix the measure up to
$(4/5)^{10} = 1048576/9765625$ (tests).

## References

* A. Moffat and J. Zobel, *Rank-biased precision for measurement of retrieval effectiveness*, ACM
  Transactions on Information Systems 27(1), 2008.
-/

@[expose] public section

namespace Cslib.InformationRetrieval

open Finset MeasureTheory ProbabilityTheory

/-- **Rank-biased precision.** For a real $p$ and relevances $r_1, r_2, \dots$ of the ranks
$1, 2, \dots$, the value $(1 - p) \sum_k r_k p^{k - 1}$; the relevance of rank $k$ is the value of
the sequence at $k - 1$, and the sum is $0$ when it does not converge, as Lean's infinite sums are.

Source: introduced here, as notation, for the measure of A. Moffat and J. Zobel, *Rank-biased
precision for measurement of retrieval effectiveness*, ACM Transactions on Information Systems
27(1), 2008. -/
noncomputable def rbp (p : ℝ) (r : ℕ → ℝ) : ℝ := (1 - p) * ∑' i, r i * p ^ i

section

variable {p : ℝ}

-- A weighted sum of bounded terms with geometric weights converges.
private theorem summable_mul_pow (hp : 0 ≤ p) (hp1 : p < 1) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) : Summable fun i => r i * p ^ i :=
  (MathlibExt.DiscountedSum.summable_discounted hp hp1 (M := 1)
    fun t => abs_le.2 ⟨by linarith [(hr t).1], (hr t).2⟩).congr fun _ => mul_comm _ _

-- The rank-biased precision of the relevance `1` at every rank is `1`.
private theorem rbp_one (hp : 0 ≤ p) (hp1 : p < 1) : rbp p (fun _ => 1) = 1 := by
  have h : (1 : ℝ) - p ≠ 0 := by linarith
  simp only [rbp, one_mul, tsum_geometric_of_lt_one hp hp1]
  field_simp

-- Splitting the sum after `d` ranks.
private theorem rbp_split (hp : 0 ≤ p) (hp1 : p < 1) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    rbp p r = (1 - p) * ∑ i ∈ range d, r i * p ^ i + (1 - p) * ∑' i, r (i + d) * p ^ (i + d) := by
  rw [rbp, ← (summable_mul_pow hp hp1 hr).sum_add_tsum_nat_add d, mul_add]

/-- **For a patience $0 \le p < 1$ and relevances in $[0, 1]$, rank-biased precision lies in
$[0, 1]$.** Let $0 \le p < 1$ and let $r_k \in [0, 1]$ for every rank $k \ge 1$. Then
$0 \le (1 - p) \sum_k r_k p^{k - 1} \le 1$.

Source: in substance, A. Moffat and J. Zobel, *Rank-biased precision for measurement of retrieval
effectiveness*, ACM Transactions on Information Systems 27(1), 2008. -/
theorem rbp_mem_Icc (hp : 0 ≤ p) (hp1 : p < 1) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) : rbp p r ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  refine ⟨mul_nonneg h1 (tsum_nonneg fun i => mul_nonneg (hr i).1 (pow_nonneg hp i)), ?_⟩
  rw [← rbp_one hp hp1]
  refine mul_le_mul_of_nonneg_left ?_ h1
  refine (summable_mul_pow hp hp1 hr).tsum_le_tsum (fun i => ?_)
    (summable_mul_pow hp hp1 fun _ => ⟨zero_le_one, le_rfl⟩)
  exact mul_le_mul_of_nonneg_right (hr i).2 (pow_nonneg hp i)

/-- **After judging the first $d$ ranks, every completion of the judgments has rank-biased precision
between the value with $0$ beyond $d$ and that value plus $p^d$, both ends reached.** Let
$0 \le p < 1$, $d \ge 0$, and let $r_k \in [0, 1]$ for every rank $k \ge 1$. Let $\mathrm{RBP}_0$
and $\mathrm{RBP}_1$ be the rank-biased precisions of the relevances equal to $r_k$ for $k \le d$
and to $0$, respectively $1$, beyond rank $d$. Then

$$\mathrm{RBP}_0 \le \mathrm{RBP} \le \mathrm{RBP}_0 + p^d,$$

and $\mathrm{RBP}_1 = \mathrm{RBP}_0 + p^d$.

Source: in substance, the residual of A. Moffat and J. Zobel, *Rank-biased precision for measurement
of retrieval effectiveness*, ACM Transactions on Information Systems 27(1), 2008. -/
theorem rbp_residual (hp : 0 ≤ p) (hp1 : p < 1) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    rbp p (fun i => if i < d then r i else 0) ≤ rbp p r ∧
      rbp p r ≤ rbp p (fun i => if i < d then r i else 0) + p ^ d ∧
      rbp p (fun i => if i < d then r i else 1) = rbp p (fun i => if i < d then r i else 0) + p ^ d
    := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  have hne : (1 : ℝ) - p ≠ 0 := by linarith
  have hr0 : ∀ i, (if i < d then r i else 0) ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    split_ifs
    · exact hr i
    · exact ⟨le_rfl, zero_le_one⟩
  have hr1 : ∀ i, (if i < d then r i else 1) ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    split_ifs
    · exact hr i
    · exact ⟨zero_le_one, le_rfl⟩
  have hpre0 : ∑ i ∈ range d, (if i < d then r i else 0) * p ^ i = ∑ i ∈ range d, r i * p ^ i :=
    sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  have hpre1 : ∑ i ∈ range d, (if i < d then r i else 1) * p ^ i = ∑ i ∈ range d, r i * p ^ i :=
    sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  have htail0 : ∑' i, (if i + d < d then r (i + d) else 0) * p ^ (i + d) = 0 := by
    simp
  have htail1 : (1 - p) * ∑' i, (if i + d < d then r (i + d) else 1) * p ^ (i + d) = p ^ d := by
    simp only [show ∀ i, ¬ (i + d < d) from fun i => by omega, ite_false, one_mul, pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hp hp1]
    field_simp
  have htail : 0 ≤ ∑' i, r (i + d) * p ^ (i + d) ∧
      (1 - p) * ∑' i, r (i + d) * p ^ (i + d) ≤ p ^ d := by
    refine ⟨tsum_nonneg fun i => mul_nonneg (hr _).1 (pow_nonneg hp _), ?_⟩
    rw [← htail1]
    refine mul_le_mul_of_nonneg_left ?_ h1
    have hs : Summable fun i => r (i + d) * p ^ (i + d) :=
      (summable_nat_add_iff d).2 (summable_mul_pow hp hp1 hr)
    have hs1 : Summable fun i => (if i + d < d then r (i + d) else 1) * p ^ (i + d) :=
      (summable_nat_add_iff d).2 (summable_mul_pow hp hp1 hr1)
    refine hs.tsum_le_tsum (fun i => ?_) hs1
    simp only [show ¬ (i + d < d) from by omega, ite_false, one_mul]
    exact mul_le_mul_of_nonneg_right (hr _).2 (pow_nonneg hp _) |>.trans_eq (one_mul _)
  rw [rbp_split hp hp1 hr d, rbp_split hp hp1 hr0 d, rbp_split hp hp1 hr1 d, hpre0, hpre1,
    htail0, htail1]
  refine ⟨?_, ?_, by ring⟩
  · nlinarith [htail.1]
  · linarith [htail.2]

/-- **For a reader who looks at rank $1$ and goes on to each next rank with probability $p$,
independently, rank-biased precision is the mean relevance of the last rank read.** Let
$0 \le p < 1$, let $r_k \in [0, 1]$ for every rank $k \ge 1$, and let the reader stop after rank
$n + 1$ with probability $p^n(1 - p)$: the number $n$ of times the reader goes on has the geometric
law of success probability $1 - p$, and the reader reads $n + 1$ ranks. Then rank-biased precision
is the mean of $r_{n + 1}$; the mean of $r_1 + \dots + r_{n + 1}$, the total relevance read, is
rank-biased precision divided by $1 - p$; and the mean number $n + 1$ of ranks read is $1/(1 - p)$.

Source: in substance, the user model of A. Moffat and J. Zobel, *Rank-biased precision for
measurement of retrieval effectiveness*, ACM Transactions on Information Systems 27(1), 2008. -/
theorem rbp_eq_integral (hp : 0 ≤ p) (hp1 : p < 1) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) :
    rbp p r = ∫ n, r n ∂geometricMeasure ⟨1 - p, by linarith, by linarith⟩ ∧
      ∫ n, ∑ i ∈ range (n + 1), r i ∂geometricMeasure ⟨1 - p, by linarith, by linarith⟩ =
        rbp p r / (1 - p) ∧
      ∫ n, ((n : ℝ) + 1) ∂geometricMeasure ⟨1 - p, by linarith, by linarith⟩ = 1 / (1 - p) := by
  have hne : (1 : ℝ) - p ≠ 0 := by linarith
  have hq : (⟨1 - p, by linarith, by linarith⟩ : unitInterval) ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    simp only [Set.Icc.coe_zero] at this
    exact hne this
  -- the integral against the geometric law as a weighted sum
  have hint : ∀ f : ℕ → ℝ, ∫ n, f n ∂geometricMeasure ⟨1 - p, by linarith, by linarith⟩ =
      (1 - p) * ∑' n, f n * p ^ n := fun f => by
    rw [integral_geometricMeasure hq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [smul_eq_mul]
    ring
  -- the second statement, for every relevance with values in `[0, 1]`
  have hcum : ∀ s : ℕ → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
      ∫ n, ∑ i ∈ range (n + 1), s i ∂geometricMeasure ⟨1 - p, by linarith, by linarith⟩ =
        rbp p s / (1 - p) := by
    intro s hs
    rw [hint, rbp]
    set A : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), s i with hA
    have hA0 : ∀ n, 0 ≤ A n := fun n => sum_nonneg fun i _ => (hs i).1
    have hA1 : ∀ n, A n ≤ n + 1 := fun n => by
      have := sum_le_sum fun i (_ : i ∈ range (n + 1)) => (hs i).2
      simpa using this
    have hsA : Summable fun n => A n * p ^ n := by
      have hb : Summable fun n : ℕ => ((n : ℝ) ^ 1 * p ^ n + p ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one 1 (by
          rw [Real.norm_eq_abs, abs_of_nonneg hp]; exact hp1)).add
          (summable_geometric_of_lt_one hp hp1)
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hA0 n) (pow_nonneg hp n))
        (fun n => ?_) hb
      have := mul_le_mul_of_nonneg_right (hA1 n) (pow_nonneg hp n)
      linarith
    have hss : Summable fun n => s n * p ^ n := summable_mul_pow hp hp1 hs
    -- shifting by one rank: `∑ A n pⁿ = ∑ sₙ pⁿ + p ∑ A n pⁿ`
    have hshift : ∑' n, A n * p ^ n = ∑' n, s n * p ^ n + p * ∑' n, A n * p ^ n := by
      have hss' : Summable fun n => s (n + 1) * p ^ (n + 1) := (summable_nat_add_iff 1).2 hss
      have hsplit : ∀ n, A (n + 1) * p ^ (n + 1) = s (n + 1) * p ^ (n + 1) + p * (A n * p ^ n) :=
        fun n => by
          simp only [hA]
          rw [sum_range_succ _ (n + 1)]
          ring
      conv_lhs => rw [hsA.tsum_eq_zero_add]
      rw [tsum_congr hsplit, hss'.tsum_add (hsA.mul_left p), tsum_mul_left,
        hss.tsum_eq_zero_add]
      simp only [hA, zero_add, range_one, sum_singleton, pow_zero]
      ring
    have h : ∑' n, A n * p ^ n = (∑' n, s n * p ^ n) / (1 - p) := by
      rw [eq_div_iff hne]
      linarith
    rw [h]
    field_simp
  refine ⟨?_, hcum r hr, ?_⟩
  · rw [hint, rbp]
  · have h := hcum (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
    rw [rbp_one hp hp1] at h
    rw [← h]
    congr 1
    funext n
    simp

end

end Cslib.InformationRetrieval
