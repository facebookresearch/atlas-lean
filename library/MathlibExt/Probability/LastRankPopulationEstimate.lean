/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Population size from a uniform subset maximum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan estimates an oracle average
from independent points on a known population. The maximum-based inference for unknown size
without replacement is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.LastRankPopulationEstimate
open Finset

/-- **Observed last label.** Label the population from one through its size but encode the
sample as zero-based indices. Return zero for an empty sample and otherwise one plus its
largest index. The estimation statements use a positive sample size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. The oracle sampler in the source
uses independent uniform inputs. This numbered sampling-without-replacement statistic is local.
-/
def lastLabel (S : Finset ℕ) := if h : S.Nonempty then S.max' h + 1 else 0

/-- **Exact likelihood of a sample maximum.** Take the population $\{1,\ldots,N\}$ (in Lean,
the zero-based indices $0,\ldots,N-1$, with label one plus index as in `lastLabel`). For every
$m$ with $m+1≤N$, exactly $\binom m k$ of its $(k+1)$-element subsets have maximum $m+1$. The
top label must occur and the other $k$ labels may be any distinct smaller ones. The count
vanishes if the sample is too large for that maximum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. The textbook estimates an oracle
average. This fiber decomposition uses ordered labels and a fixed-size subset, not iid sampling.
-/
theorem fiber (N k m : ℕ) (hm : m < N) :
    #(((range N).powersetCard (k+1)).filter (fun S ↦ lastLabel S=m+1)) = m.choose k := by
  classical
  let A := (range m).powersetCard k
  have eq : ((range N).powersetCard (k+1)).filter (fun S ↦ lastLabel S=m+1) =
      A.image (insert m) := by
    ext S; simp only [mem_filter,mem_powersetCard,mem_image]; constructor
    · rintro ⟨⟨sub,sz⟩,maxeq⟩; have ne := card_pos.mp (show 0<S.card by omega)
      have top : S.max' ne=m := by simpa [lastLabel,ne] using maxeq
      have mem : m ∈ S := top ▸ max'_mem S ne
      refine ⟨S.erase m,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase mem⟩
      · intro x hx; have le := le_max' S x (mem_of_mem_erase hx); rw [top] at le
        exact mem_range.mpr (lt_of_le_of_ne le (ne_of_mem_erase hx))
      · rw [card_erase_of_mem mem,sz]; omega
    · rintro ⟨T,hT,rfl⟩; obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
      have no : m ∉ T := fun h ↦ (lt_irrefl _) (mem_range.mp (sub h))
      refine ⟨⟨insert_subset (mem_range.mpr hm) (sub.trans (range_mono hm.le)),by simp [no,sz]⟩,?_⟩
      have top : (insert m T).max' (insert_nonempty ..) = m := (max'_eq_iff ..).mpr
        ⟨mem_insert_self ..,fun x h ↦
          (mem_insert.mp h).elim (fun e ↦ e.le) (fun t ↦ (mem_range.mp (sub t)).le)⟩
      simp [lastLabel,top]
  rw [eq,card_image_of_injOn,card_powersetCard,card_range]
  intro u hu v hv e
  have nu : m ∉ u := fun h ↦ (lt_irrefl _) (mem_range.mp ((mem_powersetCard.mp hu).1 h))
  have nv : m ∉ v := fun h ↦ (lt_irrefl _) (mem_range.mp ((mem_powersetCard.mp hv).1 h))
  simpa [nu,nv] using congrArg (fun s : Finset ℕ ↦ s.erase m) e

/-- **Bias-correct the maximum.** For a positive sample of $k+1$ labels, multiply its
one-based maximum by $(k+2)/(k+1)$ and subtract one. This statistic estimates the population
size, whereas the raw maximum systematically misses unseen larger labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. This estimate is derived for a
numbered finite population; it is not the source's empirical-mean algorithm. -/
noncomputable def estimate (k m : ℕ) : ℝ := ((k:ℝ)+2)*m/(k+1)-1

/-- **Unbiasedness and uniqueness from the maximum counts.** Take the population
$\{1,\ldots,N\}$ and samples of size $k+1$. For every $N$, the sum over $m<N$ of
$\binom m k$ times the estimate at $m+1$ equals $\binom{N}{k+1}\,N$. By `fiber`, $\binom m k$
is the number of $(k+1)$-subsets of $\{1,\ldots,N\}$ with maximum $m+1$, so for $N≥k+1$,
dividing by $\binom{N}{k+1}$ says that the estimate has expectation $N$ under uniform sampling
of a $(k+1)$-subset. Conversely, any real function $f$ for which the same sum with $f(m+1)$ in
place of the estimate equals $\binom{N}{k+1}\,N$ for every $N>k$ agrees with the estimate at
$m+1$ for every $m≥k$. This does not assert uniqueness among rules seeing the entire sample.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. The source studies estimating a
bounded oracle mean with high probability. This unbiasedness certificate for unknown population
size is derived here. -/
theorem unbiased (k : ℕ) :
    (∀ N : ℕ, (∑ m ∈ range N, (m.choose k : ℝ)*estimate k (m+1)) = (N.choose (k+1) : ℝ)*N) ∧
      ∀ f : ℕ → ℝ, (∀ N, k<N → (∑ m ∈ range N, (m.choose k : ℝ)*f (m+1)) = (N.choose (k+1) : ℝ)*N) →
        ∀ m, k ≤ m → f (m+1)=estimate k (m+1) := by
  have e (N : ℕ) : (∑ m ∈ range N, (m.choose k : ℝ)*estimate k (m+1)) = (N.choose (k+1) : ℝ)*N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,ih,Nat.choose_succ_succ]; push_cast; unfold estimate
      by_cases h : k ≤ N
      · have id := congrArg (fun n : ℕ ↦ (n:ℝ)) (Nat.choose_succ_right_eq N k)
        simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at id
        field_simp; push_cast; nlinarith only [id]
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),
        Nat.choose_eq_zero_of_lt (show N<k+1 by omega)]
  refine ⟨e,?_⟩; intro f H m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have z := H (m+1) (by omega); rw [← e (m+1),sum_range_succ,sum_range_succ] at z
    have prior : (∑ j ∈ range m, (j.choose k : ℝ)*f (j+1)) =
        ∑ j ∈ range m, (j.choose k : ℝ)*estimate k (j+1) := by
      apply sum_congr rfl; intro j hj; by_cases h : k ≤ j
      · rw [ih j (mem_range.mp hj) h]
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
    rw [prior] at z; have pos : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hm
    exact (mul_left_cancel₀ pos.ne') (add_left_cancel z)

end MathlibExt.Probability.LastRankPopulationEstimate
