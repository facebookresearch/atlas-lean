/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Worst-case mark allocation for fixed stratified sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle scores, p. 24; §3.5.4, sample variance expansion, pp. 68–69. Vadhan
estimates finite averages and expands sample covariances. The adversarial placement of a fixed
total of marks, not allocation of the sampler budget, is optimized here.
-/

@[expose] public section
namespace MathlibExt.Probability.FixedTotalStratumVarianceFrontier
open Finset
variable {I : Type*} [Fintype I]

/-- **One-read-per-stratum variance.** If stratum $i$ has $n_i$ sites and $a_i$
marked sites, weighting its uniform bit read by $n_i$ gives variance $a_i(n_i-a_i)$.
Assume $0≤a_i≤n_i$ throughout. An empty stratum has zero marks and contributes zero.
For independent strata, add the variances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle scores, p. 24; §3.5.4, sample variance expansion, pp. 68–69. Vadhan
estimates a finite mean and expands second moments of sampled scores. The design here draws once
in each nonempty stratum to estimate a total. -/
def noise (n a : I → ℤ) := ∑ i,a i*(n i-a i)

/-- **Worst allocation of a fixed marked total.** Fix stratum sizes $n_i$ and an
admissible integer mark profile. Its design variance is maximal among the admissible profiles
$b$ of the same total, those with $0≤b_i≤n_i$ for every $i$, exactly when every possible
single-mark transfer has nonpositive gain.
In particular an extra mark at any nonfull stratum has marginal gain no greater than
the loss of deleting the last mark at any nonempty stratum. This test allows ties and
zero-capacity strata. It optimizes the unknown marked population, not the number of reads.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle scores, p. 24; §3.5.4, sample variance expansion, pp. 68–69. Vadhan
computes variance from sampled scores. The finite-population extremum under a common mark total
is proved here. -/
theorem worst (n a : I → ℤ) (lo : ∀ i, 0 ≤ a i) (hi : ∀ i, a i ≤ n i) :
    let add := fun i ↦ n i-2*a i-1; let drop := fun i ↦ n i-2*a i+1
    (∀ b : I → ℤ,(∀ i,0≤b i ∧ b i≤n i) → (∑ i,b i)=(∑ i,a i) → noise n b≤noise n a) ↔
      ∀ i j,a i<n i → 0<a j → add i≤drop j := by
  classical
  intro add drop; constructor
  · intro opt i j space stock; by_cases eq : i=j; · subst j; dsimp [add,drop]; omega
    let B := fun k ↦ a k+(if k=i then (1:ℤ) else 0)-(if k=j then 1 else 0)
    have fit k : 0≤B k ∧ B k≤n k := by dsimp [B]; split_ifs <;> subst_vars <;> grind
    have total : (∑ k,B k)=(∑ k,a k) := by dsimp [B]; rw [sum_sub_distrib,sum_add_distrib]; simp
    have step k : B k*(n k-B k)-a k*(n k-a k)=
        (if k=i then add i else 0)-(if k=j then drop j else 0) := by
      dsimp [B,add,drop]; split_ifs <;> subst_vars <;> first | contradiction | ring
    have diff : noise n B-noise n a=add i-drop j := by
      dsimp [noise]; rw [← sum_sub_distrib]; simp_rw [step,sum_sub_distrib]; simp
    have w := opt B fit total; omega
  · intro cert b fit total; by_cases same : b=a; · rw [same]
    let inc := univ.filter (fun i ↦ a i<b i)
    have live : inc.Nonempty := by
      by_contra empty; have le i : b i≤a i := by
        by_contra! h; exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      apply same; funext i; apply (le i).eq_of_not_lt; intro lt
      exact (sum_lt_sum (fun k _ ↦ le k) ⟨i,mem_univ _,lt⟩).ne total
    obtain ⟨j,mem,best⟩ := exists_max_image inc add live
    have jspace := (mem_filter.mp mem).2.trans_le (fit j).2
    let t := add j
    have each i : b i*(n i-b i)-a i*(n i-a i)≤t*(b i-a i) := by
      by_cases plus : a i<b i
      · have le : add i≤t := best i (mem_filter.mpr ⟨mem_univ _,plus⟩)
        have z : 0≤(b i-a i)*(b i-a i-1) := mul_nonneg (by omega) (by omega)
        dsimp only [add] at le; nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr plus.le)]
      · by_cases equal : b i=a i; · rw [equal]; ring_nf; omega
        have less : b i<a i := by omega
        have le : t≤drop i := cert j i jspace ((fit i).1.trans_lt less)
        have z : 0≤(a i-b i)*(a i-b i-1) := mul_nonneg (by omega) (by omega)
        dsimp only [drop] at le; nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr less.le)]
    have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) ↦ each i)
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,total,sub_self,mul_zero] at h
    exact sub_nonpos.mp h

end MathlibExt.Probability.FixedTotalStratumVarianceFrontier
