/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Causality.CausalIdentification
public import Mathlib.Analysis.Convex.Jensen

/-!
# A sample without replacement is never more spread than one with replacement

A model is evaluated on $n$ questions of a benchmark of $N$ questions. One may draw $n$ different
questions, or draw $n$ questions independently and uniformly, possibly with repetitions. With the
questions as units and $c_i = 1$ when the model is right on question $i$, the measured accuracy is
the mean of the values of the drawn questions. Drawing different questions is never worse on
average: no convex loss of the measured accuracy is larger without replacement than with
replacement.

For a population of $N$ units with real values $c_i$, repeated values allowed, and $n \le N$:

* **The sum.** For every function $f$ convex on the whole line, the average of
  $f(\sum_{i \in S} c_i)$ over the sets $S$ of $n$ units is at most the average of
  $f(c_{i_1} + \dots + c_{i_n})$ over the $N^n$ sequences of $n$ units.
* **The mean.** The same holds with the sample mean in place of the sum.
* **Three errors.** The mean absolute error and the mean squared error of the sample mean about the
  population mean, and the mean excess of the sample mean over any threshold, are not larger without
  replacement than with replacement.

The exact variance and the exponential tail bound for sampling without replacement concern two
convex functions, a square and exponentials; here $f$ is any convex function.

## Main statements

* `randExp_convex_sum_le`: the sum.
* `randExp_convex_sampleMean_le`: the mean.
* `randExp_sampleMean_errors_le`: three errors.

## Proof

One draw without replacement is replaced by a uniform draw among all the units, one at a time. For a
sample $S$ of $m + 1$ units, the sum $\sum_{i \in S} c_i$ is the average, over a unit $j$ of $S$ and
another unit $i$ of $S$, of the sum over $S$ without $j$ plus $c_i$; by Jensen's inequality, a
sample of $m + 1$ different units is at most as spread, for a convex function of the sum, as a
sample of $m$ different units followed by one uniform draw among all the units. Removing a unit from
a sample of $m + 1$ units gives each pair of a sample of $m$ units and a unit outside it exactly
once, which turns the averages into one another. Applying this step $n$ times, each time to the
convex function shifted by the sum of the draws already made, replaces all the draws.

## References

* W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of the
  American Statistical Association 58, 1963 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Sampling

open MathlibExt.Probability.Causality Finset

variable {ι : Type*} [Fintype ι]

/-! ### Removing one unit from a sample -/

-- Removing a unit `j` from a sample `S` of `m + 1` units gives a sample of `m` units not
-- containing `j`, and every such pair arises once.
private theorem sum_powersetCard_succ_erase [DecidableEq ι] (m : ℕ) (H : Finset ι → ι → ℝ) :
    ∑ S ∈ univ.powersetCard (m + 1), ∑ j ∈ S, H (S.erase j) j =
      ∑ T ∈ univ.powersetCard m, ∑ j ∈ univ \ T, H T j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ ↦ ⟨x.1.erase x.2, x.2⟩) (fun x _ ↦ ⟨insert x.2 x.1, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, j⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and] at h ⊢
    refine ⟨?_, by simp⟩
    rw [card_erase_of_mem h.2, h.1, Nat.add_sub_cancel]
  · rintro ⟨T, j⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_sdiff, mem_univ] at h ⊢
    refine ⟨?_, mem_insert_self _ _⟩
    rw [card_insert_of_notMem h.2, h.1]
  · rintro ⟨S, j⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨T, j⟩ h
    simp only [mem_sigma, mem_sdiff, mem_univ, true_and] at h
    simp [erase_insert h.2]
  · rintro ⟨S, j⟩ _
    rfl

omit [Fintype ι] in
-- The sum over a sample is the average, over a unit `j` of the sample and another unit `i` of
-- the sample, of the sum over the sample without `j` plus the value of `i`; Jensen's inequality.
private theorem mul_le_sum_sum_erase [DecidableEq ι] (c : ι → ℝ) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {S : Finset ι} {m : ℕ} (hm : 1 ≤ m) (hS : S.card = m + 1) :
    ((m : ℝ) * (m + 1)) * g (∑ k ∈ S, c k) ≤
      ∑ j ∈ S, ∑ i ∈ S.erase j, g (∑ k ∈ S.erase j, c k + c i) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < (m : ℝ) * (m + 1) := by positivity
  have hcard : ∀ j ∈ S, ((S.erase j).card : ℝ) = m := fun j hj ↦ by
    rw [card_erase_of_mem hj, hS]
    simp
  -- the centre of mass
  have hcentre : ∑ j ∈ S, ∑ i ∈ S.erase j, (∑ k ∈ S.erase j, c k + c i) =
      ((m : ℝ) * (m + 1)) * ∑ k ∈ S, c k := by
    have h1 : ∀ j ∈ S, ∑ i ∈ S.erase j, (∑ k ∈ S.erase j, c k + c i) =
        (m + 1) * (∑ k ∈ S, c k - c j) := fun j hj ↦ by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard j hj, sum_erase_eq_sub hj]
      ring
    rw [Finset.sum_congr rfl h1, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hS]
    push_cast
    ring
  have hJ := hg.map_sum_le (t := S.sigma fun j ↦ S.erase j)
    (w := fun _ ↦ 1 / ((m : ℝ) * (m + 1)))
    (p := fun x ↦ ∑ k ∈ S.erase x.1, c k + c x.2) (fun _ _ ↦ by positivity)
    (by
      rw [sum_const, card_sigma, nsmul_eq_mul, Nat.cast_sum, Finset.sum_congr rfl hcard, sum_const,
        hS, nsmul_eq_mul]
      push_cast
      field_simp)
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  rw [← sum_sigma' S (fun j ↦ S.erase j) (fun j i ↦ ∑ k ∈ S.erase j, c k + c i), hcentre,
    ← sum_sigma' S (fun j ↦ S.erase j) (fun j i ↦ g (∑ k ∈ S.erase j, c k + c i))] at hJ
  rw [one_div, inv_mul_cancel_left₀ hpos.ne'] at hJ
  calc ((m : ℝ) * (m + 1)) * g (∑ k ∈ S, c k)
      ≤ ((m : ℝ) * (m + 1)) * (((m : ℝ) * (m + 1))⁻¹ *
          ∑ j ∈ S, ∑ i ∈ S.erase j, g (∑ k ∈ S.erase j, c k + c i)) := by
        exact mul_le_mul_of_nonneg_left hJ hpos.le
    _ = _ := by rw [mul_inv_cancel_left₀ hpos.ne']

/-! ### Replacing one draw without replacement by a draw with replacement -/

-- One step: a sample of `m + 1` different units is at most as spread, for a convex function of
-- the sum, as a sample of `m` different units followed by one uniform draw among all the units.
private theorem randExp_succ_le (c : ι → ℝ) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {m : ℕ} (hm : m + 1 ≤ Fintype.card ι) :
    randExp (m + 1) (fun S ↦ g (∑ k ∈ S, c k)) ≤
      randExp m (fun T ↦ (∑ i, g (∑ k ∈ T, c k + c i)) / Fintype.card ι) := by
  classical
  set N := Fintype.card ι with hN
  set G := ∑ S ∈ univ.powersetCard (m + 1), g (∑ k ∈ S, c k) with hG
  set B := ∑ T ∈ univ.powersetCard m, ∑ i ∈ T, g (∑ k ∈ T, c k + c i) with hB
  -- the draws outside the sample give the samples of `m + 1` units
  have hout : ∑ T ∈ univ.powersetCard m, ∑ i ∈ univ \ T, g (∑ k ∈ T, c k + c i) =
      (m + 1) * G := by
    rw [← sum_powersetCard_succ_erase m (fun T i ↦ g (∑ k ∈ T, c k + c i)), hG, mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [mem_powersetCard] at hS
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [sum_erase_add S c hj], sum_const, hS.2,
      nsmul_eq_mul]
    push_cast
    ring
  -- the draws inside the sample, by Jensen's inequality
  have hin : (m : ℝ) * (m + 1) * G ≤ (N - m) * B := by
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp [hB]
    rw [hG, mul_sum]
    calc ∑ S ∈ univ.powersetCard (m + 1), (m : ℝ) * (m + 1) * g (∑ k ∈ S, c k)
        ≤ ∑ S ∈ univ.powersetCard (m + 1), ∑ j ∈ S, ∑ i ∈ S.erase j,
            g (∑ k ∈ S.erase j, c k + c i) :=
          Finset.sum_le_sum fun S hS ↦ mul_le_sum_sum_erase c hg hm1 (mem_powersetCard.1 hS).2
      _ = ∑ T ∈ univ.powersetCard m, ∑ j ∈ univ \ T, ∑ i ∈ T, g (∑ k ∈ T, c k + c i) :=
          sum_powersetCard_succ_erase m (fun T _ ↦ ∑ i ∈ T, g (∑ k ∈ T, c k + c i))
      _ = (N - m) * B := by
          rw [hB, mul_sum]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rw [mem_powersetCard] at hT
          rw [sum_const, card_sdiff_of_subset (subset_univ T), card_univ, hT.2, nsmul_eq_mul,
            Nat.cast_sub (by omega)]
  -- the arithmetic of the binomial coefficients
  have hsplit : ∑ T ∈ univ.powersetCard m, (∑ i, g (∑ k ∈ T, c k + c i)) / N =
      ((m + 1) * G + B) / N := by
    rw [← sum_div, ← hout, hB, ← sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [sum_sdiff (subset_univ T)]
  have ha : (0 : ℝ) < N.choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have hb : (0 : ℝ) < N.choose (m + 1) := by exact_mod_cast Nat.choose_pos hm
  have hab : (N.choose (m + 1) : ℝ) * (m + 1) = N.choose m * (N - m) := by
    have := Nat.choose_succ_right_eq N m
    rw [← Nat.cast_sub (by omega : m ≤ N)]
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hNm : (0 : ℝ) < N - m := by
    have : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
    linarith
  unfold randExp
  rw [hsplit, ← hG, div_div, div_le_div_iff₀ hb (by positivity)]
  have key : ((m : ℝ) + 1) * (((m + 1) * G + B) * N.choose (m + 1) - G * (N * N.choose m)) =
      N.choose m * ((N - m) * B) - N.choose m * (m * (m + 1) * G) := by
    linear_combination ((m + 1) * G + B) * hab
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have h0 : 0 ≤ ((m : ℝ) + 1) * (((m + 1) * G + B) * N.choose (m + 1) - G * (N * N.choose m)) := by
    rw [key]
    linarith [mul_le_mul_of_nonneg_left hin ha.le]
  linarith [(mul_nonneg_iff_of_pos_left hm1).1 h0]

/-! ### All the draws -/

-- Replacing `r` draws without replacement by `r` uniform draws among all the units, one at a time.
private theorem randExp_le_draws (c : ι → ℝ) (r : ℕ) :
    ∀ (m : ℕ) {g : ℝ → ℝ}, ConvexOn ℝ Set.univ g → m + r ≤ Fintype.card ι →
      randExp (m + r) (fun S ↦ g (∑ k ∈ S, c k)) ≤
        (∑ v : Fin r → ι, randExp m (fun T ↦ g (∑ k ∈ T, c k + ∑ j, c (v j)))) /
          (Fintype.card ι : ℝ) ^ r := by
  induction r with
  | zero =>
    intro m g _ _
    simp
  | succ r ih =>
    intro m g hg hmr
    set N := Fintype.card ι with hN
    have h1 := ih (m + 1) hg (by omega)
    have h2 : ∀ v : Fin r → ι, randExp (m + 1) (fun T ↦ g (∑ k ∈ T, c k + ∑ j, c (v j))) ≤
        randExp m (fun T ↦ (∑ i, g (∑ k ∈ T, c k + c i + ∑ j, c (v j))) / N) := fun v ↦
      randExp_succ_le c (g := fun x ↦ g (x + ∑ j, c (v j))) (hg.translate_left _) (by omega)
    have hlin : ∀ h : ι → Finset ι → ℝ,
        randExp m (fun T ↦ (∑ i, h i T) / N) = (∑ i, randExp m (h i)) / N := fun h ↦ by
      unfold randExp
      rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
      ring
    have hcons : ∀ F : (Fin (r + 1) → ι) → ℝ,
        ∑ v, F v = ∑ i, ∑ v : Fin r → ι, F (Fin.cons i v) := fun F ↦ by
      rw [← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]
      rfl
    have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ r := by positivity
    rw [show m + (r + 1) = m + 1 + r by omega]
    refine h1.trans ((div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦ h2 v) hN0).trans
      (le_of_eq ?_))
    rw [hcons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hlin, ← add_assoc]
    rw [← Finset.sum_div, Finset.sum_comm, div_div, pow_succ, mul_comm ((N : ℝ) ^ r)]

/-! ### The theorems -/

/-- **For every convex function, the mean of its value at the sum of a uniform sample of $n$
different units is at most its mean at the sum of $n$ independent uniform draws.** Let a population
of $N$ units carry real values $c_i$, repeated values allowed, and let $n \le N$. For every
function $f : \mathbb{R} \to \mathbb{R}$ convex on the whole line,
$$\binom{N}{n}^{-1} \sum_{|S| = n} f\Big(\sum_{i \in S} c_i\Big)
  \le N^{-n} \sum_{(i_1, \dots, i_n)} f(c_{i_1} + \dots + c_{i_n}),$$
where the left side is the average over the sets $S$ of $n$ units and the right side is the average
over the $N^n$ sequences $(i_1, \dots, i_n)$ of $n$ units.

Source: derived here. Background: W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
Variables*, Journal of the American Statistical Association 58, 1963 (not read; unverified). -/
theorem randExp_convex_sum_le (c : ι → ℝ) {n : ℕ} (hn : n ≤ Fintype.card ι) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    randExp n (fun S ↦ f (∑ i ∈ S, c i)) ≤
      (∑ w : Fin n → ι, f (∑ j, c (w j))) / (Fintype.card ι : ℝ) ^ n := by
  have h := randExp_le_draws c n 0 hf (by omega)
  rw [zero_add] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [randExp]

/-- **For every convex function, the mean of its value at the mean of a uniform sample of $n$
different units is at most its mean at the mean of $n$ independent uniform draws.** Let a
population of $N$ units carry real values $c_i$, repeated values allowed, and let $n \le N$. For
every function $f : \mathbb{R} \to \mathbb{R}$ convex on the whole line,
$$\binom{N}{n}^{-1} \sum_{|S| = n} f\Big(\frac{1}{n} \sum_{i \in S} c_i\Big)
  \le N^{-n} \sum_{(i_1, \dots, i_n)} f\Big(\frac{c_{i_1} + \dots + c_{i_n}}{n}\Big),$$
where the left side is the average over the sets $S$ of $n$ units and the right side is the average
over the $N^n$ sequences $(i_1, \dots, i_n)$ of $n$ units. For $n = 0$ the mean of no value is read
as $0$, and both sides are $f(0)$.

Source: derived here. Background: W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
Variables*, Journal of the American Statistical Association 58, 1963 (not read; unverified). -/
theorem randExp_convex_sampleMean_le (c : ι → ℝ) {n : ℕ} (hn : n ≤ Fintype.card ι) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    randExp n (fun S ↦ f (sampleMean c S)) ≤
      (∑ w : Fin n → ι, f ((∑ j, c (w j)) / n)) / (Fintype.card ι : ℝ) ^ n := by
  have hg : ConvexOn ℝ Set.univ (fun x ↦ f (x / n)) := by
    have := hf.comp_linearMap ((n : ℝ)⁻¹ • LinearMap.id)
    simpa [Function.comp_def, div_eq_inv_mul] using this
  refine le_of_eq_of_le ?_ (randExp_convex_sum_le c hn hg)
  unfold randExp
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [mem_powersetCard] at hS
  change f ((∑ i ∈ S, c i) / S.card) = _
  rw [hS.2]

/-- **The mean absolute error, the mean excess over any threshold and the mean squared error of the
sample mean are not larger without replacement than with replacement.** Let a population of $N$
units carry real values $c_i$, repeated values allowed, and let $n \le N$. Let
$\mu = \frac{1}{N} \sum_i c_i$ be the population mean and $t$ a real number. Write
$\bar c_S = \frac{1}{n} \sum_{i \in S} c_i$ for a set $S$ of $n$ units and
$\bar c_{(i_1, \dots, i_n)} = \frac{1}{n} (c_{i_1} + \dots + c_{i_n})$ for a sequence of $n$ units.
For $n = 0$ the mean of no value is read as $0$. With the averages over the sets of $n$ units on
the left and over the $N^n$ sequences of $n$ units on the right:

1. the average of $|\bar c_S - \mu|$ is at most the average of $|\bar c_{(i_1, \dots, i_n)} - \mu|$;
2. the average of $\max(\bar c_S - t, 0)$ is at most the average of
   $\max(\bar c_{(i_1, \dots, i_n)} - t, 0)$;
3. the average of $(\bar c_S - \mu)^2$ is at most the average of
   $(\bar c_{(i_1, \dots, i_n)} - \mu)^2$.

Source: derived here. Background: W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
Variables*, Journal of the American Statistical Association 58, 1963 (not read; unverified). -/
theorem randExp_sampleMean_errors_le (c : ι → ℝ) {n : ℕ} (hn : n ≤ Fintype.card ι) (t : ℝ) :
    randExp n (fun S ↦ |sampleMean c S - popMean c|) ≤
      (∑ w : Fin n → ι, |(∑ j, c (w j)) / n - popMean c|) / (Fintype.card ι : ℝ) ^ n ∧
    randExp n (fun S ↦ max (sampleMean c S - t) 0) ≤
      (∑ w : Fin n → ι, max ((∑ j, c (w j)) / n - t) 0) / (Fintype.card ι : ℝ) ^ n ∧
    randExp n (fun S ↦ (sampleMean c S - popMean c) ^ 2) ≤
      (∑ w : Fin n → ι, ((∑ j, c (w j)) / n - popMean c) ^ 2) / (Fintype.card ι : ℝ) ^ n := by
  refine ⟨randExp_convex_sampleMean_le c hn (f := fun x ↦ |x - popMean c|) ?_,
    randExp_convex_sampleMean_le c hn (f := fun x ↦ max (x - t) 0) ?_,
    randExp_convex_sampleMean_le c hn (f := fun x ↦ (x - popMean c) ^ 2) ?_⟩
  · have := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).translate_left (-popMean c)
    simpa [Function.comp_def, ← sub_eq_add_neg] using this
  · have h1 := (convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).translate_left (-t)
    have h2 := h1.sup (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ)))
    simp only [Set.preimage_univ, Function.comp_def, ← sub_eq_add_neg, id] at h2
    exact h2
  · have := (Even.convexOn_pow (𝕜 := ℝ) even_two).translate_left (-popMean c)
    simpa [Function.comp_def, ← sub_eq_add_neg] using this

end MathlibExt.Probability.Sampling
