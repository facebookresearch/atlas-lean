/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HoeffdingBounded

/-!
# Hoeffding's inequality for several sequences and several sample sizes at once

Finitely many sequences of independent random variables with values in $[0, 1]$ are given, each
with a constant mean. How likely is it that, for some sequence and some sample size $s$ of a
finite set, the mean of the first $s$ values is far from the mean of the sequence?

**Setting.** For a finite index set, random variables $X_{i,0}, X_{i,1}, \dots$ that are
independent for each $i$, take values in $[0, 1]$ almost surely and have the mean $\mu_i$. The
mean of the first $s$ values of the sequence $i$ is $\frac1s \sum_{m < s} X_{i,m}$, read as $0$
for $s = 0$.

* `measureReal_exists_abs_avg_sub_ge_le`: for a finite set $S$ of sample sizes and radii
  $c_s \ge 0$, the probability that the mean of the first $s$ values of some sequence $i$ is at
  least $c_s$ away from $\mu_i$, for some $s \in S$, is at most
  $\sum_i \sum_{s \in S} 2 e^{-2 s c_s^2}$.

**Reading.** With $c_s = L / \sqrt{s}$ for a real $L \ge 0$, every term with $s \ge 1$ is
$2 e^{-2L^2}$, so all the means of the first $s$ values, for every sequence and every
$1 \le s \le n$, are within $L/\sqrt{s}$ of their means, except on an event of outer probability at
most $2 k n e^{-2L^2}$ for $k$ sequences.

The event need not be measurable when the random variables are only almost everywhere
measurable; the bound is then on its outer probability.

## References

* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1,
  Corollary 1.1: the two-sided Hoeffding inequality for averages.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963), Theorem 2: the one-sided step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExt.Probability.SimultaneousHoeffding

/-- **Hoeffding's inequality for several sequences and several sample sizes at once.** Let
$\iota$ be a finite set and, for each $i \in \iota$, let $X_{i,0}, X_{i,1}, \dots$ be
independent almost everywhere measurable real random variables with values in $[0, 1]$ almost
surely and with the mean $\mu_i$. For every finite set $S$ of natural numbers and all radii
$c_s \ge 0$, $s \in S$, the probability (the outer probability, if the event is not measurable)
that some $i \in \iota$ and some $s \in S$ have
$$\Bigl| \frac1s \sum_{m < s} X_{i,m} - \mu_i \Bigr| \ge c_s$$
is at most $\sum_{i \in \iota} \sum_{s \in S} 2 e^{-2 s c_s^2}$, with the mean of no value read as
$0$.

Source: the two-sided Hoeffding inequality for averages of F. Bach, *Learning Theory from First
Principles*, MIT Press (2024), Section 1.2.1, Corollary 1.1, whose one-sided step is
W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
American Statistical Association 58 (1963), Theorem 2, applied to each sequence and each sample
size, and a union bound. Derived here: the form for several sequences and sample sizes, with its
proof. -/
theorem measureReal_exists_abs_avg_sub_ge_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {X : ι → ℕ → Ω → ℝ} (hind : ∀ i, iIndepFun (X i) P)
    (hmeas : ∀ i m, AEMeasurable (X i m) P) (hX : ∀ i m, ∀ᵐ ω ∂P, X i m ω ∈ Set.Icc (0 : ℝ) 1)
    {μ : ι → ℝ} (hmean : ∀ i m, ∫ ω, X i m ω ∂P = μ i) (S : Finset ℕ) {c : ℕ → ℝ}
    (hc : ∀ s ∈ S, 0 ≤ c s) :
    P.real {ω | ∃ i, ∃ s ∈ S, c s ≤ |(s : ℝ)⁻¹ * ∑ m ∈ range s, X i m ω - μ i|} ≤
      ∑ _i : ι, ∑ s ∈ S, 2 * Real.exp (-2 * s * c s ^ 2) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : {ω | ∃ i, ∃ s ∈ S, c s ≤ |(s : ℝ)⁻¹ * ∑ m ∈ range s, X i m ω - μ i|} = ∅ := by
      ext ω; simp
    rw [this, measureReal_empty]
    simp
  have : IsProbabilityMeasure P := (hind i₀).isProbabilityMeasure
  have hsub : {ω | ∃ i, ∃ s ∈ S, c s ≤ |(s : ℝ)⁻¹ * ∑ m ∈ range s, X i m ω - μ i|} ⊆
      ⋃ p ∈ (univ ×ˢ S : Finset (ι × ℕ)),
        {ω | c p.2 ≤ |(p.2 : ℝ)⁻¹ * ∑ m ∈ range p.2, X p.1 m ω - μ p.1|} := by
    rintro ω ⟨i, s, hs, h⟩
    simp only [Set.mem_iUnion]
    exact ⟨(i, s), mem_product.2 ⟨mem_univ i, hs⟩, h⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [sum_product]
  refine sum_le_sum fun i _ => sum_le_sum fun s hs => ?_
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simpa using (measureReal_le_one (μ := P)).trans (by norm_num : (1 : ℝ) ≤ 2)
  have hZ := (hind i).precomp (Fin.val_injective (n := s))
  have hH := HoeffdingBounded.measureReal_abs_avg_sub_ge_le hZ (fun j => hmeas i j)
    (a := 0) (b := 1) (fun j => hX i j) (hc s hs)
  have hset : {ω | c s ≤ |(s : ℝ)⁻¹ * ∑ m ∈ range s, X i m ω - μ i|} =
      {ω | c s ≤ |(1 / s : ℝ) * ∑ j : Fin s, (X i ∘ Fin.val) j ω -
        (1 / s : ℝ) * ∑ j : Fin s, P[(X i ∘ Fin.val) j]|} := by
    have hmeanZ : (1 / s : ℝ) * ∑ j : Fin s, P[(X i ∘ Fin.val) j] = μ i := by
      simp only [Function.comp_apply, hmean, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [hmeanZ]
    ext ω
    simp only [Set.mem_ofPred_eq, Function.comp_apply, one_div,
      Fin.sum_univ_eq_sum_range (fun m => X i m ω)]
  rw [hset]
  refine hH.trans (le_of_eq ?_)
  congr 2
  ring

end MathlibExt.Probability.SimultaneousHoeffding
