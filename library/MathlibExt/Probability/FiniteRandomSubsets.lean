/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BernoulliProductTail
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Real

/-!
# Concentration for random subsets of a finite set

Tools for the probabilistic method on a finite ground set `α`. Under `randomSubsetLaw p` every
element `a` lies in the random subset independently with probability `p a`; an outcome is the
indicator `ω : α → Bool`.

For a finite set `B` of indices and a map `f` from `B` to `α` that is injective on `B`, the number
of `b ∈ B` with `f b` in the random subset is a sum of independent indicators. Hoeffding's
inequality bounds its deviation from the mean: the deviation is at least `t` with probability at
most `2 exp(-2t²/m)` for every `m ≥ |B|`. A union bound over finitely many events of total
probability less than one yields an outcome that avoids all of them.

## Main results

* `measureReal_abs_card_filter_sub_ge_le`: Hoeffding's inequality for the count.
* `exists_forall_notMem_of_sum_lt_one`: the union bound, as the existence of a good outcome.

References: W. Hoeffding, *Probability inequalities for sums of bounded random variables*,
J. Amer. Statist. Assoc. 58 (1963), 13–30 (not read; unverified); N. Alon and J. H. Spencer,
*The Probabilistic Method*, 4th ed., Wiley (2016), Chapter 1 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.FiniteRandomSubsets

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Combinatorics.RandomSubset MathlibExt.Probability.BernoulliProductTail
open scoped unitInterval NNReal

variable {α β : Type*} [Fintype α]

-- A coordinate indicator takes values in `[0, 1]`.
private theorem coordVar_mem_Icc (a : α) (ω : α → Bool) : coordVar a ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coordVar
  cases ω a <;> simp

-- A coordinate indicator is measurable.
private theorem measurable_coordVar (a : α) : Measurable (coordVar (α := α) a) :=
  (Measurable.of_discrete (f := fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
    (measurable_pi_apply a)

-- **The count is a sum of indicators.** For `B : Finset β` and `f : β → α`,
-- $|\{b \in B : \omega(f(b))\}| = \sum_{b \in B} \mathbf 1[\omega(f(b))]$.
private theorem card_filter_eq_sum_coordVar (B : Finset β) (f : β → α) (ω : α → Bool) :
    ((B.filter fun b => ω (f b) = true).card : ℝ) = ∑ b ∈ B, coordVar (f b) ω := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold coordVar
  cases ω (f b) <;> simp

/-- Hoeffding's inequality for a sum of independent variables, each sub-Gaussian with the
parameter of a `[0, 1]`-valued centred variable, stated with any `m ≥ |A|`. -/
private theorem measureReal_sum_ge_le_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Finset β) (Y : β → Ω → ℝ)
    (hindep : iIndepFun Y μ)
    (hsub : ∀ a ∈ A, HasSubgaussianMGF (Y a) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ)
    {m t : ℝ} (hm : (A.card : ℝ) ≤ m) (hm0 : 0 < m) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ a ∈ A, Y a ω} ≤ exp (-2 * t ^ 2 / m) := by
  rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
  · rw [Finset.card_eq_zero.1 hA0]
    rcases ht.lt_or_eq with htpos | rfl
    · have : {ω : Ω | t ≤ ∑ a ∈ (∅ : Finset β), Y a ω} = ∅ := by
        ext ω
        simp only [Finset.sum_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_le]
        exact htpos
      rw [this, measureReal_empty]
      positivity
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        exp_zero]
      exact measureReal_le_one
  have key := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub ht
  refine key.trans (exp_le_exp.2 ?_)
  have hq : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  have hc : (2 * ((∑ _a ∈ A, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = (A.card : ℝ) / 2 := by
    rw [NNReal.coe_sum, Finset.sum_congr rfl (fun _ _ => hq), Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hc]
  have hApos' : (0 : ℝ) < A.card := by exact_mod_cast hApos
  rw [div_le_div_iff₀ (by positivity) hm0]
  nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg t)]

/-- The deviation of a random count from its mean, as a sum of centred indicators. -/
private theorem card_filter_sub_eq_sum [DecidableEq α] (p : α → I) (B : Finset β) (f : β → α)
    (hf : Set.InjOn f B) (ω : α → Bool) :
    ((B.filter fun b => ω (f b) = true).card : ℝ) - ∑ b ∈ B, (p (f b) : ℝ) =
      ∑ a ∈ B.image f, (coordVar a ω - (randomSubsetLaw p)[coordVar a]) := by
  classical
  rw [card_filter_eq_sum_coordVar, Finset.sum_sub_distrib, Finset.sum_image hf,
    Finset.sum_image hf]
  congr 1
  exact Finset.sum_congr rfl fun b _ => (integral_coordVar p (f b)).symm

/-- **Hoeffding's inequality, upper tail, for a random count.** Let $\alpha$ be a finite set, let
$p : \alpha \to [0, 1]$, and let $R \subseteq \alpha$ be the random subset that contains each
$a \in \alpha$ independently with probability $p(a)$. Let $B$ be a finite subset of a set $\beta$,
let $f : \beta \to \alpha$ be injective on $B$, and let $m, t$ be real numbers with $|B| \le m$,
$m > 0$ and $t \ge 0$. Then

$$\Pr\Bigl[|\{b \in B : f(b) \in R\}| - \sum_{b \in B} p(f(b)) \ge t\Bigr] \le
\exp(-2t^2/m).$$

This is derived here from Mathlib's tail bound for sums of independent sub-Gaussian
variables, with Hoeffding's lemma for the indicators. -/
theorem measureReal_card_filter_sub_ge_le (p : α → I) (B : Finset β) (f : β → α)
    (hf : Set.InjOn f B) {m t : ℝ} (hm : (B.card : ℝ) ≤ m) (hm0 : 0 < m) (ht : 0 ≤ t) :
    (randomSubsetLaw p).real
        {ω | t ≤ ((B.filter fun b => ω (f b) = true).card : ℝ) - ∑ b ∈ B, (p (f b) : ℝ)} ≤
      exp (-2 * t ^ 2 / m) := by
  classical
  have hset : {ω | t ≤ ((B.filter fun b => ω (f b) = true).card : ℝ) -
      ∑ b ∈ B, (p (f b) : ℝ)} =
      {ω | t ≤ ∑ a ∈ B.image f, (coordVar a ω - (randomSubsetLaw p)[coordVar a])} := by
    ext ω
    simp only [Set.mem_ofPred_eq, card_filter_sub_eq_sum p B f hf ω]
  rw [hset]
  have hindep : iIndepFun (fun a ω => coordVar a ω - (randomSubsetLaw p)[coordVar a])
      (randomSubsetLaw p) :=
    (iIndepFun_coordVar p).comp
      (fun (a : α) (x : ℝ) => x - ∫ ω, coordVar a ω ∂(randomSubsetLaw p))
      (fun _ => measurable_id.sub_const _)
  refine measureReal_sum_ge_le_of_subgaussian (B.image f) _ hindep (fun a _ =>
    hasSubgaussianMGF_of_mem_Icc (measurable_coordVar a).aemeasurable
      (Filter.Eventually.of_forall (coordVar_mem_Icc a))) ?_ hm0 ht
  rw [Finset.card_image_of_injOn hf]
  exact hm

/-- **Hoeffding's inequality, lower tail, for a random count.** Let $\alpha$ be a finite set, let
$p : \alpha \to [0, 1]$, and let $R \subseteq \alpha$ be the random subset that contains each
$a \in \alpha$ independently with probability $p(a)$. Let $B$ be a finite subset of a set $\beta$,
let $f : \beta \to \alpha$ be injective on $B$, and let $m, t$ be real numbers with $|B| \le m$,
$m > 0$ and $t \ge 0$. Then

$$\Pr\Bigl[\sum_{b \in B} p(f(b)) - |\{b \in B : f(b) \in R\}| \ge t\Bigr] \le
\exp(-2t^2/m).$$

This is derived here from Mathlib's tail bound for sums of independent sub-Gaussian
variables, with Hoeffding's lemma for the indicators. -/
theorem measureReal_sub_card_filter_ge_le (p : α → I) (B : Finset β) (f : β → α)
    (hf : Set.InjOn f B) {m t : ℝ} (hm : (B.card : ℝ) ≤ m) (hm0 : 0 < m) (ht : 0 ≤ t) :
    (randomSubsetLaw p).real
        {ω | t ≤ ∑ b ∈ B, (p (f b) : ℝ) - ((B.filter fun b => ω (f b) = true).card : ℝ)} ≤
      exp (-2 * t ^ 2 / m) := by
  classical
  have hset : {ω | t ≤ ∑ b ∈ B, (p (f b) : ℝ) -
      ((B.filter fun b => ω (f b) = true).card : ℝ)} =
      {ω | t ≤ ∑ a ∈ B.image f, -(coordVar a ω - (randomSubsetLaw p)[coordVar a])} := by
    ext ω
    have h := card_filter_sub_eq_sum p B f hf ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    constructor <;> intro h' <;> linarith
  rw [hset]
  have hindep : iIndepFun (fun a ω => -(coordVar a ω - (randomSubsetLaw p)[coordVar a]))
      (randomSubsetLaw p) :=
    (iIndepFun_coordVar p).comp
      (fun (a : α) (x : ℝ) => -(x - ∫ ω, coordVar a ω ∂(randomSubsetLaw p)))
      (fun _ => (measurable_id.sub_const _).neg)
  refine measureReal_sum_ge_le_of_subgaussian (B.image f) _ hindep (fun a _ =>
    (hasSubgaussianMGF_of_mem_Icc (measurable_coordVar a).aemeasurable
      (Filter.Eventually.of_forall (coordVar_mem_Icc a))).neg) ?_ hm0 ht
  rw [Finset.card_image_of_injOn hf]
  exact hm

/-- **Hoeffding's inequality for a random count.** Let $\alpha$ be a finite set, let
$p : \alpha \to [0, 1]$, and let $R \subseteq \alpha$ be the random subset that contains each
$a \in \alpha$ independently with probability $p(a)$. Let $B$ be a finite subset of a set $\beta$,
let $f : \beta \to \alpha$ be injective on $B$, and let $m, t$ be real numbers with $|B| \le m$,
$m > 0$ and $t \ge 0$. Then

$$\Pr\Bigl[\Bigl||\{b \in B : f(b) \in R\}| - \sum_{b \in B} p(f(b))\Bigr| \ge t\Bigr] \le
2\exp(-2t^2/m).$$

This is derived here from the two one-sided bounds.

Source: [W. Hoeffding, *Probability inequalities for sums of bounded random variables*
(Theorem 1)][hoeffding1963probability] (not read; unverified). -/
theorem measureReal_abs_card_filter_sub_ge_le (p : α → I) (B : Finset β) (f : β → α)
    (hf : Set.InjOn f B) {m t : ℝ} (hm : (B.card : ℝ) ≤ m) (hm0 : 0 < m) (ht : 0 ≤ t) :
    (randomSubsetLaw p).real
        {ω | t ≤ |((B.filter fun b => ω (f b) = true).card : ℝ) - ∑ b ∈ B, (p (f b) : ℝ)|} ≤
      2 * exp (-2 * t ^ 2 / m) := by
  have hsub : {ω : α → Bool | t ≤ |((B.filter fun b => ω (f b) = true).card : ℝ) -
      ∑ b ∈ B, (p (f b) : ℝ)|} ⊆
      {ω | t ≤ ((B.filter fun b => ω (f b) = true).card : ℝ) - ∑ b ∈ B, (p (f b) : ℝ)} ∪
      {ω | t ≤ ∑ b ∈ B, (p (f b) : ℝ) - ((B.filter fun b => ω (f b) = true).card : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.1 hω with h | h
    · right; linarith
    · left; exact h
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_card_filter_sub_ge_le p B f hf hm hm0 ht)
        (measureReal_sub_card_filter_ge_le p B f hf hm hm0 ht)
    _ = _ := by ring

/-- **Union bound.** Let $\mu$ be a probability measure on a measurable space $\Omega$, let $s$ be
a finite index set, and let $A_i \subseteq \Omega$ for $i \in s$ be sets, measurable or not (a
non-measurable set has its outer measure). If $\sum_{i \in s} \mu(A_i) < 1$, then some
$\omega \in \Omega$ lies in no $A_i$ with $i \in s$. This is derived here from the subadditivity of
the measure. -/
theorem exists_forall_notMem_of_sum_lt_one {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) (A : ι → Set Ω)
    (h : ∑ i ∈ s, μ.real (A i) < 1) : ∃ ω, ∀ i ∈ s, ω ∉ A i := by
  by_contra hcon
  push Not at hcon
  have huniv : (Set.univ : Set Ω) ⊆ ⋃ i ∈ s, A i := fun ω _ => by
    obtain ⟨i, hi, hω⟩ := hcon ω
    exact Set.mem_biUnion hi hω
  have := (measureReal_mono huniv (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le s A)
  rw [probReal_univ] at this
  linarith

end MathlibExt.Probability.FiniteRandomSubsets
