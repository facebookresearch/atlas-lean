/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Maximization bias and the double estimator

Let `K` be a finite nonempty set of actions and `X a`, `Y a`, for `a : K`, real random variables
on a probability space, read as two families of estimates of the means of the actions, as in the
targets of Q-learning and double Q-learning.

* **Maximization bias.** For integrable `X a`, the maximum of the means is at most the mean of the
  maximum: `⨆ a, E[X a] ≤ E[⨆ a, X a]` (`iSup_integral_le_integral_iSup`). The maximum of
  unbiased estimates overestimates the maximum of the means.
* **The double estimator.** Let an action `a*` be selected from the vector `X` by a measurable rule
  `f`, for example the least maximizing index (`exists_argmax_rule`), and evaluated with an
  independent family `Y`. Then `E[Y a*] = ∑ a, P(a* = a) E[Y a]`, a weighted average of the means
  of `Y`, so it lies between their minimum and maximum and never exceeds the maximum
  (`integral_select_eq_sum`).

## Implementation notes

The maxima and minima are `⨆` and `⨅` over the finite type `K`. The selected action is
`f (fun a => X a ω)`, and the independence hypothesis is the independence of the vectors
`fun ω a => X a ω` and `fun ω a => Y a ω`, with the product σ-algebra on `K → ℝ`. The identity
needs no maximizing property of `f`; a maximizer is what makes it the double estimator. The
integrability of a finite maximum is proved by a private helper, as in the private one of
`MathlibExt.Probability.MajorizingMeasure`.

## References

* H. van Hasselt, *Double Q-learning*, NeurIPS 2010 (not read; unverified), as background
* J. E. Smith and R. L. Winkler, *The optimizer's curse: skepticism and postdecision surprise in
  decision analysis*, Management Science, 2006 (not read; unverified), as background
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.DoubleEstimator

variable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype K] [Nonempty K]

omit [Fintype K] in
-- A finite maximum of integrable functions is integrable.
private lemma integrable_iSup [Finite K] {X : K → Ω → ℝ} (hX : ∀ a, Integrable (X a) μ) :
    Integrable (fun ω ↦ ⨆ a, X a ω) μ := by
  have := Fintype.ofFinite K
  refine (integrable_finsetSum Finset.univ (fun a _ ↦ (hX a).norm)).mono'
    (AEMeasurable.iSup (fun a ↦ (hX a).aemeasurable)).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω ↦ ?_
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a ↦ X a ω)
  change ‖⨆ a, X a ω‖ ≤ ∑ a, ‖X a ω‖
  rw [← ha]
  exact Finset.single_le_sum (fun b _ ↦ norm_nonneg (X b ω)) (Finset.mem_univ a)

omit [Fintype K] in
-- The maximization bias: the maximum of the means is at most the mean of the maximum.
theorem iSup_integral_le_integral_iSup [Finite K] {X : K → Ω → ℝ}
    (hX : ∀ a, Integrable (X a) μ) :
    ⨆ a, ∫ ω, X a ω ∂μ ≤ ∫ ω, ⨆ a, X a ω ∂μ :=
  ciSup_le fun a ↦ integral_mono (hX a) (integrable_iSup hX) fun ω ↦
    le_ciSup (f := fun b ↦ X b ω) (Set.finite_range _).bddAbove a

omit [Fintype K] in
-- A measurable rule selecting a maximizer of a vector: the least maximizing index, for an order
-- transported from an enumeration of `K`.
theorem exists_argmax_rule [Finite K] :
    ∃ f : (K → ℝ) → K, (∀ (x : K → ℝ) b, x b ≤ x (f x)) ∧ ∀ a, MeasurableSet {x | f x = a} := by
  classical
  have := Fintype.ofFinite K
  let _ : LinearOrder K := LinearOrder.lift' (Fintype.equivFin K) (Fintype.equivFin K).injective
  let S : (K → ℝ) → Finset K := fun x ↦ Finset.univ.filter fun a ↦ ∀ b, x b ≤ x a
  have hS : ∀ x, (S x).Nonempty := fun x ↦ by
    obtain ⟨a, -, ha⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, fun b ↦ ha b (Finset.mem_univ b)⟩⟩
  have hmem : ∀ x a, a ∈ S x ↔ ∀ b, x b ≤ x a := fun x a ↦ by simp [S]
  refine ⟨fun x ↦ (S x).min' (hS x), fun x b ↦ (hmem x _).1 (Finset.min'_mem _ _) b,
    fun a ↦ ?_⟩
  have hset : {x | (S x).min' (hS x) = a} =
      {x | ∀ b, x b ≤ x a} ∩ {x | ∀ b, b < a → x b < x a} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro rfl
      refine ⟨(hmem x _).1 (Finset.min'_mem _ _), fun b hb ↦ ?_⟩
      by_contra hle
      push Not at hle
      have hbS : b ∈ S x := (hmem x b).2 fun c ↦
        ((hmem x _).1 (Finset.min'_mem _ _) c).trans hle
      exact absurd (Finset.min'_le _ _ hbS) (not_le.2 hb)
    · rintro ⟨hmax, hlt⟩
      have haS : a ∈ S x := (hmem x a).2 hmax
      refine le_antisymm (Finset.min'_le _ _ haS) (le_of_not_gt fun hlt' ↦ ?_)
      have hc := (hmem x _).1 (Finset.min'_mem (S x) (hS x)) a
      exact absurd (hlt _ hlt') (not_lt.2 hc)
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · have : {x : K → ℝ | ∀ b, x b ≤ x a} = ⋂ b, {x | x b ≤ x a} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun b ↦ measurableSet_le (measurable_pi_apply b)
      (measurable_pi_apply a)
  · have : {x : K → ℝ | ∀ b, b < a → x b < x a} = ⋂ b, {x | b < a → x b < x a} := by
      ext; simp
    rw [this]
    refine MeasurableSet.iInter fun b ↦ ?_
    by_cases hb : b < a
    · simpa [hb] using measurableSet_lt (measurable_pi_apply b) (measurable_pi_apply a)
    · simp [hb]

variable [IsProbabilityMeasure μ]

omit [Nonempty K] in
/-- **The double estimator.** Let $K$ be a finite set of actions and $X_a$, $Y_a$, for
$a \in K$, real random variables on a probability space. Suppose that every $X_a$ is measurable,
that every $Y_a$ is integrable, and that the random vectors $(X_a)_{a \in K}$ and
$(Y_a)_{a \in K}$ are independent. Let $f$ be a rule that selects an action from each vector of
reals indexed by $K$, measurable in the sense that for each action $a$ the set of vectors where
it selects $a$ is measurable, for example the rule that selects the least maximizing index in a
fixed order of $K$. Let $a^* = f\bigl((X_a)_{a \in K}\bigr)$. Then
$$\mathbb E\bigl[Y_{a^*}\bigr] = \sum_{a \in K} \mathbb P(a^* = a) \, \mathbb E[Y_a],$$
and
$$\min_{a \in K} \mathbb E[Y_a] \le \mathbb E\bigl[Y_{a^*}\bigr]
\le \max_{a \in K} \mathbb E[Y_a].$$
When $f$ selects a maximizer, $Y_{a^*}$ is the double estimator of $\max_a \mathbb E[Y_a]$: it is
never biased upward.

Source: derived here. Background: H. van Hasselt, *Double Q-learning*, NeurIPS 2010 (not read;
unverified). -/
theorem integral_select_eq_sum {X Y : K → Ω → ℝ} (f : (K → ℝ) → K)
    (hf : ∀ a, MeasurableSet {x | f x = a}) (hX : ∀ a, Measurable (X a))
    (hY : ∀ a, Integrable (Y a) μ)
    (hind : IndepFun (fun ω a ↦ X a ω) (fun ω a ↦ Y a ω) μ) :
    ∫ ω, Y (f fun a ↦ X a ω) ω ∂μ =
        ∑ a, μ.real {ω | f (fun b ↦ X b ω) = a} * ∫ ω, Y a ω ∂μ ∧
      ⨅ a, ∫ ω, Y a ω ∂μ ≤ ∫ ω, Y (f fun a ↦ X a ω) ω ∂μ ∧
      ∫ ω, Y (f fun a ↦ X a ω) ω ∂μ ≤ ⨆ a, ∫ ω, Y a ω ∂μ := by
  classical
  set Xv : Ω → K → ℝ := fun ω a ↦ X a ω with hXv
  have hXvm : Measurable Xv := measurable_pi_iff.2 hX
  -- The indicator of the event that the rule selects `a`, as a function of the vector.
  set g : K → (K → ℝ) → ℝ := fun a ↦ {x | f x = a}.indicator fun _ ↦ (1 : ℝ) with hg
  have hgm : ∀ a, Measurable (g a) := fun a ↦ measurable_const.indicator (hf a)
  have hS : ∀ a, MeasurableSet {ω | f (Xv ω) = a} := fun a ↦ hXvm (hf a)
  have hdecomp : ∀ ω, Y (f (Xv ω)) ω = ∑ a, g a (Xv ω) * Y a ω := by
    intro ω
    simp only [hg, Set.indicator_apply, Set.mem_ofPred_eq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (f (Xv ω)) (fun a ↦ Y a ω)]
    simp
  have hterm_int : ∀ a, Integrable (fun ω ↦ g a (Xv ω) * Y a ω) μ := by
    intro a
    refine ((hY a).indicator (hS a)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [hg, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hterm : ∀ a, ∫ ω, g a (Xv ω) * Y a ω ∂μ =
      μ.real {ω | f (Xv ω) = a} * ∫ ω, Y a ω ∂μ := by
    intro a
    have hind' := hind.comp (hgm a) (measurable_pi_apply a)
    have h := hind'.integral_mul_eq_mul_integral
      ((hgm a).comp hXvm).aestronglyMeasurable (hY a).aestronglyMeasurable
    have h1 : ∫ ω, g a (Xv ω) ∂μ = μ.real {ω | f (Xv ω) = a} := by
      have : (fun ω ↦ g a (Xv ω)) = {ω | f (Xv ω) = a}.indicator 1 := by
        funext ω
        simp [hg, Set.indicator_apply]
      rw [this, integral_indicator_one (hS a)]
    rw [← h1]
    exact h
  have hid : ∫ ω, Y (f (Xv ω)) ω ∂μ = ∑ a, μ.real {ω | f (Xv ω) = a} * ∫ ω, Y a ω ∂μ := by
    rw [integral_congr_ae (ae_of_all _ hdecomp),
      integral_finsetSum Finset.univ fun a _ ↦ hterm_int a]
    exact Finset.sum_congr rfl fun a _ ↦ hterm a
  -- The selection probabilities are nonnegative and sum to one.
  have hp0 : ∀ a, 0 ≤ μ.real {ω | f (Xv ω) = a} := fun a ↦ measureReal_nonneg
  have hp1 : ∑ a, μ.real {ω | f (Xv ω) = a} = 1 := by
    rw [← measureReal_biUnion_finset₀ (fun a _ b _ hab ↦ ?_) fun a _ ↦ (hS a).nullMeasurableSet]
    · have : (⋃ a ∈ (Finset.univ : Finset K), {ω | f (Xv ω) = a}) = Set.univ := by
        ext ω; simp
      rw [this, probReal_univ]
    · change AEDisjoint μ {ω | f (Xv ω) = a} {ω | f (Xv ω) = b}
      exact (Set.disjoint_left.2 fun ω (h1 : f (Xv ω) = a) (h2 : f (Xv ω) = b) ↦
        hab (h1.symm.trans h2)).aedisjoint
  have hbdd := (Set.finite_range fun a ↦ ∫ ω, Y a ω ∂μ)
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    calc ⨅ a, ∫ ω, Y a ω ∂μ = ∑ a, μ.real {ω | f (Xv ω) = a} * ⨅ b, ∫ ω, Y b ω ∂μ := by
          rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (ciInf_le hbdd.bddBelow a) (hp0 a)
  · rw [hid]
    calc ∑ a, μ.real {ω | f (Xv ω) = a} * ∫ ω, Y a ω ∂μ
        ≤ ∑ a, μ.real {ω | f (Xv ω) = a} * ⨆ b, ∫ ω, Y b ω ∂μ := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (le_ciSup hbdd.bddAbove a) (hp0 a)
      _ = ⨆ a, ∫ ω, Y a ω ∂μ := by rw [← Finset.sum_mul, hp1, one_mul]

end Cslib.MachineLearning.DoubleEstimator
