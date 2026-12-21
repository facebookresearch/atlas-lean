/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw
public import MathlibExt.Probability.LearningTheory.EmpiricalDistribution
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathlibExt.Probability.HoeffdingBounded

/-!
# L¹ deviation of the empirical distribution on finitely many cells

Let `X 0, …, X (n - 1)` be independent random variables with a common law `ν` on a finite type
`α` with `k` elements, and let `empFreq x a = #{i | x i = a} / n` be the empirical frequency of
the cell `a` in a sample `x`. The `L¹` distance from the empirical frequencies to the cell
probabilities `ν {a}` (`empiricalL1Dist`) is at least `ε ≥ 0` with probability at most
`2 ^ k * exp (-(n * ε ^ 2 / 2))`.

The proof follows Weissman et al.: two vectors with equal sums are at `L¹` distance twice the
excess of the first over the second on the cells where the first is larger, so the event lies in
the union, over the `2 ^ k` sets `A` of cells, of the events that the empirical frequency of `A`
exceeds `ν A` by at least `ε / 2`. Hoeffding's inequality for the indicators of `A` bounds each of
these events by `exp (-(n * ε ^ 2 / 2))`. Since `2 ≤ e`, for `ε > 0` and `ζ > 0` the probability
is at most `ζ` as soon as `n ≥ 2 * (k + log (1 / ζ)) / ε ^ 2`.

## Main definitions

* `empiricalL1Dist`: the `L¹` distance from the empirical frequencies of a sample to a vector.

## Main results

* `sum_abs_sub_eq_two_mul_sum_filter`: for `u v : α → ℝ` with equal sums,
  `∑ a, |u a - v a| = 2 * ∑ a with v a < u a, (u a - v a)`.
* `measureReal_le_empiricalL1Dist_le`: the tail bound `2 ^ k * exp (-(n * ε ^ 2 / 2))`.
* `measureReal_le_empiricalL1Dist_le_of_le`: the tail is at most `ζ` once
  `n ≥ 2 * (k + log (1 / ζ)) / ε ^ 2`.

Source: T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, *Inequalities for
the L1 deviation of the empirical distribution*, HP Laboratories technical report
HPL-2003-97 (R.1) (2003), Theorem 2.1 and its proof in Section 4; W. Hoeffding, *Probability
inequalities for sums of bounded random variables*, J. Amer. Statist. Assoc. 58 (1963), 13–30,
Theorem 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

namespace MathlibExt.Probability.EmpiricalL1Deviation

variable {α : Type*} [Fintype α]

section Empirical

variable [DecidableEq α]

/-- **L¹ distance from the empirical frequencies of a sample to a vector.** For a finite type
`α` with decidable equality, a sample `x : Fin n → α` and `q : α → ℝ`, this is
`∑ a, |empFreq x a - q a|`, where `empFreq x a = #{i | x i = a} / n`; when `n = 0` every
empirical frequency is `0`, so the value is `∑ a, |q a|`.

Source: T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, *Inequalities for
the L1 deviation of the empirical distribution*, HP Laboratories technical report
HPL-2003-97 (R.1) (2003), Section 1, the empirical distribution (1) and the `L1` distance. -/
noncomputable def empiricalL1Dist {n : ℕ} (x : Fin n → α) (q : α → ℝ) : ℝ :=
  ∑ a, |empFreq x a - q a|

end Empirical

/-- **L¹ distance as twice a one-sided excess.** For a finite type `α` and `u v : α → ℝ` with
`∑ a, u a = ∑ a, v a`, the `L¹` distance `∑ a, |u a - v a|` equals twice the sum of `u a - v a`
over the cells `a` with `v a < u a`.

Source: T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, *Inequalities for
the L1 deviation of the empirical distribution*, HP Laboratories technical report
HPL-2003-97 (R.1) (2003), Section 4, identity (14) in the proof of Theorem 2.1. -/
theorem sum_abs_sub_eq_two_mul_sum_filter (u v : α → ℝ) (h : ∑ a, u a = ∑ a, v a) :
    ∑ a, |u a - v a| = 2 * ∑ a with v a < u a, (u a - v a) := by
  have h0 : ∑ a, (u a - v a) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  have hpt : ∀ a, |u a - v a| = 2 * (if v a < u a then u a - v a else 0) - (u a - v a) := by
    intro a
    split_ifs with hlt
    · rw [abs_of_pos (sub_pos.mpr hlt)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hlt))]
      ring
  rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_congr rfl fun a _ => hpt a,
    Finset.sum_sub_distrib, h0, sub_zero]

variable [DecidableEq α]

private theorem sum_empFreq {n : ℕ} (hn : 0 < n) (x : Fin n → α) : ∑ a, empFreq x a = 1 := by
  have hcard : ∑ a, #{i | x i = a} = n := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := x) (s := univ) (t := univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    simp
  simp only [empFreq]
  rw [← Finset.sum_div, ← Nat.cast_sum, hcard, div_self (Nat.cast_ne_zero.2 hn.ne')]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **L¹ deviation inequality for the empirical distribution.** Let `α` be a finite type with
decidable equality and `k` elements, carrying a σ-algebra in which singletons are measurable, and
let `X 0, …, X (n - 1)` be independent random variables on a probability space, each with law
`ν`. Then for every `ε ≥ 0`, the probability that the `L¹` distance from the empirical
frequencies of `X 0, …, X (n - 1)` to the cell probabilities `ν {a}` is at least `ε` is at most
`2 ^ k * exp (-(n * ε ^ 2 / 2))`.

Source: T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, *Inequalities for
the L1 deviation of the empirical distribution*, HP Laboratories technical report
HPL-2003-97 (R.1) (2003), Theorem 2.1, bound (8), with `φ(π_P) ≥ 2` (Proposition 4.3), there
with the factor `2 ^ k - 2`; the proof here combines the union bound of its Section 4 with
Hoeffding's inequality (W. Hoeffding, *Probability inequalities for sums of bounded random
variables*, J. Amer. Statist. Assoc. 58 (1963), 13–30, Theorem 2). -/
theorem measureReal_le_empiricalL1Dist_le {n : ℕ} {X : Fin n → Ω → α} {ν : Measure α}
    (hX : ∀ i, HasLaw (X i) ν μ) (hind : iIndepFun X μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ empiricalL1Dist (fun i => X i ω) fun a => ν.real {a}} ≤
      2 ^ Fintype.card α * exp (-(n * ε ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul, zero_div, neg_zero, exp_zero, mul_one]
    exact measureReal_le_one.trans (one_le_pow₀ (by norm_num))
  have : IsProbabilityMeasure ν := (hX ⟨0, hn⟩).isProbabilityMeasure_iff.1 inferInstance
  set g : Finset α → α → ℝ := fun A y => ∑ a ∈ A, if y = a then 1 else 0 with hg
  have hg01 : ∀ A y, g A y ∈ Set.Icc (0 : ℝ) 1 := by
    intro A y
    simp only [hg, Finset.sum_ite_eq]
    split_ifs <;> norm_num
  have hint : ∀ A i, μ[g A ∘ X i] = ∑ a ∈ A, ν.real {a} := by
    intro A i
    rw [(hX i).integral_comp (measurable_of_countable (g A)).aestronglyMeasurable,
      integral_fintype (f := g A) Integrable.of_finite]
    simp only [hg, smul_eq_mul, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq']
  have hA : ∀ A : Finset α,
      μ.real {ω | ε / 2 ≤ ∑ a ∈ A, (empFreq (fun i => X i ω) a - ν.real {a})} ≤
        exp (-(n * ε ^ 2 / 2)) := by
    intro A
    have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le
      (Z := fun i => g A ∘ X i)
      (hind.comp (fun _ => g A) (fun _ => measurable_of_countable _))
      (fun i => (measurable_of_countable (g A)).comp_aemeasurable (hX i).aemeasurable)
      (a := 0) (b := 1) (fun i => Filter.Eventually.of_forall fun ω => hg01 A (X i ω))
      (t := ε / 2) (by positivity)
    have hfreq : ∀ ω, ∑ a ∈ A, empFreq (fun i => X i ω) a =
        (1 / n : ℝ) * ∑ i, (g A ∘ X i) ω := by
      intro ω
      simp only [empFreq, hg, Function.comp_apply, Finset.natCast_card_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hmean : (1 / n : ℝ) * ∑ i, μ[g A ∘ X i] = ∑ a ∈ A, ν.real {a} := by
      simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hset : {ω | ε / 2 ≤ ∑ a ∈ A, (empFreq (fun i => X i ω) a - ν.real {a})} =
        {ω | ε / 2 ≤ (1 / n : ℝ) * ∑ i, (g A ∘ X i) ω - (1 / n : ℝ) * ∑ i, μ[g A ∘ X i]} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [Finset.sum_sub_distrib, hfreq ω, hmean]
    rw [hset]
    refine hH.trans (le_of_eq ?_)
    congr 1
    ring
  have hsub : {ω | ε ≤ empiricalL1Dist (fun i => X i ω) fun a => ν.real {a}} ⊆
      ⋃ A : Finset α, {ω | ε / 2 ≤ ∑ a ∈ A, (empFreq (fun i => X i ω) a - ν.real {a})} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    refine Set.mem_iUnion.2 ⟨univ.filter fun a => ν.real {a} < empFreq (fun i => X i ω) a, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hsum : ∑ a, empFreq (fun i => X i ω) a = ∑ a, ν.real {a} := by
      rw [sum_empFreq hn, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    have h2 := sum_abs_sub_eq_two_mul_sum_filter _ _ hsum
    unfold empiricalL1Dist at hω
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum fun A _ => hA A).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
  push_cast
  ring

/-- **Sample size for an L¹ deviation bound.** Let `α` be a finite type with decidable equality
and `k` elements, carrying a σ-algebra in which singletons are measurable, and let
`X 0, …, X (n - 1)` be independent random variables on a probability space, each with law `ν`.
For `ε > 0` and `ζ > 0` with `n ≥ 2 * (k + log (1 / ζ)) / ε ^ 2`, the probability that the
`L¹` distance from the empirical frequencies of `X 0, …, X (n - 1)` to the cell probabilities
`ν {a}` is at least `ε` is at most `ζ`.

Source: T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, *Inequalities for
the L1 deviation of the empirical distribution*, HP Laboratories technical report
HPL-2003-97 (R.1) (2003), Theorem 2.1, bound (8), with `φ(π_P) ≥ 2` (Proposition 4.3) and
`2 ^ k ≤ e ^ k`. -/
theorem measureReal_le_empiricalL1Dist_le_of_le {n : ℕ} {X : Fin n → Ω → α} {ν : Measure α}
    (hX : ∀ i, HasLaw (X i) ν μ) (hind : iIndepFun X μ) {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
    (hn : 2 * ((Fintype.card α : ℝ) + log (1 / ζ)) / ε ^ 2 ≤ n) :
    μ.real {ω | ε ≤ empiricalL1Dist (fun i => X i ω) fun a => ν.real {a}} ≤ ζ := by
  refine (measureReal_le_empiricalL1Dist_le hX hind hε.le).trans ?_
  have h2 : (2 : ℝ) ^ Fintype.card α ≤ exp (Fintype.card α) := by
    calc (2 : ℝ) ^ Fintype.card α ≤ exp 1 ^ Fintype.card α := by
          gcongr
          linarith [add_one_le_exp (1 : ℝ)]
      _ = exp (Fintype.card α) := by rw [← exp_nat_mul, mul_one]
  have hk : (Fintype.card α : ℝ) + log (1 / ζ) ≤ n * ε ^ 2 / 2 := by
    have hε2 : 0 < ε ^ 2 := by positivity
    rw [div_le_iff₀ hε2] at hn
    linarith
  calc 2 ^ Fintype.card α * exp (-(n * ε ^ 2 / 2))
      ≤ exp (Fintype.card α) * exp (-(n * ε ^ 2 / 2)) := by gcongr
    _ = exp (Fintype.card α - n * ε ^ 2 / 2) := by rw [← exp_add, ← sub_eq_add_neg]
    _ ≤ exp (-log (1 / ζ)) := by
      gcongr
      linarith
    _ = ζ := by rw [one_div, log_inv, neg_neg, exp_log hζ]

end MathlibExt.Probability.EmpiricalL1Deviation
