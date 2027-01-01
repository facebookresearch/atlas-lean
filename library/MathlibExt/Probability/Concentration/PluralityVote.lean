/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.HoeffdingBounded

/-!
# Error bounds for plurality votes

Let `X 0, …, X (n - 1)` be independent random variables with a common law `ν` on a finite type
`α` of answers, and let `a₀` be an answer at least as likely as every other one. The answer `a₀`
is the strict plurality winner of a sample when it receives more votes than every other answer;
ties count against it. For every other answer `a`, the difference between the votes for `a₀` and
for `a` is a sum of independent variables with values in `[-1, 1]` and mean
`ν {a₀} - ν {a}`, so Hoeffding's inequality bounds the probability that `a` gets at least as many
votes as `a₀` by `exp (-(n (ν {a₀} - ν {a}) ^ 2 / 2))`, and a union bound over the other answers
bounds the probability that `a₀` is not the strict plurality winner.

## Main definitions

* `IsPluralityWinner`: an answer receives more votes than every other answer.

## Main results

* `measureReal_not_isPluralityWinner_le`: the union bound
  `∑_{a ≠ a₀} exp (-(n (ν {a₀} - ν {a}) ^ 2 / 2))`.
* `measureReal_not_isPluralityWinner_le_mul`: with a common gap `Δ ≥ 0`, the bound
  `(|α| - 1) exp (-(n Δ ^ 2 / 2))`.
* `measureReal_card_true_le_card_false_le`: for two answers, the probability that the answer of
  probability `p ≥ 1/2` gets no more votes than the other is at most `exp (-(n (2 p - 1) ^ 2 / 2))`.

## References

* X. Wang et al., *Self-Consistency Improves Chain of Thought Reasoning in Language Models*,
  ICLR 2023 (not read; unverified).
* M. de Condorcet, *Essai sur l'application de l'analyse à la probabilité des décisions rendues à
  la pluralité des voix*, 1785 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

namespace MathlibExt.Probability.PluralityVote

variable {α : Type*} [DecidableEq α]

/-- **Strict plurality winner.** Let $\alpha$ be a type of answers and $x_1, \dots, x_n$ a list of
votes in $\alpha$. For an answer $a$ let $N_a = \#\{i : x_i = a\}$ be the number of votes for $a$.
An answer $a_0$ is the strict plurality winner of the votes when $N_a < N_{a_0}$ for every answer
$a \ne a_0$: a tie with another answer does not count as a win. In the formal statement the votes
are indexed from $0$.

Source: derived here. -/
def IsPluralityWinner {n : ℕ} (x : Fin n → α) (a₀ : α) : Prop :=
  ∀ a, a ≠ a₀ → #{i | x i = a} < #{i | x i = a₀}

instance instDecidableIsPluralityWinner {n : ℕ} [Fintype α] (x : Fin n → α) (a₀ : α) :
    Decidable (IsPluralityWinner x a₀) :=
  inferInstanceAs (Decidable (∀ a, a ≠ a₀ → _))

variable [MeasurableSpace α] [MeasurableSingletonClass α]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- For one other answer `a`, Hoeffding's inequality for the votes for `a₀` minus the votes for `a`.
private theorem measureReal_card_le_card_le [Finite α] {n : ℕ} {X : Fin n → Ω → α}
    {ν : Measure α} (hX : ∀ i, HasLaw (X i) ν μ) (hind : iIndepFun X μ) {a₀ a : α}
    (hle : ν.real {a} ≤ ν.real {a₀}) :
    μ.real {ω | #{i | X i ω = a₀} ≤ #{i | X i ω = a}} ≤
      exp (-(n * (ν.real {a₀} - ν.real {a}) ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul, zero_div, neg_zero, exp_zero]
    exact measureReal_le_one
  have : IsProbabilityMeasure ν := (hX ⟨0, hn⟩).isProbabilityMeasure_iff.1 inferInstance
  have := Fintype.ofFinite α
  set g : α → ℝ := fun y => (if y = a₀ then 1 else 0) - (if y = a then 1 else 0) with hg
  have hg1 : ∀ y, g y ∈ Set.Icc (-1 : ℝ) 1 := by
    intro y
    simp only [hg]
    split_ifs with h1 h2 <;> norm_num
  have hint : ∀ i, μ[g ∘ X i] = ν.real {a₀} - ν.real {a} := by
    intro i
    rw [(hX i).integral_comp (measurable_of_countable g).aestronglyMeasurable,
      integral_fintype (f := g) Integrable.of_finite]
    simp only [hg, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
      sum_ite_eq', mem_univ, ite_true]
  have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le
    (Z := fun i => g ∘ X i) (hind.comp (fun _ => g) fun _ => measurable_of_countable _)
    (fun i => (measurable_of_countable g).comp_aemeasurable (hX i).aemeasurable)
    (a := -1) (b := 1) (fun i => Filter.Eventually.of_forall fun ω => hg1 (X i ω))
    (t := ν.real {a₀} - ν.real {a}) (sub_nonneg.2 hle)
  have hsum : ∀ ω, ∑ i, (g ∘ X i) ω = (#{i | X i ω = a₀} : ℝ) - #{i | X i ω = a} := by
    intro ω
    simp only [hg, Function.comp_apply, sum_sub_distrib, natCast_card_filter]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hset : {ω | #{i | X i ω = a₀} ≤ #{i | X i ω = a}} =
      {ω | (1 / n : ℝ) * ∑ i, (g ∘ X i) ω - (1 / n : ℝ) * ∑ i, μ[g ∘ X i] ≤
        -(ν.real {a₀} - ν.real {a})} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hint, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Nat.cast_le (α := ℝ)]
    constructor
    · intro h
      have : (1 / n : ℝ) * ((#{i | X i ω = a₀} : ℝ) - #{i | X i ω = a}) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have h2 : (1 / n : ℝ) * (n * (ν.real {a₀} - ν.real {a})) = ν.real {a₀} - ν.real {a} := by
        field_simp
      linarith
    · intro h
      have h2 : (1 / n : ℝ) * (n * (ν.real {a₀} - ν.real {a})) = ν.real {a₀} - ν.real {a} := by
        field_simp
      have h3 : (1 / n : ℝ) * ((#{i | X i ω = a₀} : ℝ) - #{i | X i ω = a}) ≤ 0 := by linarith
      have h4 : (#{i | X i ω = a₀} : ℝ) - #{i | X i ω = a} ≤ 0 := by
        by_contra hc
        rw [not_le] at hc
        have : 0 < (1 / n : ℝ) * ((#{i | X i ω = a₀} : ℝ) - #{i | X i ω = a}) :=
          mul_pos (by positivity) hc
        linarith
      linarith
  rw [hset]
  refine hH.trans (le_of_eq ?_)
  congr 1
  ring

/-- **Error bound for a plurality vote.** Let $\alpha$ be a finite set of answers, with a
σ-algebra in which every singleton is measurable, let $\nu$ be a measure on $\alpha$, and let
$X_1, \dots, X_n$ be independent random variables on a probability space, each with law $\nu$.
Let $a_0 \in \alpha$ be an answer with $\nu(\{a\}) \le \nu(\{a_0\})$ for every answer $a \ne a_0$.
For an answer $a$ let $N_a = \#\{i : X_i = a\}$ be the number of votes for $a$. Then the
probability that $a_0$ is not the strict plurality winner, that is, that $N_a \ge N_{a_0}$ for
some answer $a \ne a_0$, is at most

$$\sum_{a \ne a_0} \exp\Bigl(-\frac{n\, (\nu(\{a_0\}) - \nu(\{a\}))^2}{2}\Bigr).$$

In the formal statement the votes are indexed from $0$.

Source: derived here. -/
theorem measureReal_not_isPluralityWinner_le [Fintype α] {n : ℕ} {X : Fin n → Ω → α}
    {ν : Measure α} (hX : ∀ i, HasLaw (X i) ν μ) (hind : iIndepFun X μ) {a₀ : α}
    (hmode : ∀ a, a ≠ a₀ → ν.real {a} ≤ ν.real {a₀}) :
    μ.real {ω | ¬ IsPluralityWinner (fun i => X i ω) a₀} ≤
      ∑ a ∈ univ.erase a₀, exp (-(n * (ν.real {a₀} - ν.real {a}) ^ 2 / 2)) := by
  have hsub : {ω | ¬ IsPluralityWinner (fun i => X i ω) a₀} ⊆
      ⋃ a ∈ univ.erase a₀, {ω | #{i | X i ω = a₀} ≤ #{i | X i ω = a}} := by
    intro ω hω
    simp only [IsPluralityWinner, not_forall, not_lt, Set.mem_ofPred_eq] at hω
    obtain ⟨a, ha, h⟩ := hω
    exact Set.mem_biUnion (mem_erase.2 ⟨ha, mem_univ a⟩) h
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  exact sum_le_sum fun a ha => measureReal_card_le_card_le hX hind (hmode a (ne_of_mem_erase ha))

/-- **Error bound for a plurality vote with a uniform gap.** Let $\alpha$ be a finite set of
$|\alpha|$ answers, with a σ-algebra in which every singleton is measurable, let $\nu$ be a measure
on $\alpha$, and let $X_1, \dots, X_n$ be independent random variables on a probability space,
each with law $\nu$. Let $a_0 \in \alpha$ and $\Delta \ge 0$ with
$\nu(\{a_0\}) - \nu(\{a\}) \ge \Delta$ for every answer $a \ne a_0$, for instance the smallest of
these gaps when it is nonnegative. For an answer $a$ let $N_a = \#\{i : X_i = a\}$ be the number of
votes for $a$. Then the probability that $a_0$ is not the strict plurality winner, that is, that
$N_a \ge N_{a_0}$ for some answer $a \ne a_0$, is at most

$$(|\alpha| - 1) \exp\Bigl(-\frac{n \Delta^2}{2}\Bigr).$$

In the formal statement the votes are indexed from $0$.

Source: derived here. -/
theorem measureReal_not_isPluralityWinner_le_mul [Fintype α] {n : ℕ} {X : Fin n → Ω → α}
    {ν : Measure α} (hX : ∀ i, HasLaw (X i) ν μ) (hind : iIndepFun X μ) {a₀ : α} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hgap : ∀ a, a ≠ a₀ → Δ ≤ ν.real {a₀} - ν.real {a}) :
    μ.real {ω | ¬ IsPluralityWinner (fun i => X i ω) a₀} ≤
      ((Fintype.card α : ℝ) - 1) * exp (-(n * Δ ^ 2 / 2)) := by
  calc μ.real {ω | ¬ IsPluralityWinner (fun i => X i ω) a₀}
      ≤ ∑ a ∈ univ.erase a₀, exp (-(n * (ν.real {a₀} - ν.real {a}) ^ 2 / 2)) :=
        measureReal_not_isPluralityWinner_le hX hind fun a ha => by linarith [hgap a ha]
    _ ≤ ∑ _a ∈ univ.erase a₀, exp (-(n * Δ ^ 2 / 2)) := by
        refine sum_le_sum fun a ha => exp_le_exp.2 ?_
        have h := pow_le_pow_left₀ hΔ (hgap a (ne_of_mem_erase ha)) 2
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
    _ = ((Fintype.card α : ℝ) - 1) * exp (-(n * Δ ^ 2 / 2)) := by
        rw [sum_const, card_erase_of_mem (mem_univ a₀), card_univ, nsmul_eq_mul,
          Nat.cast_sub (Fintype.card_pos_iff.2 ⟨a₀⟩), Nat.cast_one]

-- The binary case: with p = ν{true} ≥ 1/2, the votes for true are at most the votes for false
-- with probability at most exp(-n (2p - 1)^2 / 2). Main states the same bound for majority
-- votes (`majority_failure_le`), so this corollary gets no page of its own.
theorem measureReal_card_true_le_card_false_le {n : ℕ} {X : Fin n → Ω → Bool} {ν : Measure Bool}
    (hX : ∀ i, HasLaw (X i) ν μ) (hind : iIndepFun X μ) (hp : 1 / 2 ≤ ν.real {true}) :
    μ.real {ω | #{i | X i ω = true} ≤ #{i | X i ω = false}} ≤
      exp (-(n * (2 * ν.real {true} - 1) ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul, zero_div, neg_zero, exp_zero]
    exact measureReal_le_one
  have : IsProbabilityMeasure ν := (hX ⟨0, hn⟩).isProbabilityMeasure_iff.1 inferInstance
  have hsum1 : ν.real {true} + ν.real {false} = 1 := by
    have h := sum_measureReal_singleton (μ := ν) (univ : Finset Bool)
    rw [Fintype.sum_bool, coe_univ, probReal_univ] at h
    exact h
  have hset : {ω | #{i | X i ω = true} ≤ #{i | X i ω = false}} =
      {ω | ¬ IsPluralityWinner (fun i => X i ω) true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, IsPluralityWinner, Bool.forall_bool, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, and_true, Bool.false_eq_true, not_false_eq_true, forall_const, not_lt]
  rw [hset]
  refine (measureReal_not_isPluralityWinner_le hX hind fun a ha => ?_).trans (le_of_eq ?_)
  · cases a
    · linarith
    · exact absurd rfl ha
  · rw [show univ.erase true = {false} from rfl, sum_singleton,
      show ν.real {true} - ν.real {false} = 2 * ν.real {true} - 1 by linarith]

end MathlibExt.Probability.PluralityVote
