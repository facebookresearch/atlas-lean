/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# Contrastive decoding against a tempered copy of the expert

Contrastive decoding chooses the next token with an expert law $p_E$ and an amateur law $p_A$: among
the plausible tokens, those $v$ with $p_E(v) \ge \alpha p_E(w)$ for every token $w$, it takes a
token of largest score $\log p_E(v) - \log p_A(v)$. For a positive expert law, when the amateur is a
tempered copy of the expert, $p_A$ proportional to $p_E^\beta$ for a real $\beta$, the score is
$(1 - \beta) \log p_E(v)$ plus a constant. So for $\beta < 1$ and $\alpha \le 1$, the tokens of
largest score among the plausible ones are those of largest expert probability, as in greedy
decoding; for $\beta > 1$ they are the plausible tokens of smallest expert probability; for
$\beta = 1$ all scores are equal. Without the plausibility constraint, the chosen token can have an
expert probability as small as wished.

* `score`: the score $\log p_E(v) - \log p_A(v)$ of a token.
* `plausible`: the tokens $v$ with $p_E(v) \ge \alpha p_E(w)$ for every token $w$.
* `score_softmax_mul_log`: for a positive expert law and an amateur proportional to $p_E^\beta$, the
  score is $(1 - \beta) \log p_E(v)$ plus a constant.
* `score_lt_score_iff`: for a positive expert law and an amateur proportional to $p_E^\beta$, scores
  are ordered as the expert probabilities when $\beta < 1$, in the reverse order when $\beta > 1$,
  and are all equal when $\beta = 1$.
* `isMaxOn_score_iff`: for a positive expert law, an amateur proportional to $p_E^\beta$ and any set
  of tokens, the tokens of largest score are those of largest expert probability when $\beta < 1$
  and those of smallest expert probability when $\beta > 1$.
* `isMaxOn_plausible_iff`: for a positive expert law, an amateur proportional to $p_E^\beta$,
  $\beta < 1$ and $\alpha \le 1$, the tokens of largest score among the plausible ones are the
  tokens of largest expert probability.
* `exists_score_max_lt`: for every $\varepsilon > 0$, the expert law $(1 - \delta, \delta)$ with
  $\delta = \min(\varepsilon, 1)/3$ and the amateur proportional to its square give the larger score
  to the token of expert probability $\delta < \varepsilon$.

**Reading.** For the expert law $(6/10, 3/10, 1/10)$ and $\alpha = 1/10$, an amateur at temperature
$2$, proportional to $p_E^{1/2}$, makes contrastive decoding choose the token of probability $6/10$,
while an amateur at temperature $1/2$, proportional to $p_E^2$, makes it choose the token of
probability $1/10$ (tests).

## References

* X. L. Li et al., *Contrastive Decoding: Open-ended Text Generation as Optimization*, ACL, 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.ContrastiveDecoding

open Real Finset

variable {V : Type*} [Fintype V]

/-- **The score $\log p_E(v) - \log p_A(v)$ of a token.** For an expert law $p_E$ and an amateur law
$p_A$ on a finite set of tokens, the score of a token $v$ is $\log p_E(v) - \log p_A(v)$. For the
reading both laws are positive, as the comparisons below assume; otherwise Lean's convention
$\log 0 = 0$ applies.

Source: introduced here, as notation, for the score of contrastive decoding of X. L. Li et al.,
*Contrastive Decoding: Open-ended Text Generation as Optimization*, ACL, 2023, in substance. -/
noncomputable def score (pE pA : V → ℝ) (v : V) : ℝ := log (pE v) - log (pA v)

/-- **The plausible tokens.** For a real $\alpha$ and an expert law $p_E$ on a finite set of tokens,
the plausible tokens are those $v$ with $p_E(v) \ge \alpha p_E(w)$ for every token $w$; for
$p_E \ge 0$ this is $p_E(v) \ge \alpha \max_w p_E(w)$.

Source: introduced here, as notation, for the plausibility constraint of X. L. Li et al.,
*Contrastive Decoding: Open-ended Text Generation as Optimization*, ACL, 2023, in substance. -/
noncomputable def plausible (α : ℝ) (pE : V → ℝ) : Finset V :=
  univ.filter fun v => ∀ w, α * pE w ≤ pE v

/-- **For the amateur that is the softmax of $\beta \log p_E$, the score is
$(1 - \beta) \log p_E(v)$ plus a constant.** For a function $p_E$ on a finite set of tokens, a real
$\beta$ and a token $v$, with the amateur the softmax of $\beta \log p_E$, which is $p_E^\beta$
divided by its sum when $p_E > 0$, the score of $v$ is
$(1 - \beta) \log p_E(v) + \log \sum_w e^{\beta \log p_E(w)}$.

Source: derived here. -/
theorem score_softmax_mul_log (pE : V → ℝ) (β : ℝ) (v : V) :
    score pE (softmax fun w => β * log (pE w)) v =
      (1 - β) * log (pE v) + logSumExp fun w => β * log (pE w) := by
  have : Nonempty V := ⟨v⟩
  rw [score, log_softmax]
  ring

/-- **For a positive expert law and an amateur proportional to $p_E^\beta$, scores are ordered as
the expert probabilities when $\beta < 1$, in the reverse order when $\beta > 1$, and are all equal
when $\beta = 1$.** Let $p_E(v) > 0$ for every token $v$, let $\beta$ be real and let the amateur be
the softmax of $\beta \log p_E$. For tokens $v$ and $w$: if $\beta < 1$, the score of $v$ is below
that of $w$ if and only if $p_E(v) < p_E(w)$; if $\beta > 1$, if and only if $p_E(w) < p_E(v)$; and
if $\beta = 1$, the two scores are equal.

Source: derived here. -/
theorem score_lt_score_iff {pE : V → ℝ} (hp : ∀ v, 0 < pE v) {β : ℝ} (v w : V) :
    (β < 1 → (score pE (softmax fun u => β * log (pE u)) v <
        score pE (softmax fun u => β * log (pE u)) w ↔ pE v < pE w)) ∧
    (1 < β → (score pE (softmax fun u => β * log (pE u)) v <
        score pE (softmax fun u => β * log (pE u)) w ↔ pE w < pE v)) ∧
    (β = 1 → score pE (softmax fun u => β * log (pE u)) v =
        score pE (softmax fun u => β * log (pE u)) w) := by
  simp only [score_softmax_mul_log pE]
  refine ⟨fun h => ?_, fun h => ?_, fun h => by rw [h]; ring⟩
  · rw [add_lt_add_iff_right, mul_lt_mul_iff_of_pos_left (by linarith),
      log_lt_log_iff (hp v) (hp w)]
  · rw [add_lt_add_iff_right, mul_lt_mul_left_of_neg (by linarith), log_lt_log_iff (hp w) (hp v)]

/-- **For a positive expert law, an amateur proportional to $p_E^\beta$ and any set of tokens, the
tokens of largest score are those of largest expert probability when $\beta < 1$ and those of
smallest expert probability when $\beta > 1$.** Let $p_E(v) > 0$ for every token $v$, let $\beta$ be
real, let the amateur be the softmax of $\beta \log p_E$, and let $S$ be a finite set of tokens. For
a token $v$: if $\beta < 1$, every token of $S$ has a score at most that of $v$ if and only if every
token of $S$ has an expert probability at most $p_E(v)$; if $\beta > 1$, if and only if every token
of $S$ has an expert probability at least $p_E(v)$.

Source: derived here. -/
theorem isMaxOn_score_iff {pE : V → ℝ} (hp : ∀ v, 0 < pE v) {β : ℝ} (S : Finset V) (v : V) :
    (β < 1 → ((∀ w ∈ S, score pE (softmax fun u => β * log (pE u)) w ≤
        score pE (softmax fun u => β * log (pE u)) v) ↔ ∀ w ∈ S, pE w ≤ pE v)) ∧
    (1 < β → ((∀ w ∈ S, score pE (softmax fun u => β * log (pE u)) w ≤
        score pE (softmax fun u => β * log (pE u)) v) ↔ ∀ w ∈ S, pE v ≤ pE w)) := by
  refine ⟨fun hβ => ?_, fun hβ => ?_⟩
  · refine forall₂_congr fun w _ => ?_
    rw [← not_lt, ← not_lt, ((score_lt_score_iff hp v w).1 hβ)]
  · refine forall₂_congr fun w _ => ?_
    rw [← not_lt, ← not_lt, ((score_lt_score_iff hp v w).2.1 hβ)]

/-- **For a positive expert law, an amateur proportional to $p_E^\beta$, $\beta < 1$ and
$\alpha \le 1$, the tokens of largest score among the plausible ones are the tokens of largest
expert probability.** Let $p_E(v) > 0$ for every token $v$, $\beta < 1$, $\alpha \le 1$, and let the
amateur be the softmax of $\beta \log p_E$. A token $v$ is plausible and has a score at least that
of every plausible token if and only if $p_E(w) \le p_E(v)$ for every token $w$.

Source: derived here. -/
theorem isMaxOn_plausible_iff {pE : V → ℝ} (hp : ∀ v, 0 < pE v) {β α : ℝ} (hβ : β < 1)
    (hα : α ≤ 1) (v : V) :
    (v ∈ plausible α pE ∧ ∀ w ∈ plausible α pE, score pE (softmax fun u => β * log (pE u)) w ≤
        score pE (softmax fun u => β * log (pE u)) v) ↔ ∀ w, pE w ≤ pE v := by
  have : Nonempty V := ⟨v⟩
  have hmem : ∀ u, (∀ w, pE w ≤ pE u) → u ∈ plausible α pE := fun u hu => by
    simp only [plausible, mem_filter, mem_univ, true_and]
    intro w
    rcases le_or_gt α 0 with h0 | h0
    · nlinarith [hp w, hp u]
    · nlinarith [hp w, hu w]
  rw [(isMaxOn_score_iff hp (plausible α pE) v).1 hβ]
  constructor
  · rintro ⟨-, hv⟩ w
    obtain ⟨u, -, hu⟩ := exists_max_image univ pE univ_nonempty
    have hu' : ∀ w, pE w ≤ pE u := fun w => hu w (mem_univ w)
    exact (hu' w).trans (hv u (hmem u hu'))
  · intro hv
    exact ⟨hmem v hv, fun w _ => hv w⟩

/-- **Without the plausibility constraint, for every $\varepsilon > 0$, the expert law
$(1 - \delta, \delta)$ with $\delta = \min(\varepsilon, 1)/3$ and the amateur proportional to its
square give the larger score to the token of expert probability $\delta < \varepsilon$.** For every
$\varepsilon > 0$, with $\delta = \min(\varepsilon, 1)/3$, the expert law
$p_E = (1 - \delta, \delta)$ on two tokens and the amateur the softmax of $2 \log p_E$, the second
token has a strictly larger score than the first, and its expert probability $\delta$ is less than
$\varepsilon$.

Source: derived here. -/
theorem exists_score_max_lt (ε : ℝ) (hε : 0 < ε) :
    let δ := min ε 1 / 3
    let pE : Fin 2 → ℝ := ![1 - δ, δ]
    score pE (softmax fun u => 2 * log (pE u)) 0 < score pE (softmax fun u => 2 * log (pE u)) 1 ∧
      pE 1 < ε := by
  intro δ pE
  have hδ0 : 0 < δ := by simp only [δ]; positivity
  have hδ : δ ≤ 1 / 3 := by simp only [δ]; linarith [min_le_right ε 1]
  have hp : ∀ v, 0 < pE v := fun v => by fin_cases v <;> simp [pE] <;> linarith
  refine ⟨?_, ?_⟩
  · have h := ((score_lt_score_iff hp 0 1).2.1 (by norm_num : (1 : ℝ) < 2)).2
    exact h (by simp [pE]; linarith)
  · simp only [pE, Matrix.cons_val_one, Matrix.cons_val_zero, δ]
    linarith [min_le_left ε 1]

end Cslib.MachineLearning.LanguageModels.ContrastiveDecoding
