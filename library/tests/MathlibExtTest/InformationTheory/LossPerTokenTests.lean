/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.LossPerToken

/-!
# Tests for the loss averaged over the tokens of each answer

Two answers with data probability $1/2$ each and lengths $1$ and $9$: the mean over the tokens of
each answer teaches the law $(9/10, 1/10)$, whose mean length is $9/5$, the harmonic mean, against
the arithmetic mean $5$, and the divergence from the data law is $\log (5/3)$. With equal positive
lengths the learned law is the data law, and for the lengths $1$ and $9$ an answer of data
probability $0$ gets probability $0$. For a softmax policy with probabilities $(2/5, 3/10, 3/10)$,
advantages $(3/5, -2/5, -2/5)$ and lengths $(5, 1, 10)$, the expected logit updates for the two
wrong answers are both $-3/25$ with the sum, and $-237/2500$ and $33/2500$ respectively with the
mean. A fixed batch with the answers $0, 0, 1$ has the empirical law $(2/3, 1/3)$.
-/

@[expose] public section

namespace MathlibExtTest.InformationTheory.LossPerToken

open Finset Real MathlibExt.Probability.FiniteDist MathlibExt.InformationTheory.LossPerToken

-- Two answers of equal data probability.
@[nolint docBlame]
noncomputable def half : Fin 2 → ℝ := fun _ => 1 / 2

-- The lengths `1` and `9`.
@[nolint docBlame]
noncomputable def lengths : Fin 2 → ℝ := ![1, 9]

-- The data law of two answers of equal probability is a law.
theorem isDist_half : IsDist half := ⟨fun _ => by norm_num [half], by norm_num [half]⟩

-- The lengths are positive.
theorem lengths_pos : ∀ y, 0 < lengths y := fun y => by fin_cases y <;> norm_num [lengths]

/-- Two answers with data probability `1/2` each and lengths `1` and `9`: the per-token mean
teaches the law `(9/10, 1/10)`. -/
example : tilt half (fun y => (lengths y)⁻¹) 0 = 9 / 10 ∧
    tilt half (fun y => (lengths y)⁻¹) 1 = 1 / 10 := by
  simp only [tilt, half, lengths, Fin.sum_univ_two]
  norm_num

/-- On the same two answers the mean length under the learned law is `9/5`, the harmonic mean,
against the mean length `5` of the data. -/
example : ∑ y, tilt half (fun y => (lengths y)⁻¹) y * lengths y = 9 / 5 ∧
    ∑ y, half y * lengths y = 5 := by
  rw [(mean_length_tilt isDist_half lengths_pos).1]
  simp only [half, lengths, Fin.sum_univ_two]
  norm_num

/-- On the same two answers the divergence from the data to the learned law is `log (5/3)`. -/
example : ∑ y, half y * log (half y / tilt half (fun y => (lengths y)⁻¹) y) = log (5 / 3) := by
  rw [(divergence_tilt isDist_half lengths_pos).1]
  simp only [half, lengths, Fin.sum_univ_two]
  have h9 : log (9 : ℝ) = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
    norm_num
  norm_num [h9]
  rw [show (5 / 3 : ℝ) = 5 / 9 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  ring

/-- With equal positive lengths the per-token mean teaches the data law. -/
example {Y : Type*} [Fintype Y] {p : Y → ℝ} (hp : IsDist p) {c : ℝ} (hc : 0 < c) :
    tilt p (fun _ => c⁻¹) = p :=
  ((divergence_tilt (ℓ := fun _ => c) hp fun _ => hc).2.2.2.2).2 fun _ _ _ _ => rfl

/-- For the lengths `1` and `9`, an answer of data probability `0` gets probability `0` under the
learned law. -/
example : tilt ![1, 0] (fun y => (lengths y)⁻¹) 1 = 0 := by
  simp [tilt]

-- The logits `(log 4, log 3, log 3)`.
@[nolint docBlame]
noncomputable def logits : Fin 3 → ℝ := ![log 4, log 3, log 3]

-- Their softmax is `(2/5, 3/10, 3/10)`.
theorem softmax_logits : softmax logits = ![2 / 5, 3 / 10, 3 / 10] := by
  funext y
  fin_cases y <;>
    simp [softmax, logits, Fin.sum_univ_three, exp_log] <;> norm_num

/-- A right answer of length `5` and two wrong answers of lengths `1` and `10`, with probabilities
`(2/5, 3/10, 3/10)` and advantages `(3/5, -2/5, -2/5)`: the expected logit updates for the wrong
answers are both `-3/25` with the sum and respectively `-237/2500` and `33/2500 > 0` with the
mean. -/
example :
    scoreUpdate (softmax logits) ![3 / 5, -2 / 5, -2 / 5] 1 = -3 / 25 ∧
    scoreUpdate (softmax logits) ![3 / 5, -2 / 5, -2 / 5] 2 = -3 / 25 ∧
    scoreUpdate (softmax logits) (fun y => ![3 / 5, -2 / 5, -2 / 5] y / ![5, 1, 10] y) 2 =
      33 / 2500 ∧
    scoreUpdate (softmax logits) (fun y => ![3 / 5, -2 / 5, -2 / 5] y / ![5, 1, 10] y) 1 =
      -237 / 2500 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [(scoreUpdate_spec logits _ _).2.1, softmax_logits] <;>
    simp [Fin.sum_univ_three] <;> norm_num

/-- A fixed batch with the answers `0, 0, 1`: the empirical law is `(2/3, 1/3)`. -/
example : empiricalLaw ![(0 : Fin 2), 0, 1] 0 = 2 / 3 ∧
    empiricalLaw ![(0 : Fin 2), 0, 1] 1 = 1 / 3 := by
  have h0 : (univ.filter fun i : Fin 3 => ![(0 : Fin 2), 0, 1] i = 0).card = 2 := by decide
  have h1 : (univ.filter fun i : Fin 3 => ![(0 : Fin 2), 0, 1] i = 1).card = 1 := by decide
  constructor
  · rw [empiricalLaw, h0]
    norm_num
  · rw [empiricalLaw, h1]
    norm_num

end MathlibExtTest.InformationTheory.LossPerToken
