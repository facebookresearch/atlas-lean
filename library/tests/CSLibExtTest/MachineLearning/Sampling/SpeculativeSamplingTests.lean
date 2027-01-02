/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Sampling.SpeculativeSampling

/-!
# Tests for speculative sampling

* Two tokens: the large model is uniform on $\{\mathrm{false}, \mathrm{true}\}$ and the small
  model always proposes $\mathrm{true}$. A draft is accepted with probability $1/2$, a round with
  two drafts gives $1 + 1/2 + 1/4$ tokens on average, and the tokens are uniform.
* Equal models: every draft is accepted, and a round with $k$ drafts gives $k + 1$ tokens.
* Disjoint supports: every draft is refused, and a round gives one token.
-/

open Finset Cslib.MachineLearning.Sampling.SpeculativeSampling
open MathlibExt.Probability.FinitePrefix (law)
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Sampling.SpeculativeSampling

/-- The fair coin on two tokens. -/
noncomputable def fair : PMF Bool :=
  Cslib.MachineLearning.Sampling.coin 2⁻¹ (ENNReal.inv_le_one.2 one_le_two)

-- `∑ min (uniform, δ_true) = 1/2` on two tokens.
private lemma tsum_min_two :
    ∑' x, min (fair x) (PMF.pure true x) = 2⁻¹ := by
  rw [tsum_fintype, Fintype.sum_bool]
  simp [fair, Cslib.MachineLearning.Sampling.coin, PMF.ofFintype_apply, PMF.pure_apply,
    ENNReal.inv_le_one]

/-- **Two tokens: acceptance.** When the large model is uniform on two tokens and the small model
always proposes the first one, a draft is accepted with probability $1/2$, and the token kept is
uniform. -/
theorem two_tokens_step :
    (step (fair) (PMF.pure true)).map Prod.snd true = 2⁻¹ ∧
      (step (fair) (PMF.pure true)).map Prod.fst =
        fair := by
  obtain ⟨h1, h2, -, -⟩ := step_spec (fair) (PMF.pure true)
  exact ⟨h2.trans tsum_min_two, h1⟩

/-- **Two tokens: tokens per round.** With the same models at every prefix, a round with two
drafts gives $1 + 1/2 + 1/4$ tokens on average. -/
theorem two_tokens_mean :
    ∑' w, draftRound 2 (fun _ => fair) (fun _ => PMF.pure true) w *
      (w.length : ℝ≥0∞) = 1 + 2⁻¹ + 2⁻¹ ^ 2 := by
  rw [(round_length 2).2 fun _ => tsum_min_two]
  simp [sum_range_succ]

/-- **Two tokens: the law.** Successive rounds, with any numbers of drafts, give $N$ independent
uniform tokens. -/
theorem two_tokens_law (N : ℕ) (κ : List Bool → ℕ) :
    generate N (fun _ => fair) (fun _ => PMF.pure true) κ =
      law N (fun _ => fair) :=
  generate_law N _ _ κ

/-- **Equal models.** When the small model equals the large one, a round with $k$ drafts gives
$k + 1$ tokens on average. -/
theorem equal_models {V : Type*} (p : List V → PMF V) (k : ℕ) :
    ∑' w, draftRound k p p w * (w.length : ℝ≥0∞) = k + 1 := by
  rw [(round_length (α := 1) k).2 fun h => by simp [PMF.tsum_coe]]
  simp

/-- **Disjoint supports.** When the two models never give positive weight to the same token, every
draft is refused, and a round with $k$ drafts gives one token. -/
theorem disjoint_supports {V : Type*} (p q : List V → PMF V)
    (hpq : ∀ h x, min (p h x) (q h x) = 0) (k : ℕ) :
    ∑' w, draftRound k p q w * (w.length : ℝ≥0∞) = 1 := by
  rw [(round_length (α := 0) k).2 fun h => by simp [hpq]]
  simp [sum_range_succ']

end CSLibExtTest.MachineLearning.Sampling.SpeculativeSampling
