/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# For large k, positive success on every question beats every policy that surely fails some question

A policy answers finitely many questions of positive weights $w_q$ and succeeds on question $q$ with
probability $s_q$; with $k$ independent attempts, its pass@k on $q$ is $1 - (1 - s_q)^k$, and its
mean pass@k is $\sum_q w_q (1 - (1 - s_q)^k)$. Then, for finitely many questions of positive weights
and a success vector positive on every question, one $K$ works for all: for every $k \ge K$ the mean
pass@k is larger than that of every success vector that is $0$ on some question. In contrast, if the
success on each question can be chosen freely in a set $A_q$, a maximizer of the weighted mean
success has on every question, for every $k$, a pass@k at least that of any other choice. For a
policy shared by all questions, a maximizer of the mean pass@1 can instead have, for every
$k \ge 2$, a lower mean pass@k than another policy, when it surely fails some question (tests).

* `eventually_sum_passAtK_lt`: for finitely many questions of positive weights and a success vector
  positive on every question, one $K$ works for all: for every $k \ge K$ the mean pass@k is larger
  than that of every success vector that is $0$ on some question.
* `passAtK_le_of_isMaxOn`: if the success on each question can be chosen freely in a set $A_q$, a
  maximizer of the weighted mean success has on every question, for every $k$, a pass@k at least
  that of any other choice.

**Reading.** For two questions of weight $1/2$ and two strategies shared by the questions, $A$ that
solves the first question surely and the second never and $B$ that solves each with probability
$0.45$, the strategy $A$ is the only law with the largest mean pass@1, $0.5$ against $0.475$ for the
uniform law, but for every $k \ge 2$ the uniform law has the larger mean pass@k (tests).

## References

* Y. Yue et al., *Does Reinforcement Learning Really Incentivize Reasoning Capacity in LLMs Beyond
  the Base Model?*, preprint, 2025.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.PassAtKCoverage

open Finset Filter

variable {Q : Type*} [Fintype Q]

/-- **For finitely many questions of positive weights and a success vector positive on every
question, one $K$ works for all: for every $k \ge K$ the mean pass@k is larger than that of every
success vector that is $0$ on some question.** Let finitely many questions have weights $w_q > 0$
and let $0 < s_q \le 1$ for every question $q$. Then there is $K$ such that, for every $k \ge K$ and
every vector $s'$ with $0 \le s'_q \le 1$ for every $q$ and $s'_q = 0$ for some $q$,
$\sum_q w_q (1 - (1 - s'_q)^k) < \sum_q w_q (1 - (1 - s_q)^k)$.

Source: derived here; the question is related to the observation of Y. Yue et al.,
*Does Reinforcement Learning Really Incentivize Reasoning Capacity in LLMs Beyond the Base Model?*,
preprint, 2025. -/
theorem eventually_sum_passAtK_lt {w s : Q → ℝ} (hw : ∀ q, 0 < w q) (hs0 : ∀ q, 0 < s q)
    (hs1 : ∀ q, s q ≤ 1) :
    ∀ᶠ k in atTop, ∀ s' : Q → ℝ, (∀ q, 0 ≤ s' q ∧ s' q ≤ 1) → (∃ q, s' q = 0) →
      ∑ q, w q * passAtK k (s' q) < ∑ q, w q * passAtK k (s q) := by
  classical
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨q₀⟩⟩
  · exact Eventually.of_forall fun k s' _ ⟨q, _⟩ => isEmptyElim q
  -- the smallest weight
  obtain ⟨q₁, -, hq₁⟩ := exists_min_image univ w ⟨q₀, mem_univ q₀⟩
  set W := ∑ q, w q
  -- the mean pass@k of `s` tends to the total weight
  have hlim : Tendsto (fun k => ∑ q, w q * passAtK k (s q)) atTop (nhds W) := by
    have : Tendsto (fun k => ∑ q, w q * passAtK k (s q)) atTop (nhds (∑ q, w q * (1 - 0))) := by
      refine tendsto_finsetSum _ fun q _ => (tendsto_const_nhds.sub ?_).const_mul _
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hs1 q]) (by linarith [hs0 q])
    simpa [W] using this
  filter_upwards [hlim.eventually (lt_mem_nhds (show W - w q₁ < W by linarith [hw q₁]))]
    with k hk s' hs' ⟨q, hq⟩
  -- a vector that fails surely on `q` has mean pass@k at most the total weight less `w q`
  have hle : ∑ q', w q' * passAtK k (s' q') ≤ W - w q₁ := by
    have h1 : ∀ q', w q' * passAtK k (s' q') ≤ w q' * (if q' = q then 0 else 1) := by
      intro q'
      refine mul_le_mul_of_nonneg_left ?_ (hw q').le
      split_ifs with h
      · subst h; simp [passAtK, hq]
      · simp only [passAtK]
        have := pow_nonneg (by linarith [(hs' q').2] : 0 ≤ 1 - s' q') k
        linarith
    calc ∑ q', w q' * passAtK k (s' q') ≤ ∑ q', w q' * (if q' = q then 0 else 1) :=
          sum_le_sum fun q' _ => h1 q'
      _ = W - w q := by
          have e : ∀ q', w q' * (if q' = q then 0 else 1) = w q' - if q' = q then w q' else 0 := by
            intro q'; split_ifs <;> ring
          simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, W]
      _ ≤ W - w q₁ := by linarith [hq₁ q (mem_univ q)]
  linarith

/-- **If the success on each question can be chosen freely in a set $A_q$, a maximizer of the
weighted mean success has on every question, for every $k$, a pass@k at least that of any other
choice.** Let finitely many questions have weights $w_q > 0$, let $A_q \subseteq [0, 1]$ for every
question $q$, and let $a$, with $a_q \in A_q$ for every $q$, maximize $\sum_q w_q b_q$ over the
vectors $b$ with $b_q \in A_q$ for every $q$. Then for every such $b$, every question $q$ and every
$k$, $1 - (1 - b_q)^k \le 1 - (1 - a_q)^k$.

Source: derived here. -/
theorem passAtK_le_of_isMaxOn {w : Q → ℝ} (hw : ∀ q, 0 < w q) {A : Q → Set ℝ}
    (hA : ∀ q, A q ⊆ Set.Icc 0 1) {a : Q → ℝ} (ha : ∀ q, a q ∈ A q)
    (hmax : ∀ b : Q → ℝ, (∀ q, b q ∈ A q) → ∑ q, w q * b q ≤ ∑ q, w q * a q)
    {b : Q → ℝ} (hb : ∀ q, b q ∈ A q) (q : Q) (k : ℕ) :
    passAtK k (b q) ≤ passAtK k (a q) := by
  classical
  -- the maximizer maximizes each coordinate
  have hcoord : b q ≤ a q := by
    have := hmax (Function.update a q (b q)) fun q' => by
      by_cases h : q' = q
      · subst h; simpa using hb q'
      · simpa [Function.update_of_ne h] using ha q'
    rw [← sub_nonneg] at this ⊢
    have hsplit : ∀ c : Q → ℝ, ∑ q', w q' * c q' = w q * c q + ∑ q' ∈ univ.erase q, w q' * c q' :=
      fun c => (add_sum_erase _ _ (mem_univ q)).symm
    rw [hsplit (Function.update a q (b q)), hsplit a] at this
    have hrest : ∑ q' ∈ univ.erase q, w q' * Function.update a q (b q) q' =
        ∑ q' ∈ univ.erase q, w q' * a q' :=
      sum_congr rfl fun q' hq' => by rw [Function.update_of_ne (ne_of_mem_erase hq')]
    rw [hrest, Function.update_self] at this
    have := hw q
    nlinarith
  have hb1 := hA q (hb q)
  have ha1 := hA q (ha q)
  simp only [passAtK]
  have : (1 - a q) ^ k ≤ (1 - b q) ^ k :=
    pow_le_pow_left₀ (by linarith [ha1.2]) (by linarith) k
  linarith

end Cslib.MachineLearning.VerifiableRewards.PassAtKCoverage
