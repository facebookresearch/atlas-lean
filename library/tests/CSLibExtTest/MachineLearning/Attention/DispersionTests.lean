/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Dispersion
public import CSLibExt.MachineLearning.Attention.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the dispersion of softmax weights

* Among $1001$ logits within $\log 1000$ of each other, every softmax weight is at most $1/2$ and at
  least $1/1000001$.
* Among $1001$ logits, a softmax weight above $1/2$ needs two logits more than $\log 1000$ apart.
* For $n \ge 1$ logits within $\Delta$ of each other, a weight of at least $1/2$ needs
  $e^\Delta \ge n - 1$.
* For the three logits $\log 2$, $0$, $0$, the first weight equals the upper bound $1/2$.
* For one logit, and for logits within $0$ of each other, the weight equals the upper bound and the
  lower bound.
* For an attention head whose scores for one query lie within $\Delta$ of each other, every
  attention weight of $n$ tokens is at most $e^\Delta / (e^\Delta + n - 1)$.

The examples assume what their statements list: logits within $\log 1000$, $\Delta$ or $0$ of each
other, a weight above $1/2$ or at least $1/2$, and scores within $\Delta$ of each other; every
other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.Attention.Dispersion

open Real Cslib.MachineLearning.Attention

/-- Among $1001$ logits within $\log 1000$ of each other, every softmax weight is at most $1/2$. -/
example (z : Fin 1001 → ℝ) (hz : ∀ j k, z j - z k ≤ log 1000) (i : Fin 1001) :
    Real.softmax z i ≤ 1 / 2 := by
  have h := softmax_le_of_forall_sub_le hz i
  rw [exp_log (by norm_num), Fintype.card_fin] at h
  norm_num at h
  exact h

/-- Among $1001$ logits within $\log 1000$ of each other, every softmax weight is at least
$1/1000001$. -/
example (z : Fin 1001 → ℝ) (hz : ∀ j k, z j - z k ≤ log 1000) (i : Fin 1001) :
    1 / 1000001 ≤ Real.softmax z i := by
  have h := le_softmax_of_forall_sub_le hz i
  rw [exp_log (by norm_num), Fintype.card_fin] at h
  norm_num at h
  exact h

/-- Among $1001$ logits, a softmax weight above $1/2$ needs two logits more than $\log 1000$ apart.
-/
example (z : Fin 1001 → ℝ) (i : Fin 1001) (h : 1 / 2 < Real.softmax z i) :
    ∃ j k, log 1000 < z j - z k := by
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have hle := softmax_le_of_forall_sub_le hne i
  rw [exp_log (by norm_num), Fintype.card_fin] at hle
  norm_num at hle
  linarith

/-- For the three logits $\log 2$, $0$, $0$, the first weight equals the upper bound $1/2$. -/
example : Real.softmax ![log 2, 0, 0] 0 = 1 / 2 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hz : ∀ j k, (![log 2, 0, 0] : Fin 3 → ℝ) j - ![log 2, 0, 0] k ≤ log 2 := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp <;> linarith
  have h := (softmax_eq_iff_of_forall_sub_le hz 0).2 (by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    all_goals simp)
  rw [h, exp_log (by norm_num), Fintype.card_fin]
  norm_num

/-- For $n \ge 1$ logits within $\Delta$ of each other, a weight of at least $1/2$ needs
$e^\Delta \ge n - 1$. -/
example {ι : Type*} [Fintype ι] (z : ι → ℝ) {Δ : ℝ} (hz : ∀ j k, z j - z k ≤ Δ) (i : ι)
    (h : 1 / 2 ≤ Real.softmax z i) : (Fintype.card ι : ℝ) - 1 ≤ exp Δ := by
  have hle := softmax_le_of_forall_sub_le hz i
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hpos : 0 < exp Δ + (Fintype.card ι - 1) := by positivity
  rw [le_div_iff₀ hpos] at hle
  nlinarith

/-- For one logit, the weight equals the upper bound and the lower bound. -/
example (z : Fin 1 → ℝ) {Δ : ℝ} (hz : ∀ j k, z j - z k ≤ Δ) :
    Real.softmax z 0 = exp Δ / (exp Δ + (Fintype.card (Fin 1) - 1)) ∧
      Real.softmax z 0 = 1 / (1 + (Fintype.card (Fin 1) - 1) * exp Δ) :=
  ⟨(softmax_eq_iff_of_forall_sub_le hz 0).2 fun j hj => absurd (Subsingleton.elim j 0) hj,
    (softmax_eq_lower_iff_of_forall_sub_le hz 0).2 fun j hj => absurd (Subsingleton.elim j 0) hj⟩

/-- For logits within $0$ of each other, every weight equals the upper bound and the lower bound. -/
example {ι : Type*} [Fintype ι] (z : ι → ℝ) (hz : ∀ j k, z j - z k ≤ 0) (i : ι) :
    Real.softmax z i = exp 0 / (exp 0 + (Fintype.card ι - 1)) ∧
      Real.softmax z i = 1 / (1 + (Fintype.card ι - 1) * exp 0) :=
  ⟨(softmax_eq_iff_of_forall_sub_le hz i).2 fun j _ => by linarith [hz i j, hz j i],
    (softmax_eq_lower_iff_of_forall_sub_le hz i).2 fun j _ => by linarith [hz i j, hz j i]⟩

/-- For an attention head whose scores for the query $i$ lie within $\Delta$ of each other, every
attention weight of the $n$ tokens is at most $e^\Delta / (e^\Delta + n - 1)$. -/
example {n d dk : ℕ} [NeZero dk] (X : Fin n → Fin d → ℝ) (WQ WK : Matrix (Fin d) (Fin dk) ℝ)
    (i : Fin n) {Δ : ℝ}
    (hz : ∀ j k, dotProduct (Matrix.vecMul (X i) WQ) (Matrix.vecMul (X j) WK) / sqrt dk -
      dotProduct (Matrix.vecMul (X i) WQ) (Matrix.vecMul (X k) WK) / sqrt dk ≤ Δ) (j : Fin n) :
    Cslib.MachineLearning.Attention.attentionWeights X WQ WK i j ≤ exp Δ / (exp Δ + (n - 1)) := by
  have h := softmax_le_of_forall_sub_le hz j
  rw [Fintype.card_fin] at h
  exact h

end CSLibExtTest.MachineLearning.Attention.Dispersion
