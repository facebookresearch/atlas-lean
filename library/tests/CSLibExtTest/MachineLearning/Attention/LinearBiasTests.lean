/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.LinearBias
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for attention with linear biases

* For two keys, $m > 0$, $\Delta \ge 0$ and the scores $(0, \Delta)$, the key at distance $1$ gets
  exactly the largest share
  $e^\Delta (e^{-m} - e^{-2m}) / ((1 - e^{-m}) + e^\Delta (e^{-m} - e^{-2m}))$.
* For $n \ge 1$ keys, $D \le n$, $m > 0$ and equal scores, the keys at distance at least $D$ get
  exactly $(e^{-mD} - e^{-mn}) / (1 - e^{-mn})$, the bound with $\Delta = 0$.
* For $100$ keys, $m = 1$ and scores within $10$ of each other, the keys at distance at least $20$
  get at most $e^{-10}$ of the attention.

The first example assumes $m > 0$ and $\Delta \ge 0$, the second $n \ge 1$, $D \le n$ and $m > 0$,
and the third scores within $10$ of each other; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.Attention.LinearBias

open Real Finset Cslib.MachineLearning.Attention

/-- For two keys, $m > 0$, $\Delta \ge 0$ and the scores $(0, \Delta)$, the key at distance $1$ gets
exactly the largest share. -/
example {m Δ : ℝ} (hm : 0 < m) (hΔ : 0 ≤ Δ) :
    ∑ d ∈ univ.filter (fun d : Fin 2 => 1 ≤ (d : ℕ)),
        Real.softmax (fun d : Fin 2 => ![0, Δ] d - m * ((d : ℕ) : ℝ)) d =
      exp Δ * (exp (-(m * 1)) - exp (-(m * 2))) /
        (1 - exp (-(m * 1)) + exp Δ * (exp (-(m * 1)) - exp (-(m * 2)))) := by
  have hs : ∀ j k : Fin 2, ![0, Δ] j - ![0, Δ] k ≤ Δ := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp <;> linarith
  have h := (sum_softmax_linearBias_le (n := 2) (D := 1) (by norm_num) (by norm_num) hm hs).2.2 (by
    intro j k hj hk
    fin_cases j <;> fin_cases k <;> simp_all)
  simpa using h

/-- For $n \ge 1$ keys, $D \le n$, $m > 0$ and equal scores, the keys at distance at least $D$ get
exactly $(e^{-mD} - e^{-mn}) / (1 - e^{-mn})$. -/
example {n D : ℕ} (hn : 0 < n) (hD : D ≤ n) {m : ℝ} (hm : 0 < m) (c : ℝ) :
    ∑ d ∈ univ.filter (fun d : Fin n => D ≤ (d : ℕ)),
        Real.softmax (fun d : Fin n => c - m * ((d : ℕ) : ℝ)) d =
      (exp (-(m * D)) - exp (-(m * n))) / (1 - exp (-(m * n))) := by
  have h := ((sum_softmax_linearBias_le (s := fun _ : Fin n => c) hn hD hm (Δ := 0)
    (fun _ _ => by simp)).2).2 (fun _ _ _ _ => by simp)
  rw [show (fun d : Fin n => c - m * ((d : ℕ) : ℝ)) =
    fun d => (fun _ : Fin n => c) d - m * ((d : ℕ) : ℝ) from rfl, h, exp_zero, one_mul]
  ring_nf

/-- For $100$ keys, $m = 1$ and scores within $10$ of each other, the keys at distance at least $20$
get at most $e^{-10}$ of the attention. -/
example (s : Fin 100 → ℝ) (hs : ∀ j k, s j - s k ≤ 10) :
    ∑ d ∈ univ.filter (fun d : Fin 100 => 20 ≤ (d : ℕ)),
        Real.softmax (fun d : Fin 100 => s d - 1 * ((d : ℕ) : ℝ)) d ≤
      exp (-10) := by
  have h := sum_softmax_linearBias_le_exp (n := 100) (D := 20) (by norm_num) (by norm_num) one_pos
    hs
  norm_num at h ⊢
  exact h

end CSLibExtTest.MachineLearning.Attention.LinearBias
