/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.LateCredit

/-!
# Tests for late rewards credited to the current action

The tests use blocks of $1$ and $5$ steps, the symmetric chain started uniformly with stay
probability $\rho$, independent actions and a mixture of delay tables with the same current-action
law.

* Blocks of $1$ step and $d=1$, at times $2$ and $3$: the seen difference is $-(\mu_1-\mu_0)$.
* Blocks of $5$ steps over the times $10$ to $19$: the shares $1$, $3/5$, $1/5$ and $-1/5$ for
  $d = 0, 1, 2, 3$.
* Blocks of $5$ steps, $d = 2$, the first $2$ steps of each block left out: the true difference,
  from $6$ of the $10$ times.
* Keeping the action with probability $1/2$ and $d \ge 1$: no difference; with probability $9/10$
  and $d = 2$: the share $16/25$.
* Independent actions with the law $(2/3, 1/3)$: no difference.
* Equal mean rewards and both current actions of positive probability: no difference.
* Keeping with probability $9/10$ and a delay of $1$ or $2$ with probability $1/2$ each: the share
  $18/25$.
-/

@[expose] public section

namespace MathlibExt.Probability.Decision.LateCreditTest

open Finset MathlibExt.Probability.Decision.LateCredit

/-- For actions that change at every step, a delay of $1$ and the times $2$ and $3$, the seen
difference is $-(\mu_1 - \mu_0)$. -/
theorem alternate_every_step (μ : Fin 2 → ℝ) :
    seenDifference (pairTable (blockAction 1) 1 (Ico 2 4)) μ = -(μ 1 - μ 0) := by
  have h := (blocks (m := 1) (d := 1) (k := 1) le_rfl le_rfl μ).1 le_rfl
  norm_num at h
  rw [h]
  ring

/-- For blocks of $5$ steps over the times $10$ to $19$, the seen difference is $\mu_1 - \mu_0$ for
$d = 0$, $3/5$, $1/5$ and $-1/5$ times $\mu_1 - \mu_0$ for $d = 1, 2, 3$. -/
theorem blocks_of_five (μ : Fin 2 → ℝ) :
    seenDifference (pairTable (blockAction 5) 0 (Ico 10 20)) μ = μ 1 - μ 0 ∧
    seenDifference (pairTable (blockAction 5) 1 (Ico 10 20)) μ = 3 / 5 * (μ 1 - μ 0) ∧
    seenDifference (pairTable (blockAction 5) 2 (Ico 10 20)) μ = 1 / 5 * (μ 1 - μ 0) ∧
    seenDifference (pairTable (blockAction 5) 3 (Ico 10 20)) μ = -1 / 5 * (μ 1 - μ 0) := by
  have h0 := (blocks (m := 5) (d := 0) (k := 1) (by norm_num) le_rfl μ).1 (by norm_num)
  have h1 := (blocks (m := 5) (d := 1) (k := 1) (by norm_num) le_rfl μ).1 (by norm_num)
  have h2 := (blocks (m := 5) (d := 2) (k := 1) (by norm_num) le_rfl μ).1 (by norm_num)
  have h3 := (blocks (m := 5) (d := 3) (k := 1) (by norm_num) le_rfl μ).1 (by norm_num)
  norm_num at h0 h1 h2 h3
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [h1]
  · rw [h2]
  · rw [h3]; ring

/-- For blocks of $5$ steps over the times $10$ to $19$, a delay of $2$ and the first $2$ steps of
each block left out, the seen difference is $\mu_1 - \mu_0$, and $6$ times are kept. -/
theorem wait_two (μ : Fin 2 → ℝ) :
    seenDifference (pairTable (blockAction 5) 2 {t ∈ Ico 10 20 | 2 ≤ t % 5}) μ = μ 1 - μ 0 ∧
    #{t ∈ Ico 10 20 | 2 ≤ t % 5} = 6 := by
  have h := (blocks (m := 5) (d := 2) (k := 1) (by norm_num) le_rfl μ).2 2 le_rfl (by norm_num)
  norm_num at h
  exact h

/-- For the symmetric chain started uniformly, stay probability $1/2$ and delay $d\ge1$ give
difference $0$; stay probability $9/10$ and delay $2$ give $16/25$ times $\mu_1-\mu_0$.
-/
theorem keep_numbers (μ : Fin 2 → ℝ) (d : ℕ) (hd : 1 ≤ d) :
    seenDifference (keepTable (1 / 2) d) μ = 0 ∧
    seenDifference (keepTable (9 / 10) 2) μ = 16 / 25 * (μ 1 - μ 0) := by
  refine ⟨?_, ?_⟩
  · rw [keeping]
    norm_num
    exact Or.inl (by omega)
  · rw [keeping]
    norm_num

/-- For earlier and current actions drawn independently with the law $(2/3, 1/3)$, the seen
difference is $0$. -/
theorem fresh_actions (μ : Fin 2 → ℝ) :
    seenDifference (fun i j => ![2 / 3, 1 / 3] i * ![2 / 3, 1 / 3] j) μ = 0 :=
  (independent_actions ![2 / 3, 1 / 3] ![2 / 3, 1 / 3] μ (by norm_num) (by norm_num)).1

/-- For every law of the pair of actions under which both current actions have positive probability,
equal mean rewards give the seen difference $0$. -/
theorem no_difference (w : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ) (hw : ∑ i, ∑ j, w i j = 1)
    (h0 : 0 < ∑ i, w i 0) (h1 : 0 < ∑ i, w i 1) (hμ : μ 0 = μ 1) :
    seenDifference w μ = 0 := by
  rw [(seen_difference w μ hw h0 h1).1, hμ, sub_self, zero_mul]

-- The columns of the table of the chain that keeps its action add up to `1/2`.
private theorem keepTable_column (ρ : ℝ) (d : ℕ) (j : Fin 2) : ∑ i, keepTable ρ d i j = 1 / 2 := by
  have hπ : ∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by norm_num [Fin.sum_univ_two]
  have hK : keepMatrix ρ = ProbabilityTheory.stickyKernel ![1 / 2, 1 / 2] (2 * ρ - 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [keepMatrix, ProbabilityTheory.stickyKernel_apply] <;>
      ring
  simp only [keepTable, hK, ProbabilityTheory.stickyKernel_pow hπ, Fin.sum_univ_two,
    ProbabilityTheory.stickyKernel_apply]
  fin_cases j <;> simp <;> ring

/-- For the symmetric chain started uniformly with stay probability $9/10$, the equal mixture of the
delay-$1$ and delay-$2$ tables gives $18/25$ times $\mu_1-\mu_0$. -/
theorem delay_one_or_two (μ : Fin 2 → ℝ) :
    seenDifference (fun i j => ∑ d ∈ ({1, 2} : Finset ℕ),
        (1 / 2 : ℝ) * keepTable (9 / 10) d i j) μ = 18 / 25 * (μ 1 - μ 0) := by
  rw [random_delay {1, 2} (fun _ => 1 / 2) (fun d => keepTable (9 / 10) d) μ (fun _ => 1 / 2)
    (by norm_num) (fun d _ j => keepTable_column _ d j) (by norm_num) (by norm_num)]
  rw [Finset.sum_pair (by norm_num), keeping, keeping]
  ring

end MathlibExt.Probability.Decision.LateCreditTest
