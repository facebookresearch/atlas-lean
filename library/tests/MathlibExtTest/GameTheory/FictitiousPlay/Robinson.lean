/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FictitiousPlay.Robinson
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for Robinson's theorem

* API checks: with equal initial extrema, any play following the simultaneous update in a
  finite matrix game has the stated limits.
* Exercise: the constant game with unequal initial column offsets and a closed bracket. Both
  normalized extrema converge to the value `1`, while the last played row alternates forever
  (ties are broken differently at even and odd times), so the actions do not converge.
* Diagnostics: a second play has a nonzero initial gap. It satisfies the update rule but not
  Definition 1 of Robinson. The corollary for arbitrary initial scores still applies.
* Rock-paper-scissors: check a two-update prefix coordinate by coordinate and identify the
  limiting normalized scores using the independently proved value of the game.
-/

namespace MathlibExtTest.GameTheory.FictitiousPlay.Robinson

open MathlibExt.GameTheory.FictitiousPlay Filter Topology Finset Matrix Convexity
open MathlibExt.GameTheory.ZeroSumLP (matrixGameValue)

/-! ## API checks -/

example {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {U : ℕ → Fin n → ℝ} {V : ℕ → Fin m → ℝ}
    {r : ℕ → Fin m} {c : ℕ → Fin n} (h : IsRobinsonPlay A U V r c)
    (h0 : U 0 (c 0) = V 0 (r 0)) :
    Tendsto (fun t : ℕ => (V t (r t) - U t (c t)) / t) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ => U t (c t) / t) atTop (𝓝 (matrixGameValue A)) ∧
      Tendsto (fun t : ℕ => V t (r t) / t) atTop (𝓝 (matrixGameValue A)) :=
  ⟨h.tendsto_gap_div h0, h.tendsto_min_div h0, h.tendsto_max_div h0⟩

/-- The value used is that of the game, also equal to the minimax value. -/
example {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixGameValue A =
      ⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q.weights) :=
  matrixGame_minimax hm hn A

/-- Lemma 4 is uniform in the initial scores and the matrix (given a size and an entry bound). -/
example (a ε : ℝ) (hε : 0 < ε) : ∃ T : ℕ, ∀ (α β : Type) [Fintype α] [Fintype β],
    Fintype.card α + Fintype.card β ≤ 5 → ∀ (A : Matrix α β ℝ), (∀ i j, |A i j| ≤ a) →
    ∀ (U : ℕ → β → ℝ) (V : ℕ → α → ℝ) (r : ℕ → α) (c : ℕ → β) (H : ℕ),
      IsRobinsonPlayUpTo A U V r c H → V 0 (r 0) ≤ U 0 (c 0) →
      ∀ t, T ≤ t → t ≤ H → V t (r t) - U t (c t) ≤ ε * t :=
  exists_gap_le_uniform a 5 hε

/-! ## Exercise: a constant game -/

/-- The constant `2 × 2` game with every payoff equal to `1`. -/
def A₁ : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1

/-- Column scores with unequal initial offsets `0` and `5`. -/
noncomputable def U₁ (t : ℕ) : Fin 2 → ℝ := ![(t : ℝ), 5 + t]

/-- Row scores: always tied. -/
noncomputable def V₁ (t : ℕ) : Fin 2 → ℝ := fun _ => (t : ℝ)

/-- Ties among the rows are broken by parity of the time. -/
def r₁ (t : ℕ) : Fin 2 := if Even t then 0 else 1

/-- The column `0` is always the strict minimizer. -/
def c₁ (_ : ℕ) : Fin 2 := 0

theorem isRobinsonPlay₁ : IsRobinsonPlay A₁ U₁ V₁ r₁ c₁ where
  row_best t i := le_rfl
  col_best t j := by fin_cases j <;> simp [U₁, c₁]
  U_succ t j := by fin_cases j <;> simp [U₁, A₁]; ring
  V_succ t i := by simp [V₁, A₁]

/-- The initial bracket is closed: `min U 0 = 0 = max V 0`, although `U 0 = (0, 5)`. -/
theorem bracket₁ : U₁ 0 (c₁ 0) = V₁ 0 (r₁ 0) := by simp [U₁, V₁, c₁]

theorem payoff₁ (p q : StdSimplex ℝ (Fin 2)) : p.weights ⬝ᵥ (A₁ *ᵥ q.weights) = 1 := by
  have hp := p.total_of_fintype
  have hq := q.total_of_fintype
  simp only [dotProduct, mulVec, A₁, one_mul, Fin.sum_univ_two] at hp hq ⊢
  rw [hq, mul_one, mul_one, hp]

theorem value₁ : matrixGameValue A₁ = 1 := by
  have : Nonempty (StdSimplex ℝ (Fin 2)) := ⟨StdSimplex.single 0⟩
  simp only [matrixGameValue, payoff₁, ciInf_const, ciSup_const]

/-- Robinson's theorem in the exercise: `min U t / t → 1` and `max V t / t → 1`. -/
example :
    Tendsto (fun t : ℕ => univ.inf' ⟨c₁ 0, mem_univ _⟩ (U₁ t) / t) atTop (𝓝 1) ∧
      Tendsto (fun t : ℕ => univ.sup' ⟨r₁ 0, mem_univ _⟩ (V₁ t) / t) atTop (𝓝 1) := by
  have h0 : univ.inf' ⟨c₁ 0, mem_univ _⟩ (U₁ 0) = univ.sup' ⟨r₁ 0, mem_univ _⟩ (V₁ 0) := by
    rw [isRobinsonPlay₁.inf'_eq, isRobinsonPlay₁.sup'_eq]
    exact bracket₁
  simpa [value₁] using isRobinsonPlay₁.robinson h0

/-- The last played row does not converge. -/
theorem not_eventually_const_r₁ : ¬ ∃ i : Fin 2, ∀ᶠ t in atTop, r₁ t = i := by
  rintro ⟨i, hi⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hi
  have h₀ := hN (2 * N) (by omega)
  have h₁ := hN (2 * N + 1) (by omega)
  simp only [r₁, even_two_mul, ite_true] at h₀
  have hodd : ¬ Even (2 * N + 1) := by simp
  simp only [r₁, hodd, ite_false] at h₁
  rw [← h₀] at h₁
  exact absurd h₁ (by decide)

/-! ## Diagnostic: arbitrary initial scores -/

/-- The same constant game with row scores started at an open bracket `max V 0 = 7 > 0`. -/
noncomputable def V₂ (t : ℕ) : Fin 2 → ℝ := fun _ => 7 + t

theorem isRobinsonPlay₂ : IsRobinsonPlay A₁ U₁ V₂ r₁ c₁ where
  row_best t i := le_rfl
  col_best := isRobinsonPlay₁.col_best
  U_succ := isRobinsonPlay₁.U_succ
  V_succ t i := by simp [V₂, A₁]; ring

theorem bracket₂_open : U₁ 0 (c₁ 0) ≠ V₂ 0 (r₁ 0) := by norm_num [U₁, V₂, c₁]

/-- The faithful statement does not apply, but the corollary for arbitrary initial scores does. -/
example : Tendsto (fun t : ℕ => univ.sup' ⟨r₁ 0, mem_univ _⟩ (V₂ t) / t) atTop (𝓝 1) := by
  simpa [value₁] using isRobinsonPlay₂.robinson_of_any.2

/-! ## Rock-paper-scissors: update both scores from the same round -/

open MathlibExt.GameTheory.ZeroSumLP (rockPaperScissors matrixGameValue_rockPaperScissors)

/-- Column scores after the successive row choices rock, rock. -/
private def rpsU : ℕ → Fin 3 → ℝ
  | 0 => 0
  | 1 => ![0, -1, 1]
  | _ => ![0, -2, 2]

/-- Row scores after the successive column choices scissors, paper. -/
private def rpsV : ℕ → Fin 3 → ℝ
  | 0 => 0
  | 1 => ![1, -1, 0]
  | _ => ![0, -1, 1]

private def rpsRow : ℕ → Fin 3
  | 0 | 1 => 0
  | _ => 2

private def rpsCol : ℕ → Fin 3
  | 0 => 2
  | _ => 1

/-- From zero scores, choose (rock, scissors) in the initial tie. At times 1 and 2 the
best-response pairs are (rock, paper) and (scissors, paper), respectively. -/
example : IsRobinsonPlayUpTo rockPaperScissors rpsU rpsV rpsRow rpsCol 2 where
  row_best t ht i := by
    have h : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases h with rfl | rfl | rfl <;> fin_cases i <;> norm_num [rpsV, rpsRow]
  col_best t ht j := by
    have h : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases h with rfl | rfl | rfl <;> fin_cases j <;> norm_num [rpsU, rpsCol]
  U_succ t ht j := by
    have h : t = 0 ∨ t = 1 := by omega
    rcases h with rfl | rfl <;> fin_cases j <;> norm_num [rpsU, rpsRow, rockPaperScissors]
  V_succ t ht i := by
    have h : t = 0 ∨ t = 1 := by omega
    rcases h with rfl | rfl <;> fin_cases i <;> norm_num [rpsV, rpsCol, rockPaperScissors]

/-- After these two rounds, the normalized lower and upper estimates are `-1` and `1/2`;
neither equals the game value yet. -/
example : rpsU 2 (rpsCol 2) / 2 = -1 ∧ rpsV 2 (rpsRow 2) / 2 = 1 / 2 := by
  norm_num [rpsU, rpsV, rpsRow, rpsCol]

/-- In any infinite rock-paper-scissors play with equal initial extrema, both normalized
scores tend to the independently computed game value zero. -/
example {U V : ℕ → Fin 3 → ℝ} {r c : ℕ → Fin 3}
    (h : IsRobinsonPlay rockPaperScissors U V r c) (h0 : U 0 (c 0) = V 0 (r 0)) :
    Tendsto (fun t : ℕ => U t (c t) / t) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ => V t (r t) / t) atTop (𝓝 0) := by
  simpa only [matrixGameValue_rockPaperScissors] using
    And.intro (h.tendsto_min_div h0) (h.tendsto_max_div h0)

end MathlibExtTest.GameTheory.FictitiousPlay.Robinson
