/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ReciprocityWithErrors
public import Domains.Biology.Ecology.ReactiveDonationGame
import Mathlib.Tactic

/-! # Tests for reciprocity with errors

The examples give the long-run payoff of tit-for-tat with errors at two different rates, against
win-stay, lose-shift with errors, and in the donation game; the stationary law of two players of
win-stay, lose-shift with errors at rate $1/10$; a strategy outside the class, unconditional
defection with errors, whose stationary law against tit-for-tat with errors is not uniform; the
failure of the converse at rate $1/2$; and the cooperation rate $1/2$ of two players of tit-for-tat
with errors, from the formula of the theorem on reactive strategies. The last example assumes
$0 < \varepsilon < 1$; every other hypothesis is proved. -/

open Matrix
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted (markovMatrix IsStationary)
open Domains.Biology.Ecology.MemoryOneQuadraticRatio (longRunPayoff)
open Domains.Biology.Ecology.MemoryNAdaptiveDynamics (IsInterior)
open Domains.Biology.Ecology.AlternatingDonationGame (withErrors withErrors_mem_Ioo)
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet (markovMatrix_apply)
open Domains.Biology.Ecology.ReciprocityWithErrors
open Domains.Biology.Ecology.ReactiveDonationGame
  (tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one)

namespace DomainsTest.Biology.Ecology.ReciprocityWithErrors

-- Strategies with errors at a rate in `(0, 1)` are interior.
private lemma interior {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {p : Fin 4 → ℝ}
    (hp : ∀ i, p i = 0 ∨ p i = 1) : IsInterior (withErrors ε p) := fun i =>
  withErrors_mem_Ioo h0 h1 (fun j => by rcases hp j with h | h <;> rw [h] <;> norm_num) i

/-- Tit-for-tat with errors at rate $1/10$ against tit-for-tat with errors at rate $1/3$: the
long-run payoff of the first player is $(R + S + T + P)/4$. -/
example (R S T P : ℝ) :
    longRunPayoff R S T P (withErrors (1 / 10) ![1, 0, 1, 0]) (withErrors (1 / 3) ![1, 0, 1, 0]) =
      (R + S + T + P) / 4 := by
  refine ((titForTat_withErrors_uniform (by norm_num) (by norm_num)
    (interior (by norm_num) (by norm_num) (fun i => by fin_cases i <;> simp)) ?_ ?_).2.2
    R S T P).1
  · simp [withErrors]
  · simp [withErrors]

/-- Win-stay, lose-shift with errors at rate $1/5$ against tit-for-tat with errors at rate
$1/10$, in this order: the long-run payoff of the first player is $(R + S + T + P)/4$. -/
example (R S T P : ℝ) :
    longRunPayoff R S T P (withErrors (1 / 5) ![1, 0, 0, 1]) (withErrors (1 / 10) ![1, 0, 1, 0]) =
      (R + S + T + P) / 4 := by
  refine ((titForTat_withErrors_uniform (by norm_num) (by norm_num)
    (interior (by norm_num) (by norm_num) (fun i => by fin_cases i <;> simp)) ?_ ?_).2.2
    R S T P).2
  · simp [withErrors]
  · simp [withErrors]

/-- In the donation game with benefit $b$ and cost $c$, the first of two players of tit-for-tat
with errors at rate $1/10$ earns $(b - c)/2$ in the long run. -/
example (b c : ℝ) :
    longRunPayoff (b - c) (-c) b 0 (withErrors (1 / 10) ![1, 0, 1, 0])
      (withErrors (1 / 10) ![1, 0, 1, 0]) = (b - c) / 2 := by
  rw [((titForTat_withErrors_uniform (by norm_num) (by norm_num)
    (interior (by norm_num) (by norm_num) (fun i => by fin_cases i <;> simp))
    (by simp [withErrors]) (by simp [withErrors])).2.2 (b - c) (-c) b 0).1]
  ring

/-- Two players of win-stay, lose-shift with errors at rate $1/10$ have the stationary law
$(333/500, 9/100, 9/100, 77/500)$. -/
example : IsStationary (markovMatrix (withErrors (1 / 10) ![1, 0, 0, 1])
    (withErrors (1 / 10) ![1, 0, 0, 1])) ![333 / 500, 9 / 100, 9 / 100, 77 / 500] := by
  have h := ((winStayLoseShift_withErrors (ε := 1 / 10) (by norm_num) (by norm_num)).1 _).2 rfl
  convert h using 1
  funext i
  fin_cases i <;> norm_num

/-- Unconditional defection with errors at rate $1/10$ is outside the class: against tit-for-tat
with errors at rate $1/10$ the uniform law is not stationary. -/
example : ¬ IsStationary (markovMatrix (withErrors (1 / 10) ![1, 0, 1, 0])
    (withErrors (1 / 10) ![0, 0, 0, 0])) fun _ => 1 / 4 := by
  intro h
  have := (eq_one_of_isStationary_titForTat (by norm_num) h).1
  norm_num [withErrors] at this

/-- At rate $1/2$ the converse fails: against $(9/10, 1/2, 1/2, 1/10)$, whose first two entries
add up to $7/5$, the uniform law is stationary. -/
example : IsStationary
    (markovMatrix (withErrors (1 / 2) ![1, 0, 1, 0]) ![9 / 10, 1 / 2, 1 / 2, 1 / 10])
    (fun _ => 1 / 4) := by
  refine ⟨?_, fun _ => by norm_num, by norm_num⟩
  funext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply, withErrors] <;>
    norm_num

/-- For $0 < \varepsilon < 1$, tit-for-tat with errors at rate $\varepsilon$ is the reactive
strategy that cooperates with probability $1 - \varepsilon$ after cooperation and $\varepsilon$
after defection; for two such players the cooperation rate of the theorem on reactive strategies is
$1/2$. -/
example {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (ε + ((1 - ε) - ε) * ε) / (1 - ((1 - ε) - ε) * ((1 - ε) - ε)) = 1 / 2 := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 - ε, by constructor <;> linarith⟩
  let q : Set.Icc (0 : ℝ) 1 := ⟨ε, by constructor <;> linarith⟩
  have hlt : |(p.val - q.val) * (p.val - q.val)| < 1 := by
    rw [abs_lt]
    constructor <;> simp only [p, q] <;> nlinarith
  have h := (tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one p q p q (b := 0) (c := 0)
    hlt).2 ⟨rfl, rfl⟩
  have h' : (q.val + (p.val - q.val) * q.val) / (1 - (p.val - q.val) * (p.val - q.val)) =
      q.val / (1 - (p.val - q.val)) := h.1
  simp only [p, q] at h'
  rw [h']
  have : (1 - ((1 - ε) - ε)) = 2 * ε := by ring
  rw [this]
  field_simp

end DomainsTest.Biology.Ecology.ReciprocityWithErrors
