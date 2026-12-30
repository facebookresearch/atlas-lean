/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.PersistentCorridor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the persistent walk on a corridor

Examples for the walk on the positions $0, \dots, L$ of a corridor that keeps its direction with
probability $p$ at the inner positions and turns at the ends, started at the number $b + 2k$ of the
position $k$ with the direction $b$ ($1$ heading right).

* For $p = 1/2$, started at $0$ heading right, the mean arrival time at $L$ is $L^2$.
* For $L = 100$, started at $0$ heading right, the mean arrival time at $L$ is $11800/19$ for
  $p = 19/20$, $200$ for $p = 99/100$, $29800$ for $p = 1/4$ and $10000$ for $p = 1/2$.
* For $p = 1$, started at a position $k < L$, the mean arrival time at $L$ is $L - k$ heading right
  and $L + k$ heading left.

The first example assumes $L \ge 1$, and the last two assume $L \ge 1$ and $k < L$; every other
hypothesis is proved.
-/

namespace MathlibExtTest.Probability.PersistentCorridor

open MeasureTheory MathlibExt.Probability.PersistentCorridor
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.FiniteMarkovChain (finiteChainKernel)

local notation "ℙ[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)

/-- For $p = 1/2$, started at $0$ heading right, the mean arrival time at $L$ is $L^2$. -/
example (L : ℕ) (hL : 1 ≤ L) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n)
      {s | (s : ℕ) / 2 = L} 0 ω)
      ∂ℙ[persistentWalk L hL (1 / 2) (by norm_num) (by norm_num),
        Fin.cast (by omega) (finProdFinEquiv ((0 : Fin (L + 1)), (1 : Fin 2)))]).toReal =
      (L : ℝ) ^ 2 := by
  rw [(lintegral_arrivalTime_zero hL (p := 1 / 2) (by norm_num) (by norm_num) 1).2]
  ring

/-- For $L = 100$, started at $0$ heading right, the mean arrival time at $L$ is $11800/19$ for
$p = 19/20$. -/
example :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * 100 + 1 + 1)) => ω n)
      {s | (s : ℕ) / 2 = 100} 0 ω)
      ∂ℙ[persistentWalk 100 (by norm_num) (19 / 20) (by norm_num) (by norm_num),
        Fin.cast (by omega) (finProdFinEquiv ((0 : Fin 101), (1 : Fin 2)))]).toReal =
      11800 / 19 := by
  rw [(lintegral_arrivalTime_zero (L := 100) (by norm_num) (p := 19 / 20) (by norm_num)
    (by norm_num) 1).2]
  norm_num

/-- For $L = 100$, started at $0$ heading right, the mean arrival time at $L$ is $200$ for
$p = 99/100$. -/
example :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * 100 + 1 + 1)) => ω n)
      {s | (s : ℕ) / 2 = 100} 0 ω)
      ∂ℙ[persistentWalk 100 (by norm_num) (99 / 100) (by norm_num) (by norm_num),
        Fin.cast (by omega) (finProdFinEquiv ((0 : Fin 101), (1 : Fin 2)))]).toReal =
      200 := by
  rw [(lintegral_arrivalTime_zero (L := 100) (by norm_num) (p := 99 / 100) (by norm_num)
    (by norm_num) 1).2]
  norm_num

/-- For $L = 100$, started at $0$ heading right, the mean arrival time at $L$ is $29800$ for
$p = 1/4$. -/
example :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * 100 + 1 + 1)) => ω n)
      {s | (s : ℕ) / 2 = 100} 0 ω)
      ∂ℙ[persistentWalk 100 (by norm_num) (1 / 4) (by norm_num) (by norm_num),
        Fin.cast (by omega) (finProdFinEquiv ((0 : Fin 101), (1 : Fin 2)))]).toReal =
      29800 := by
  rw [(lintegral_arrivalTime_zero (L := 100) (by norm_num) (p := 1 / 4) (by norm_num)
    (by norm_num) 1).2]
  norm_num

/-- For $L = 100$, started at $0$ heading right, the mean arrival time at $L$ is $10000$ for
$p = 1/2$. -/
example :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * 100 + 1 + 1)) => ω n)
      {s | (s : ℕ) / 2 = 100} 0 ω)
      ∂ℙ[persistentWalk 100 (by norm_num) (1 / 2) (by norm_num) (by norm_num),
        Fin.cast (by omega) (finProdFinEquiv ((0 : Fin 101), (1 : Fin 2)))]).toReal =
      10000 := by
  rw [(lintegral_arrivalTime_zero (L := 100) (by norm_num) (p := 1 / 2) (by norm_num)
    (by norm_num) 1).2]
  norm_num

/-- For $p = 1$, started at a position $k < L$ heading right, the mean arrival time at $L$ is
$L - k$. -/
example (L : ℕ) (hL : 1 ≤ L) (k : Fin (L + 1)) (hk : (k : ℕ) < L) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n)
      {s | (s : ℕ) / 2 = L} 0 ω)
      ∂ℙ[persistentWalk L hL 1 zero_le_one le_rfl,
        Fin.cast (by omega) (finProdFinEquiv (k, (1 : Fin 2)))]).toReal = (L : ℝ) - k := by
  rw [(lintegral_arrivalTime hL (p := 1) one_pos le_rfl k hk 1).2]
  simp

/-- For $p = 1$, started at a position $k < L$ heading left, the mean arrival time at $L$ is
$L + k$. -/
example (L : ℕ) (hL : 1 ≤ L) (k : Fin (L + 1)) (hk : (k : ℕ) < L) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n)
      {s | (s : ℕ) / 2 = L} 0 ω)
      ∂ℙ[persistentWalk L hL 1 zero_le_one le_rfl,
        Fin.cast (by omega) (finProdFinEquiv (k, (0 : Fin 2)))]).toReal = (L : ℝ) + k := by
  rw [(lintegral_arrivalTime hL (p := 1) one_pos le_rfl k hk 0).2]
  simp only [show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte]
  ring

end MathlibExtTest.Probability.PersistentCorridor
