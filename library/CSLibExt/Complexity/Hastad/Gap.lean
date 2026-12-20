/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.CSPGame
public import CSLibExt.Complexity.Hastad.LongCodeTest
public import CSLibExt.Complexity.Hastad.ParallelRepetition
public import CSLibExt.Complexity.Hastad.Max3SATValue
public import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.Hastad.Game.Basic
import CSLibExt.Complexity.Hastad.Max3SATInstance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The MAX-3SAT gap of Håstad's reduction

For every `ε > 0` some parameters make Håstad's instance of a 3-colorable graph have optimum at
least `c_Y` times its number of clauses, and the instance of any other bitstring optimum at most
`c_N` times its number of clauses, with `c_N < (7/8 + ε) c_Y`. On these instances the MAX-3SAT
value of an assignment is its number of satisfied clauses.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Theorem 6.1 (the four-clause gadget applied to the Max-E3-Lin-2 gap of Theorem
5.4).
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open MetaMathlibExt.Complexity.KeyTheorems.Hastad
open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
open Cslib.Complexity.Karp
open Cslib.Complexity.PCPTheorem

/-- **A valid powering parameter.** Some `t` satisfies `ampMinT ≤ t` and
`2 ≤ alphabetReduceSoundLoss · (ampConst E0 · ⌊√t⌋)`, the hypotheses of
`dinurFinalCSP_properties`. -/
theorem exists_dinur_t : ∃ t : ℕ, ampMinT ≤ t ∧
    2 ≤ alphabetReduceSoundLoss * (ampConst E0 * (Nat.sqrt t : ℚ)) := by
  have hc_pos : (0 : ℚ) < alphabetReduceSoundLoss * ampConst E0 :=
    mul_pos alphabetReduceSoundLoss_pos (ampConst_pos E0)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (alphabetReduceSoundLoss * ampConst E0))
  refine ⟨max ampMinT (N ^ 2), le_max_left _ _, ?_⟩
  have hsqrt : N ≤ Nat.sqrt (max ampMinT (N ^ 2)) :=
    Nat.le_sqrt.mpr (by rw [← sq]; exact le_max_right ampMinT (N ^ 2))
  have hsqrtQ : (N : ℚ) ≤ (Nat.sqrt (max ampMinT (N ^ 2)) : ℚ) := by exact_mod_cast hsqrt
  have h2 : 2 ≤ (alphabetReduceSoundLoss * ampConst E0) * (N : ℚ) := by
    have := (div_lt_iff₀ hc_pos).mp hN
    linarith
  have h3 := mul_le_mul_of_nonneg_left hsqrtQ hc_pos.le
  linarith

/-- **The gap of Håstad's reduction.** For every rational `ε > 0` there are parameters `P` and
rationals `0 ≤ c_N < (7/8 + ε) c_Y` such that for every bitstring `x`, with `(u, φ)` the instance
`hastadInstance P x` and `y` its encoding: `φ` has a clause; the MAX-3SAT value of every
assignment on `y` is its number of satisfied clauses of `φ`; if `x` encodes a 3-colorable graph the
optimum of `y` is at least `c_Y |φ|`; otherwise it is at most `c_N |φ|`.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Theorem 6.1. -/
theorem hastad_gap (ε : ℚ) (hε : 0 < ε) :
    ∃ P : Params, ∃ cY cN : ℚ, 0 ≤ cN ∧ cN < (7 / 8 + ε) * cY ∧ ∀ x : List Bool,
      0 < (hastadInstance P x).2.length ∧
      (∀ a : List Bool, hastadVal (MetaMathlibExt.BitstringEncoding.bitEncode
          (hastadInstance P x)) a = satisfiedCount (hastadInstance P x).2 a) ∧
      (col3Dec x = true → cY * (hastadInstance P x).2.length ≤
          hastadOpt (MetaMathlibExt.BitstringEncoding.bitEncode (hastadInstance P x))) ∧
      (col3Dec x = false →
          hastadOpt (MetaMathlibExt.BitstringEncoding.bitEncode (hastadInstance P x)) ≤
            cN * (hastadInstance P x).2.length) := by
  set δ : ℚ := min ε 1 / 8 with hδ
  have hmin : 0 < min ε 1 := lt_min hε one_pos
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos hmin (by norm_num)
  have hδε : δ ≤ ε / 8 := by
    rw [hδ]
    have := min_le_left ε 1
    linarith
  have hδ1 : δ ≤ 1 / 8 := by
    rw [hδ]
    have := min_le_right ε 1
    linarith
  obtain ⟨p, q, -, -, η, hη, M, htest⟩ := hastad_test_gap (δ : ℝ) (by exact_mod_cast hδpos)
  obtain ⟨t, ht, hamp⟩ := exists_dinur_t
  have hγ : (0 : ℝ) < (dinurGap : ℝ) / 2 := by
    have := dinurGap_pos
    have : (0 : ℝ) < (dinurGap : ℝ) := by exact_mod_cast this
    linarith
  obtain ⟨k, hk⟩ := IGame.exists_pow_valueAtMost ((dinurGap : ℝ) / 2) η hγ hη
  have hεδ : ε * δ ≤ ε * (1 / 8) := mul_le_mul_of_nonneg_left hδ1 hε.le
  refine ⟨⟨t, k, max M 1, p, q⟩, 1 - δ / 4, 7 / 8 + δ / 4, by linarith, by nlinarith, ?_⟩
  intro x
  obtain ⟨hwf, hpos, -, hcomp, hsound⟩ := dinurFinalCSP_properties t x ht hamp
  generalize hC : dinurFinalCSP t x = C at hwf hpos hcomp hsound
  have hI : hastadInstance ⟨t, k, max M 1, p, q⟩ x =
      (List.replicate (numVars (((cspGame C).pow k).prod (IGame.padGame (max M 1)))) true,
        xorSysCNF (hastadSys p q (((cspGame C).pow k).prod (IGame.padGame (max M 1))))) := by
    rw [← hC]
    rfl
  rw [hI]
  have hCwf := cspGame_wellFormed C hwf
  have hM : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hY : col3Dec x = true →
      (((cspGame C).pow k).prod (IGame.padGame (max M 1))).Satisfiable := fun h =>
    IGame.prod_satisfiable _ _ (IGame.padGame_wellFormed _)
      (IGame.pow_satisfiable _ hCwf (cspGame_satisfiable C (hcomp h)) k)
      (IGame.padGame_satisfiable _ hM)
  have hN : col3Dec x = false →
      (((cspGame C).pow k).prod (IGame.padGame (max M 1))).ValueAtMost η := fun h =>
    IGame.prod_padGame_valueAtMost _ _ _
      (hk _ hCwf (cspGame_valueAtMost C dinurGap (hsound h)))
  obtain ⟨hW, hP, hB, hA⟩ := IGame.padded_pow_facts (cspGame C) hCwf
    (by rw [cspGame_edges_length]; omega) (by change 0 < 16 * 16; decide)
    (by change 0 < 16; decide) k (max M 1)
  generalize ((cspGame C).pow k).prod (IGame.padGame (max M 1)) = G at hY hN hW hP hB hA ⊢
  obtain ⟨hSpos, hvars, hcompl, hsnd⟩ :=
    htest G hW hP hB (le_trans (le_max_left M 1) hA)
  exact gap_of_xorSys (hastadSys p q G) (numVars G) δ hSpos hvars (col3Dec x = true)
    (col3Dec x = false) (fun h => hcompl (hY h)) (fun h => hsnd (hN h))

end Cslib.Complexity.Hastad
