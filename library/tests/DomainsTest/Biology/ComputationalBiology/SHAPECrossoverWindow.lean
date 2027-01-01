/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SHAPECrossoverWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Examples of SHAPE crossovers

The first distinguished structure pairs the two endpoints of a four-site strand; the second
leaves all sites unpaired. Competitors, when present, are separately labeled states.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.SHAPECrossoverWindow

open Domains.Biology.ComputationalBiology.SHAPECrossoverWindow Set

private def folded : Profile 4 := endpointProfile 4 {(0, 3)}
private def openStrand : Profile 4 := fun _ => false

private theorem counts : pairedCount folded = 2 ∧ pairedOnly folded openStrand = 2 ∧
    differences folded openStrand = 2 := by decide

private theorem discordant : 0 < differences folded openStrand := by decide

example : signal folded 0 = 0 ∧ signal folded 1 = 1 ∧ signal folded 3 = 0 := by
  norm_num [folded, signal, endpointProfile]

example : mixedData folded openStrand (1/4) 0 = 3/4 ∧
    mixedData folded openStrand (1/4) 1 = 1 := by
  norm_num [mixedData, signal, folded, openStrand, endpointProfile]

private theorem point : crossover 2 folded openStrand = 1/4 := by
  norm_num [crossover, counts.2.1, counts.2.2]

example : energy 2 (mixedData folded openStrand 0) folded -
    energy 2 (mixedData folded openStrand 0) openStrand = 2 := by
  rw [energy_sub folded openStrand 2 (p := 0) (by norm_num [mem_Icc]), counts.1, counts.2.2]
  norm_num [pairedCount, openStrand]

example : let P := prediction 2 1 folded openStrand (1/4) []
    P.1 = P.2 := by
  apply (crossover_order (C := 2) (RT := 1) (p := 1/4) folded openStrand []
    (by norm_num) (by norm_num) discordant (by norm_num [mem_Icc])).1.mpr
  exact point.symm

example : let P := prediction 2 1 folded openStrand 1 []
    P.2 < P.1 := by
  apply (crossover_order (C := 2) (RT := 1) (p := 1) folded openStrand []
    (by norm_num) (by norm_num) discordant (by norm_num [mem_Icc])).2.1.mpr
  norm_num [point]

example : crossover (1/2) folded openStrand = -(1/2) := by
  norm_num [crossover, counts.2.1, counts.2.2]

example : window 2 1 folded openStrand [] =
    Icc (max 0 (1/4 - Real.log 9 / 8)) (min 1 (1/4 + Real.log 9 / 8)) := by
  rw [window_nil (C := 2) (RT := 1) folded openStrand (by norm_num) (by norm_num) discordant, point]
  norm_num [radius, counts.2.2]

example : (1/4 : ℝ) ∉ window 2 1 folded openStrand (List.replicate 9 folded) := by
  intro hm
  let w := weight 2 1 (mixedData folded openStrand (1/4))
  have hw : w folded = w openStrand := by
    have h := energy_sub folded openStrand 2 (p := 1/4) (by norm_num [mem_Icc])
    rw [counts.1, counts.2.2] at h
    have hz : pairedCount openStrand = 0 := by decide
    rw [hz] at h
    have he : energy 2 (mixedData folded openStrand (1/4)) folded =
        energy 2 (mixedData folded openStrand (1/4)) openStrand := by linarith
    simp only [w, weight, he]
  have h := (le_min_iff.mp ((mem_window_iff _ _ _ _ _ _).mp hm).2).1
  change ((List.replicate 9 folded).map w).sum ≤ 9 * w folded - w openStrand at h
  simp only [List.replicate_succ, List.replicate_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at h
  linarith [show 0 < w folded from Real.exp_pos _]

example : window 2 (1 / Real.log 9) folded openStrand [] = Icc (1/8) (3/8) := by
  have hl : 0 < Real.log 9 := Real.log_pos (by norm_num)
  rw [window_nil (C := 2) (RT := 1 / Real.log 9) folded openStrand (by norm_num)
    (by positivity) discordant, point]
  norm_num [radius, counts.2.2, hl.ne']

example : pairMean (1/3) 1 (fun A B => if A 0 = B 0 then 0 else 1) = 4/9 := by
  norm_num [pairMean, siteMean]

-- An algebraic crossover below zero is not a physical mixture. The actual quarter is.
example : (1 / 4 : ℝ) ≤ ratioTV (1 / 2) 1 folded openStrand (1 / 4) [folded] := by
  apply (badRatio_at_middle_endpoints folded openStrand [folded]
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : 0 < (1 : ℝ)) discordant).2
  norm_num [crossover, counts.2.1, counts.2.2]

-- At equality, an additional labeled state with the same signal does not remove the bound.
example : (1 / 4 : ℝ) ≤ ratioTV 2 1 folded openStrand (1 / 4) [folded, openStrand] := by
  exact (badRatio_at_middle_endpoints folded openStrand [folded, openStrand]
    (by norm_num : 0 < (2 : ℝ)) (by norm_num : 0 < (1 : ℝ)) discordant).2 point.le

-- The other physical endpoint, with crossover strictly above one.
example : (1 / 4 : ℝ) ≤ ratioTV (1 / 2) 1 openStrand folded (3 / 4) [folded] := by
  have hd : differences openStrand folded = 2 := by decide
  have hj : pairedOnly openStrand folded = 0 := by decide
  apply (badRatio_at_middle_endpoints openStrand folded [folded]
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : 0 < (1 : ℝ))
    (by rw [hd]; decide)).1
  norm_num [crossover, hd, hj]

-- Under `pairMean (1 / 3) 2`, one discordance in each direction has probability `2 * (2/9)^2`.
example : pairMean (1 / 3) 2
    (fun A B => if differences A B = 2 ∧ pairedOnly A B = 1 then 1 else 0) = 8 / 81 := by
  rw [pairMean_discordant_counts (f := fun d j => if d = 2 ∧ j = 1 then 1 else 0)]
  norm_num [MathlibExt.Probability.countMean]

end DomainsTest.Biology.ComputationalBiology.SHAPECrossoverWindow
