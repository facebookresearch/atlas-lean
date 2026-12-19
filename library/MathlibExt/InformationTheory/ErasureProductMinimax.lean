/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace InformationTheory

open Finset ENNReal
open scoped ENNReal

/-- **Two independent erasure experiments have strictly subadditive minimax guessing risk.**
An unknown natural number is revealed with probability one half and otherwise erased. A
guess loses one if it falls below the unknown value and loses zero otherwise. Allow arbitrary
randomized decisions with no upper bound on the numbers. The single-experiment minimax risk
is one half. With two independently erased observations and the sum of the two losses, the
minimax risk is at most three quarters: the two copies together cost strictly less than twice
the one-copy risk.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.5, Remark 28.6, pp. 569–570. The erasure is separately tagged and
natural numbers are indexed from zero.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erasure_product_minimax :
    let low := fun (d : PMF ℕ) (t : ℕ) => ∑ j ∈ range t, d j
    let one := fun (d : Option ℕ → PMF ℕ) t => (low (d none) t + low (d (some t)) t) / 2
    let cost := fun (d : PMF (ℕ × ℕ)) (s t : ℕ) => low (d.map Prod.fst) s + low (d.map Prod.snd) t
    let two := fun (D : Option ℕ → Option ℕ → PMF (ℕ × ℕ)) s t =>
      (cost (D none none) s t + cost (D (some s) none) s t + cost (D none (some t)) s t +
        cost (D (some s) (some t)) s t) / 4
    (⨅ d, ⨆ t, one d t) = 1 / 2 ∧ (⨅ D, ⨆ s, ⨆ t, two D s t) ≤ 3 / 4 := by
  intro low one cost two
  have lim d : (⨆ t, low d t) = 1 := by
    change (⨆ t, ∑ j ∈ range t, d j) = 1; rw [← ENNReal.tsum_eq_iSup_nat,d.tsum_coe]
  have pure (k t : ℕ) : low (PMF.pure k) t = if k<t then 1 else 0 := by
    simp [low,PMF.pure_apply,eq_comm]
  have lb (d : Option ℕ → PMF ℕ) : 1/2 ≤ ⨆ t, one d t := by
    calc
      _ = (⨆ t, low (d none) t) * (2:ℝ≥0∞)⁻¹ := by rw [lim]; simp
      _ = ⨆ t, low (d none) t / 2 := by rw [ENNReal.iSup_mul]; rfl
      _ ≤ _ := iSup_mono fun t => by dsimp [one]; gcongr; exact le_add_right le_rfl
  constructor
  · refine le_antisymm ((iInf_le _ (fun x => PMF.pure (x.getD 0))).trans (iSup_le ?_)) (le_iInf lb)
    intro t; dsimp only [one]
    simp only [pure,Option.getD_none,Option.getD_some,lt_irrefl,ite_false,add_zero]
    split <;> norm_num
  · let guess := fun (s t : Option ℕ) => max (s.getD 0) (t.getD 0)
    let D := fun s t => PMF.pure (guess s t,guess s t)
    refine (iInf_le _ D).trans (iSup_le fun s => iSup_le fun t => ?_)
    have loss a b : cost (D a b) s t =
        (if guess a b<s then 1 else 0)+(if guess a b<t then 1 else 0) := by
      simp [cost,D,PMF.pure_map,pure]
    dsimp only [two]; simp_rw [loss]
    simp only [guess,Option.getD_some,Option.getD_none,max_self,Nat.max_zero,Nat.zero_max,
      not_lt_of_ge (le_max_left s t),not_lt_of_ge (le_max_right s t),lt_irrefl,ite_false,
      zero_add,add_zero]
    apply ENNReal.div_le_div_right
    split_ifs <;> norm_num; omega


end InformationTheory
