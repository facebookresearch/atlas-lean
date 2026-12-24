/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CouponBalancing
import Mathlib.Tactic

/-!
# Null draws, a nontrivial floor and opposed preferences

The three ordinary types share mass $3/4$. The peak in the slowest law below is placed on
the second label, not the most likely label in the original law. Opposed deterministic rows
illustrate why balancing different draw laws requires a common ordering of the pair.
-/

namespace MathlibExtTest.CouponBalancing

open ProbabilityTheory.CouponCollector Finset

private noncomputable def mid : Fin 3 → ℝ := ![3 / 8, 1 / 4, 1 / 8]
private noncomputable def peak : Fin 3 → ℝ := ![1 / 8, 1 / 2, 1 / 8]

private lemma bounds (c t : ℕ) :
    iidDiscovery (1 / 4) peak c t ≤ iidDiscovery (1 / 4) mid c t ∧
      iidDiscovery (1 / 4) mid c t ≤ iidDiscovery (1 / 4) (fun _ : Fin 3 ↦ 1 / 4) c t := by
  have floor := iidDiscovery_floor_le (1 / 4) (by norm_num) mid (1 / 8) (by norm_num)
    (by intro i; fin_cases i <;> norm_num [mid]) 1 c t
  have eq : (fun i ↦ if i = (1 : Fin 3) then 1 / 8 + ∑ j, (mid j - 1 / 8) else 1 / 8) = peak := by
    funext i; fin_cases i <;> norm_num [peak, mid, Fin.sum_univ_succ]
  rw [eq] at floor
  exact ⟨floor, iidDiscovery_le_equal _ (by norm_num) mid
    (by intro i; fin_cases i <;> norm_num [mid]) _ (by norm_num [mid, Fin.sum_univ_succ]) c t⟩

example : iidDiscovery (1 / 4) peak 2 2 = 9 / 32 ∧ iidDiscovery (1 / 4) mid 2 2 = 11 / 32 ∧
    iidDiscovery (1 / 4) (fun _ : Fin 3 ↦ 1 / 4) 2 2 = 3 / 8 := by
  have two (p : Fin 3 → ℝ) : iidDiscovery (1 / 4) p 2 2 = ∑ i, p i * ((∑ j, p j) - p i) :=
    discoveryCDF_two_draws (Option.elim' (1 / 4) p) (Option.elim' (1 / 4) p)
  norm_num [two, peak, mid, Fin.sum_univ_succ]

example : iidDiscovery (1 / 4) (fun _ : Fin 3 ↦ 1 / 4) 2 2 - iidDiscovery (1 / 4) mid 2 2 =
    1 / 32 := by
  have h := (iidDiscovery_two_gap (1 / 4) mid (1 / 4) (by norm_num [mid, Fin.sum_univ_succ])).1
  rw [h]; norm_num [mid, Fin.sum_univ_succ]

-- Smoothing both rows in opposite directions can destroy a certain two-type discovery.
example : ∃ p q r : Option Bool → ℝ,
    discoveryCDF [p, q] 2 = 1 ∧ discoveryCDF [r, r] 2 = 1 / 2 ∧
      ∀ o, r o = (p o + q o) / 2 := by
  let p := Option.elim' 0 (fun b : Bool ↦ if b then (1 : ℝ) else 0)
  let q := Option.elim' 0 (fun b : Bool ↦ if b then (0 : ℝ) else 1)
  let r := Option.elim' 0 (fun _ : Bool ↦ (1 : ℝ) / 2)
  refine ⟨p, q, r, ?_, ?_, ?_⟩
  · norm_num [discoveryCDF_two_draws, p, q, Fintype.sum_bool]
  · norm_num [discoveryCDF_two_draws, r, Fintype.sum_bool]
  · rintro (_ | b); · norm_num [p, q, r]
    cases b <;> norm_num [p, q, r]

end MathlibExtTest.CouponBalancing
