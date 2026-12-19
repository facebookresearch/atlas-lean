/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MemoryOnePartnerStrategies
import Mathlib.Tactic.NormNum

/-!
# Tests for memory-one partner strategies

With Axelrod's payoffs `T = 5`, `R = 3`, `P = 1`, `S = 0` the thresholds are
`(T - R) / (T - P) = 1/2`, `(T - R) / (R - S) = 2/3`, `(T - R) / (R - P) = 1` and
`(T - R) / (T - S) = 2/5`. So at `δ = 2/3` Grim is a partner strategy and Tit-for-Tat, at the
boundary, is not; at `δ = 3/4` Tit-for-Tat is one; win-stay lose-shift never is; and AllC, though
nice, is not.

## References

* C. Hilbe, A. Traulsen and K. Sigmund, "Partners or rivals? Strategies for the iterated
  prisoner's dilemma", Games and Economic Behavior 92 (2015), 41–52, Proposition 1, Corollary 1
  and Fig. 2.
-/

open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.MemoryOnePartnerStrategies
open Matrix

namespace DomainsTest.Biology.Ecology.MemoryOnePartnerStrategies

private theorem grim_isPartner_two_thirds :
    IsPartner 3 0 5 1 (2 / 3) (memoryOne ![1, 0, 0, 0] 1) :=
  (isPartner_grim_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by norm_num)

private theorem grim_not_isPartner_half :
    ¬ IsPartner 3 0 5 1 (1 / 2) (memoryOne ![1, 0, 0, 0] 1) := by
  rw [isPartner_grim_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

private theorem titForTat_not_isPartner_two_thirds :
    ¬ IsPartner 3 0 5 1 (2 / 3) (memoryOne ![1, 0, 1, 0] 1) := by
  rw [isPartner_titForTat_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

private theorem titForTat_isPartner_three_quarters :
    IsPartner 3 0 5 1 (3 / 4) (memoryOne ![1, 0, 1, 0] 1) :=
  (isPartner_titForTat_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by norm_num)

private theorem winStayLoseShift_not_isPartner {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ¬ IsPartner 3 0 5 1 δ (memoryOne ![1, 0, 0, 1] 1) := by
  rw [isPartner_winStayLoseShift_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ₀
    hδ₁]
  intro h
  have := h.1
  norm_num at this
  linarith

/- AllC is nice but not a partner strategy: `B₁ = T - R > 0`. -/
private theorem allC_not_isPartner :
    ¬ IsPartner 3 0 5 1 (2 / 3) (memoryOne ![1, 1, 1, 1] 1) := by
  have hnice : IsNice (memoryOne ![1, 1, 1, 1] 1) := (isNice_memoryOne_iff _ _).2 ⟨rfl, rfl⟩
  have h := (isPartner_tfae (R := 3) (S := 0) (T := 5) (P := 1) (δ := 2 / 3) _ _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnice).out 1 3
  rw [h]
  norm_num

/- Against Grim at `δ = 2/3`, AllD earns at most `R`, and so does every best reply, which gives
both players exactly `R`. -/
private theorem allD_against_grim :
    discountedDist (memoryOne ![1, 0, 0, 0] 1) (memoryOne ![0, 0, 0, 0] 0) (2 / 3) ⬝ᵥ
      payoffY 3 0 5 1 ≤ 3 :=
  payoffY_le_of_isPartner (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    grim_isPartner_two_thirds _

/- At `δ = 2/3` a memory-one partner strategy exists. -/
private theorem exists_partner_two_thirds :
    ∃ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1),
      IsPartner 3 0 5 1 (2 / 3) (memoryOne p p₀ hp hp₀) :=
  (exists_isPartner_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 grim_isPartner_two_thirds

end DomainsTest.Biology.Ecology.MemoryOnePartnerStrategies
