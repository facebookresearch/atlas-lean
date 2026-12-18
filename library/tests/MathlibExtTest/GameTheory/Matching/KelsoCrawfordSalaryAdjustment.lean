/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.KelsoCrawfordSalaryAdjustment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Kelso–Crawford salary-adjustment process

Two firms, `false` and `true`, and one worker; salaries `0` and `1` at both firms; utility equal to
the salary and utility of unemployment `0`; gross product `1` for the worker; each firm hires her
exactly when her salary is below `1`. In the first round both firms offer salary `0`, the worker
holds the offer of `false`, and `true` moves to salary `1`, where it does not hire. The process
then stops, with the worker at `false` at salary `0`: by `salaryAdjustment_isCore` this allocation
is in the core, but `true` and the worker improve upon it (the worker as well off at salary `0`,
the firm better off), so it is not in the strict core.
-/

namespace MathlibExtTest.GameTheory.Matching.KelsoCrawfordSalaryAdjustment

open MathlibExt.GameTheory.Matching MathlibExt.GameTheory.MechanismDesign Finset

-- The market of the module docstring.
private noncomputable def twoFirms : KelsoCrawfordMarket Bool Unit where
  salaries _ _ := {0, 1}
  utility _ _ s := s
  utility_strictMono _ _ := strictMono_id
  reservation _ := 0
  product _ A := ∑ _w ∈ A, (1 : ℝ)
  choice _ s := if s () < 1 then {()} else ∅
  choice_mem_demand f s := by
    refine (CombinatorialAuction.mem_demand_sum_iff (fun _ => 1) s _).2 ?_
    split_ifs with h
    · exact ⟨fun w _ => (show w = () from rfl) ▸ h.le, fun w hw => absurd (mem_singleton.2 rfl) hw⟩
    · exact ⟨fun w hw => absurd hw (notMem_empty w), fun w _ => le_of_not_gt h⟩
  grossSubstitutes f s s' _ w hw heq := by
    have hs : s () < 1 := by
      by_contra h
      simp [h] at hw
    have hs' : s' () < 1 := by
      have : s () = s' () := heq
      linarith
    simp [hs']

private theorem card_salaries (f : Bool) (w : Unit) : (twoFirms.salaries f w).card = 2 :=
  card_pair (by norm_num)

private theorem choice_eq (f : Bool) (s : Unit → ℝ) :
    twoFirms.choice f s = if s () < 1 then {()} else ∅ := rfl

private theorem utility_eq (w : Unit) (f : Bool) (x : ℝ) : twoFirms.utility w f x = x := rfl

private theorem reservation_eq (w : Unit) : twoFirms.reservation w = 0 := rfl

-- The two salary levels of either firm are `0` and `1`.
private theorem levels (f : Bool) :
    twoFirms.levelSalary f () 0 = 0 ∧ twoFirms.levelSalary f () 1 = 1 := by
  have h0 : 0 < (twoFirms.salaries f ()).card := by rw [card_salaries]; norm_num
  have h1 : 1 < (twoFirms.salaries f ()).card := by rw [card_salaries]; norm_num
  have m0 := twoFirms.levelSalary_mem h0
  have m1 := twoFirms.levelSalary_mem h1
  have hlt : twoFirms.levelSalary f () 0 < twoFirms.levelSalary f () 1 := by
    rw [twoFirms.levelSalary_of_lt h0, twoFirms.levelSalary_of_lt h1]
    exact ((twoFirms.salaries f ()).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 one_pos)
  have hS : twoFirms.salaries f () = {0, 1} := rfl
  rw [hS, mem_insert, mem_singleton] at m0 m1
  rcases m0 with h | h <;> rcases m1 with h' | h' <;> rw [h, h'] at hlt ⊢ <;>
    first | exact ⟨rfl, rfl⟩ | norm_num at hlt

private theorem level_zero (f : Bool) : twoFirms.levelSalary f () 0 = 0 := (levels f).1

private theorem level_one (f : Bool) : twoFirms.levelSalary f () 1 = 1 := (levels f).2

-- The state after the first round: `true` at level `1`, `false` at level `0`.
private def p₁ : Bool → Unit → ℕ := fun f _ => if f then 1 else 0

private theorem mem_offerers_iff (p : Bool → Unit → ℕ) (f : Bool) :
    f ∈ twoFirms.offerers p () ↔ twoFirms.levelSalary f () (p f ()) < 1 := by
  unfold KelsoCrawfordMarket.offerers
  rw [Finset.mem_filter]
  simp only [mem_univ, true_and, KelsoCrawfordMarket.salaryVector, choice_eq]
  split_ifs with h <;> simp [h]

private theorem offerers_zero (w : Unit) : twoFirms.offerers 0 w = univ := by
  cases w
  ext f
  rw [mem_offerers_iff]
  simp [level_zero]

private theorem offerers_p₁ (w : Unit) : twoFirms.offerers p₁ w = {false} := by
  cases w
  ext f
  rw [mem_offerers_iff]
  cases f <;> simp [p₁, level_zero, level_one]

private theorem acceptable_eq (p : Bool → Unit → ℕ) :
    twoFirms.acceptable p () = twoFirms.offerers p () := by
  refine filter_true_of_mem fun f _ => ?_
  have hmem : twoFirms.levelSalary f () (p f ()) ∈ twoFirms.salaries f () ∨
      twoFirms.levelSalary f () (p f ()) = twoFirms.topSalary f := by
    by_cases hk : p f () < (twoFirms.salaries f ()).card
    · exact Or.inl (twoFirms.levelSalary_mem hk)
    · exact Or.inr (twoFirms.levelSalary_of_le (not_lt.1 hk))
  change twoFirms.reservation () ≤ twoFirms.utility () f (twoFirms.levelSalary f () (p f ()))
  rw [reservation_eq, utility_eq]
  rcases hmem with h | h
  · have hS : twoFirms.salaries f () = {0, 1} := rfl
    rw [hS, mem_insert, mem_singleton] at h
    rcases h with h | h
    · rw [h]
    · rw [h]
      norm_num
  · rw [h]
    have := twoFirms.productBound_nonneg f
    have : 0 ≤ ∑ w, ∑ x ∈ twoFirms.salaries f w, |x| :=
      sum_nonneg fun w _ => sum_nonneg fun x _ => abs_nonneg x
    unfold KelsoCrawfordMarket.topSalary
    linarith

-- Holding the offer of `false` is valid in the first round.
private theorem isHold_zero : twoFirms.IsHold 0 fun _ => some false := by
  intro w
  cases w
  refine Or.inr ⟨false, rfl, ?_, fun g _ => ?_⟩
  · rw [acceptable_eq, offerers_zero]
    exact mem_univ _
  · simp [utility_eq, KelsoCrawfordMarket.salaryVector, level_zero]

private theorem next_zero : twoFirms.next 0 (fun _ => some false) = p₁ := by
  funext f w
  cases f <;> simp [KelsoCrawfordMarket.next, offerers_zero, p₁]

private theorem stopped_p₁ : twoFirms.IsStopped p₁ := by
  intro w
  rw [acceptable_eq, offerers_p₁]
  exact ⟨rfl, by simp⟩

private theorem reachable_p₁ : twoFirms.Reachable 1 p₁ := by
  refine KelsoCrawfordMarket.Reachable.step KelsoCrawfordMarket.Reachable.zero
    ⟨fun h => ?_, _, isHold_zero, next_zero.symm⟩
  have := (h ()).2
  rw [offerers_zero] at this
  simp at this

-- The process stops with the worker at `false` at salary `0`.
private theorem stopped_allocation :
    twoFirms.stoppedAssignment p₁ () = some false ∧ twoFirms.stoppedSalaries p₁ () = 0 := by
  have hf : false ∈ twoFirms.offerers p₁ () := by rw [offerers_p₁]; exact mem_singleton_self _
  refine ⟨(twoFirms.stoppedAssignment_eq_some_iff stopped_p₁).2 hf, ?_⟩
  rw [twoFirms.stoppedSalaries_eq stopped_p₁ hf]
  simp [KelsoCrawfordMarket.salaryVector, p₁, (levels false).1]

-- That allocation is in the core, by the theorem.
example : twoFirms.IsCore (fun _ => some false) (fun _ => 0) := by
  have h := (twoFirms.salaryAdjustment_isCore).2.2.2.2 1 p₁ reachable_p₁ stopped_p₁
  have ha : twoFirms.stoppedAssignment p₁ = fun _ => some false := funext fun _ =>
    stopped_allocation.1
  have hs : twoFirms.stoppedSalaries p₁ = fun _ => 0 := funext fun _ => stopped_allocation.2
  rwa [ha, hs] at h

-- It is not in the strict core: `true` hires the worker at salary `0`.
example : ¬ twoFirms.IsStrictCore (fun _ => some false) (fun _ => 0) := by
  rintro ⟨-, h⟩
  refine h ⟨true, {()}, fun _ => 0, ?_, ?_, ?_, Or.inr ?_⟩ <;>
    simp [twoFirms, KelsoCrawfordMarket.profit, KelsoCrawfordMarket.hired,
      KelsoCrawfordMarket.payoff]

-- The process stops within `∑_{f, w} |S(f, w)| = 4` rounds.
example (n : ℕ) (p : Bool → Unit → ℕ) (h : twoFirms.Reachable n p) : n ≤ 4 := by
  have := (twoFirms.salaryAdjustment_isCore).2.1 n p h
  simpa [card_salaries] using this

end MathlibExtTest.GameTheory.Matching.KelsoCrawfordSalaryAdjustment
