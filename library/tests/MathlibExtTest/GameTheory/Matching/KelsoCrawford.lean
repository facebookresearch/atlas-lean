/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.KelsoCrawford
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Kelso–Crawford job-matching markets

* Additive gross products: hiring every worker whose salary is at most her value maximizes the
  profit and satisfies the gross-substitutes condition, for any salary grids and utilities.
* Two firms and one worker, with salaries `0` and `1`, utility equal to the salary, utility of
  unemployment `0` and gross product `1` for the worker: the allocation giving the worker to the
  first firm at salary `0` is individually rational, but the second firm blocks it by hiring her
  at salary `0`, so it is not in the strict core; at salary `1` the allocation is in the strict
  core. The firm-proposing salary-adjustment process, with the first firm chosen in the worker's
  tie and the second firm not hiring at salary `1`, stops at the first allocation.
-/

namespace MathlibExtTest.GameTheory.Matching.KelsoCrawford

open MathlibExt.GameTheory.Matching MathlibExt.GameTheory.MechanismDesign Finset

/-! ### Additive gross products -/

-- Additive gross products `y_f(A) = ∑_{w ∈ A} v f w`, with the hiring set of the workers whose
-- salary is at most their value.
private noncomputable def additive {F W : Type*} [Fintype W] (S : F → W → Finset ℝ)
    (u : W → F → ℝ → ℝ) (hu : ∀ w f, StrictMono (u w f)) (res : W → ℝ) (v : F → W → ℝ) :
    KelsoCrawfordMarket F W where
  salaries := S
  utility := u
  utility_strictMono := hu
  reservation := res
  product f A := ∑ w ∈ A, v f w
  choice f s := by classical exact univ.filter fun w => s w ≤ v f w
  choice_mem_demand f s := by
    classical
    refine (CombinatorialAuction.mem_demand_sum_iff (v f) s _).2 ⟨fun w hw => ?_, fun w hw => ?_⟩
    · exact (mem_filter.1 hw).2
    · exact le_of_not_ge fun h => hw (mem_filter.2 ⟨mem_univ w, h⟩)
  grossSubstitutes f s s' _ w hw heq := by
    classical
    exact mem_filter.2 ⟨mem_univ w, heq ▸ (mem_filter.1 hw).2⟩

-- The additive market of two workers valued `2` and `1` by a single firm hires both at salaries
-- `1`, and only the first at salaries `(1, 3/2)`.
example : (additive (fun (_ : Unit) (_ : Fin 2) => ({1} : Finset ℝ)) (fun _ _ s => s)
    (fun _ _ => strictMono_id) (fun _ => 0) (fun _ => ![2, 1])).choice () (fun _ => 1) = univ ∧
    (additive (fun (_ : Unit) (_ : Fin 2) => ({1} : Finset ℝ)) (fun _ _ s => s)
      (fun _ _ => strictMono_id) (fun _ => 0) (fun _ => ![2, 1])).choice () ![1, 3 / 2] = {0} := by
  constructor
  · ext w
    fin_cases w <;> norm_num [additive]
  · ext w
    fin_cases w <;> norm_num [additive]

/-! ### Two firms and one worker -/

-- Firms `false` and `true`, one worker; salaries `0` and `1`; utility the salary, unemployment
-- `0`; gross product `1` for the worker; each firm hires her exactly when her salary is below `1`.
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

-- The worker at firm `false` at salary `0` is an individually rational allocation.
example : twoFirms.IsIndividuallyRational (fun _ => some false) (fun _ => 0) := by
  refine ⟨fun w f hf => ?_, fun f => ?_⟩
  · cases hf
    simp [twoFirms]
  · cases f <;> simp [twoFirms, KelsoCrawfordMarket.profit, KelsoCrawfordMarket.hired]

-- Firm `true` blocks it: it hires the worker at salary `0`, she is as well off and it is better
-- off. This is where the salary-adjustment process stops if the worker keeps firm `false` in
-- her first tie and firm `true` then does not hire at salary `1`.
example : ¬ twoFirms.IsStrictCore (fun _ => some false) (fun _ => 0) := by
  rintro ⟨-, h⟩
  refine h ⟨true, {()}, fun _ => 0, ?_, ?_, ?_, Or.inr ?_⟩ <;>
    simp [twoFirms, KelsoCrawfordMarket.profit, KelsoCrawfordMarket.hired,
      KelsoCrawfordMarket.payoff]

-- At salary `1` the allocation is in the strict core.
example : twoFirms.IsStrictCore (fun _ => some false) (fun _ => 1) := by
  refine ⟨⟨fun w f hf => ?_, fun f => ?_⟩, ?_⟩
  · cases hf
    simp [twoFirms]
  · cases f <;> simp [twoFirms, KelsoCrawfordMarket.profit, KelsoCrawfordMarket.hired]
  · rintro ⟨f, A, r, hr, hw, hf, hstrict⟩
    have hprofit : twoFirms.profit (fun _ => some false) (fun _ => 1) f = 0 := by
      cases f <;> simp [twoFirms, KelsoCrawfordMarket.profit, KelsoCrawfordMarket.hired]
    rw [hprofit] at hstrict
    rcases A.eq_empty_or_nonempty with hA | ⟨w, hwA⟩
    · subst hA
      simp only [notMem_empty, false_and, exists_false, false_or] at hstrict
      simp [twoFirms] at hstrict
    · have hA : A = {()} := eq_singleton_iff_unique_mem.2 ⟨(show w = () from rfl) ▸ hwA,
        fun x _ => rfl⟩
      subst hA
      have h1 : 1 ≤ r () := by
        simpa [twoFirms, KelsoCrawfordMarket.payoff] using hw () (mem_singleton_self ())
      have h2 : r () ≤ 1 := by
        have := hr () (mem_singleton_self ())
        simp only [twoFirms, mem_insert, mem_singleton] at this
        rcases this with h | h <;> norm_num [h]
      simp only [mem_singleton] at hstrict
      simp [twoFirms, KelsoCrawfordMarket.payoff] at hstrict
      rcases hstrict with ⟨w', hw'⟩ | h
      · have : r w' = r () := rfl
        linarith
      · linarith

end MathlibExtTest.GameTheory.Matching.KelsoCrawford
