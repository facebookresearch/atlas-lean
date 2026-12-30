/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Incidence in the weighted plane of order eleven

Parallel lines meet at their direction point. For two marks on the same line,
the first marked point itself gives a crossing.
-/

namespace MathlibExt.Combinatorics.ErdosLovaszCoverFamily

open Finset

private theorem card_fiber (m : Dir) (b : ZMod 11) : #{x | intercept m x = b} = 11 := by
  refine Eq.trans ?_ (show #(univ : Finset (ZMod 11)) = 11 by rw [card_univ, ZMod.card])
  cases m with
  | none =>
    refine card_bij' (fun x _ ↦ x.2) (fun t _ ↦ (b, t)) (by simp)
      (fun t _ ↦ mem_filter.mpr ⟨mem_univ _, rfl⟩) ?_ (by simp)
    exact fun x hx ↦ Prod.ext (mem_filter.mp hx).2.symm rfl
  | some a =>
    refine card_bij' (fun x _ ↦ x.1) (fun t _ ↦ (t, b + a * t)) (by simp)
      (fun t _ ↦ mem_filter.mpr ⟨mem_univ _, add_sub_cancel_right _ _⟩) ?_ (by simp)
    exact fun x hx ↦ Prod.ext rfl (sub_eq_iff_eq_add.mp (mem_filter.mp hx).2).symm

/-- Each enlarged line has twelve points. -/
public theorem card_line (l : Line) : (line l).card = 12 := by
  simp [line, card_fiber]

/-- Each enlarged line weighs `11 * P + Q` for affine weight `P` and direction weight `Q`. -/
public theorem sum_weight_line (P Q : ℕ) (l : Line) : ∑ v ∈ line l, weight P Q v = 11 * P + Q := by
  simp [line, sum_disjSum, weight, card_fiber]

/-- Two lines with incident marks have a common point at which their blocks cross. -/
public theorem common_crossing (k l : Mark) (hk : Sum.inl k.2 ∈ line k.1)
    (hl : Sum.inl l.2 ∈ line l.1) : ∃ v ∈ line k.1, v ∈ line l.1 ∧ crossing k l v := by
  obtain ⟨⟨m, b⟩, x⟩ := k
  obtain ⟨⟨n, c⟩, y⟩ := l
  by_cases h : m = n
  · subst n
    simp only [line, inl_mem_disjSum, mem_filter, mem_univ, true_and] at hk hl
    subst b c
    by_cases e : intercept m x = intercept m y
    · exact ⟨.inl x, by simp [line], by simp [line, e], .inl rfl⟩
    · exact ⟨.inr m, by simp [line], by simp [line], .inr (.inr e)⟩
  suffices ∃ z, intercept m z = b ∧ intercept n z = c by
    obtain ⟨z, hb, hc⟩ := this
    exact ⟨.inl z, by simp [line, hb], by simp [line, hc], .inr (.inr h)⟩
  cases m <;> cases n
  · exact (h rfl).elim
  · rename_i a
    exact ⟨(b, c + a * b), rfl, by simp [intercept]⟩
  · rename_i a
    exact ⟨(c, b + a * c), by simp [intercept], rfl⟩
  · rename_i a a'
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let t := (b - c) / (a' - a)
    have ht : (a' - a) * t = b - c := mul_div_cancel₀ _
      (sub_ne_zero.mpr fun e ↦ h (congrArg some e.symm))
    refine ⟨(t, b + a * t), by simp [intercept], ?_⟩
    change b + a * t - a' * t = c
    linear_combination -ht

end MathlibExt.Combinatorics.ErdosLovaszCoverFamily
