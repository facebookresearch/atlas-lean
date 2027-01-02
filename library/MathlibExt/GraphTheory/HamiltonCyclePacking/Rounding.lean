/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import MathlibExt.Combinatorics.Graph.HoffmanCirculation
import Mathlib.Tactic

/-!
# Rounding a fractional assignment with nested upper bounds
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.Graph.ArcNetwork

/-- A nonnegative fractional colour assignment with unit row sums, class weights at most one and
integral colour bounds admits a supported assignment respecting those bounds with at most one item
per colour and label. -/
theorem exists_rounding {X C Λ : Type*} [Fintype X] [Fintype C] [Finite Λ]
    [DecidableEq C] [DecidableEq Λ] (w : X → C → ℝ) (hw : ∀ x c, 0 ≤ w x c)
    (h1 : ∀ x, ∑ c, w x c = 1) (lab : C → X → Λ)
    (hlab : ∀ c l, ∑ x with lab c x = l, w x c ≤ 1) (lo hi : C → ℤ)
    (hlo : ∀ c, (lo c : ℝ) ≤ ∑ x, w x c) (hhi : ∀ c, ∑ x, w x c ≤ hi c) :
    ∃ f : X → C, (∀ x, 0 < w x (f x)) ∧ (∀ c l, #{x | f x = c ∧ lab c x = l} ≤ 1) ∧
      ∀ c, lo c ≤ #{x | f x = c} ∧ (#{x | f x = c} : ℤ) ≤ hi c := by
  classical
  let := Fintype.ofFinite Λ
  -- arcs: root → colour, colour → class, class → item
  let tail : C ⊕ (C × Λ) ⊕ (X × C) → Option (C ⊕ (C × Λ) ⊕ X) := fun
    | .inl _ => none
    | .inr (.inl a) => some (.inl a.1)
    | .inr (.inr a) => some (.inr (.inl (a.2, lab a.2 a.1)))
  let head : C ⊕ (C × Λ) ⊕ (X × C) → Option (C ⊕ (C × Λ) ⊕ X) := fun
    | .inl c => some (.inl c)
    | .inr (.inl a) => some (.inr (.inl a))
    | .inr (.inr a) => some (.inr (.inr a.1))
  let d : C ⊕ (C × Λ) ⊕ (X × C) → ℤ := fun
    | .inl c => lo c
    | .inr _ => 0
  let u : C ⊕ (C × Λ) ⊕ (X × C) → ℤ := fun
    | .inl c => hi c
    | .inr (.inl _) => 1
    | .inr (.inr a) => if 0 < w a.1 a.2 then 1 else 0
  let b : Option (C ⊕ (C × Λ) ⊕ X) → ℤ := fun
    | none => -(Fintype.card X : ℤ)
    | some (.inl _) => 0
    | some (.inr (.inl _)) => 0
    | some (.inr (.inr _)) => 1
  let f₀ : C ⊕ (C × Λ) ⊕ (X × C) → ℝ := fun
    | .inl c => ∑ x, w x c
    | .inr (.inl a) => ∑ x with lab a.1 x = a.2, w x a.1
    | .inr (.inr a) => w a.1 a.2
  have hbal (f : C ⊕ (C × Λ) ⊕ (X × C) → ℝ) (v : Option (C ⊕ (C × Λ) ⊕ X)) :
      (incidenceMatrix tail head).mulVec f v = match v with
      | none => -∑ c, f (.inl c)
      | some (.inl c) => f (.inl c) - ∑ l, f (.inr (.inl (c, l)))
      | some (.inr (.inl a)) => f (.inr (.inl a))
        - ∑ x with lab a.1 x = a.2, f (.inr (.inr (x, a.1)))
      | some (.inr (.inr x)) => ∑ c, f (.inr (.inr (x, c))) := by
    rw [incidence_mulVec, sum_filter, sum_filter]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rcases v with _ | c | ⟨c, l⟩ | x
    · simp [tail, head]
    · simp [tail, head, sum_ite_eq']
    · simp only [tail, head, reduceCtorEq, ite_false, sum_const_zero, Option.some.injEq,
        Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, zero_add, add_zero]
      congr 1
      · rw [sum_eq_single c, sum_eq_single l] <;> simp +contextual
      · rw [sum_filter, sum_comm, sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [hc']
        · simp
    · simp [tail, head, sum_ite_eq']
  obtain ⟨g, hg⟩ := exists_int_boundedFlow tail head d u b ⟨f₀, by
    intro e
    rcases e with c | a | a
    · exact hlo c
    · simpa [d, f₀] using sum_nonneg fun x _ => hw x a.1
    · simpa [d, f₀] using hw _ _, by
    intro e
    rcases e with c | a | a
    · exact hhi c
    · simpa [u, f₀] using hlab a.1 a.2
    · simp only [u, f₀]
      split_ifs with h
      · push_cast
        exact (single_le_sum (f := fun c => w a.1 c) (fun c _ => hw _ c) (mem_univ a.2)).trans
          (h1 a.1).le
      · push_cast; exact not_lt.mp h, by
    ext v
    rw [hbal]
    rcases v with _ | c | ⟨c, l⟩ | x
    · simp only [f₀, b]
      rw [sum_comm]
      simp [h1]
    · simp only [f₀, b]
      rw [sum_fiberwise]
      simp
    · simp [f₀, b]
    · simp [f₀, b, h1]⟩
  obtain ⟨hgl, hgu, hgb⟩ := hg
  have hbal' (v : Option (C ⊕ (C × Λ) ⊕ X)) :=
      (hbal (fun e => (g e : ℝ)) v).symm.trans (congrFun hgb v)
  have gl (e) : d e ≤ g e := Int.cast_le.mp (show ((d e : ℤ) : ℝ) ≤ (g e : ℝ) from hgl e)
  have gu (e) : g e ≤ u e := Int.cast_le.mp (show ((g e : ℤ) : ℝ) ≤ (u e : ℝ) from hgu e)
  -- every item gets exactly one colour
  have hitem (x : X) : ∑ c, g (.inr (.inr (x, c))) = 1 := by
    have := hbal' (some (.inr (.inr x)))
    simp only [b] at this
    exact_mod_cast this
  have h01 (x c) : g (.inr (.inr (x, c))) = 0 ∨ g (.inr (.inr (x, c))) = 1 ∧ 0 < w x c := by
    have h2 := gl (.inr (.inr (x, c)))
    have h3 := gu (.inr (.inr (x, c)))
    simp only [d, u] at h2 h3
    split_ifs at h3 with h
    · rcases eq_or_lt_of_le h2 with h4 | h4
      · exact .inl h4.symm
      · exact .inr ⟨by omega, h⟩
    · exact .inl (by omega)
  have hex (x : X) : ∃ c, g (.inr (.inr (x, c))) = 1 := by
    by_contra hno
    push Not at hno
    have h0 : ∀ c, g (.inr (.inr (x, c))) = 0 := fun c => (h01 x c).resolve_right fun h => hno c h.1
    have := hitem x
    simp [h0] at this
  choose f hf using hex
  have hiff (x c) : g (.inr (.inr (x, c))) = if f x = c then 1 else 0 := by
    split_ifs with h
    · rw [← h]; exact hf x
    · refine (h01 x c).resolve_right fun h' => ?_
      have h2 := hitem x
      have h3 : ∑ c' ∈ ({f x, c} : Finset C), g (.inr (.inr (x, c'))) ≤ 1 := by
        rw [← h2]
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c' _ _ => ?_
        rcases h01 x c' with h4 | h4 <;> omega
      rw [sum_pair h, hf, h'.1] at h3
      omega
  have hcls (c l) : g (.inr (.inl (c, l))) = #{x | f x = c ∧ lab c x = l} := by
    have := hbal' (some (.inr (.inl (c, l))))
    simp only [b, hiff] at this
    have h2 : (g (.inr (.inl (c, l))) : ℝ) = (#{x | f x = c ∧ lab c x = l} : ℝ) := by
      push_cast at this
      rw [sub_eq_zero] at this
      rw [this, sum_filter, card_filter]
      push_cast
      refine sum_congr rfl fun x _ => ?_
      by_cases h3 : lab c x = l <;> by_cases h4 : f x = c <;> simp [h3, h4]
    exact_mod_cast h2
  have hcol (c) : g (.inl c) = #{x | f x = c} := by
    have := hbal' (some (.inl c))
    simp only [b, hcls] at this
    have h2 : (g (.inl c) : ℝ) = (#{x | f x = c} : ℝ) := by
      push_cast at this
      rw [sub_eq_zero] at this
      rw [this]
      norm_cast
      rw [card_eq_sum_card_fiberwise (f := lab c) (t := univ) (by simp)]
      simp only [filter_filter]
    exact_mod_cast h2
  refine ⟨f, fun x => ?_, fun c l => ?_, fun c => ?_⟩
  · rcases h01 x (f x) with h | h
    · rw [hf] at h; omega
    · exact h.2
  · have := gu (.inr (.inl (c, l)))
    rw [hcls] at this
    have h5 : (#{x | f x = c ∧ lab c x = l} : ℤ) ≤ 1 := this
    exact_mod_cast h5
  · rw [← hcol]
    exact ⟨gl _, gu _⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
