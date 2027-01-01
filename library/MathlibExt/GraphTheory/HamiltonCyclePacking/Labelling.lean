/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# A labelling for which the sums of labels along edges are spread
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- The sum of the two labels of a pair. -/
def labelSum {m : ℕ} (e : Sym2 (Fin m)) : Fin m :=
  Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩ e

/-- The label sum of the pair formed by `a` and `b` is `a + b` in `Fin m`. -/
@[simp] theorem labelSum_mk {m : ℕ} (a b : Fin m) : labelSum s(a, b) = a + b := rfl

private theorem card_perm_collision_le {m : ℕ} {a b c d : Fin m} (hda : d ≠ a) (hdb : d ≠ b)
    (hdc : d ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #{π : Equiv.Perm (Fin m) | π a + π b = π c + π d} * (m - 3) ≤
      Fintype.card (Equiv.Perm (Fin m)) := by
  classical
  set B : Finset (Equiv.Perm (Fin m)) := {π | π a + π b = π c + π d}
  let T : Equiv.Perm (Fin m) → Finset (Fin m) := fun π => univ \ {π a, π b, π c}
  have hT (π) : #(T π) = m - 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_eq_three.mpr]
    exact ⟨π a, π b, π c, π.injective.ne hab, π.injective.ne hac, π.injective.ne hbc, rfl⟩
  have h1 : #(B.sigma T) = #B * (m - 3) := by
    rw [card_sigma, sum_congr rfl fun π _ => hT π, sum_const, smul_eq_mul]
  rw [← h1, ← card_univ]
  refine card_le_card_of_injOn (fun x => Equiv.swap (x.1 d) x.2 * x.1) (by simp) ?_
  rintro ⟨π, v⟩ hx ⟨π', v'⟩ hx' heq
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hx hx'
  obtain ⟨hπ, hv⟩ := hx
  obtain ⟨hπ', hv'⟩ := hx'
  simp only [B, mem_filter, mem_univ, true_and] at hπ hπ'
  simp only [T, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hv hv'
  have hval (y : Fin m) := congrArg (fun σ : Equiv.Perm (Fin m) => σ y) heq
  simp only [Equiv.Perm.mul_apply] at hval
  have ha := hval a
  have hb := hval b
  have hc := hval c
  have hd := hval d
  rw [Equiv.swap_apply_of_ne_of_ne (π.injective.ne hda.symm) (Ne.symm hv.1),
    Equiv.swap_apply_of_ne_of_ne (π'.injective.ne hda.symm) (Ne.symm hv'.1)] at ha
  rw [Equiv.swap_apply_of_ne_of_ne (π.injective.ne hdb.symm) (Ne.symm hv.2.1),
    Equiv.swap_apply_of_ne_of_ne (π'.injective.ne hdb.symm) (Ne.symm hv'.2.1)] at hb
  rw [Equiv.swap_apply_of_ne_of_ne (π.injective.ne hdc.symm) (Ne.symm hv.2.2),
    Equiv.swap_apply_of_ne_of_ne (π'.injective.ne hdc.symm) (Ne.symm hv'.2.2)] at hc
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at hd
  have hdd : π d = π' d := by
    have h2 : π c + π d = π c + π' d := by rw [← hπ, ha, hb, hπ', hc]
    exact add_left_cancel h2
  have hππ : π = π' := by
    have h3 : Equiv.swap (π d) v * π = Equiv.swap (π d) v * π' := by
      have h4 : Equiv.swap (π d) v * π = Equiv.swap (π' d) v' * π' := heq
      rw [h4, ← hdd, hd]
    exact mul_left_cancel h3
  subst hππ
  subst hd
  rfl

/-- A loopless pair set on `m` labels admits a relabelling for which the sum of squared label-sum
counts times `m - 3` is at most `#E * (m - 3) + #E ^ 2`. -/
theorem exists_labelling {m : ℕ} (E : Finset (Sym2 (Fin m)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) : ∃ π : Equiv.Perm (Fin m),
      (∑ σ, #{e ∈ E | labelSum (e.map π) = σ} ^ 2) * (m - 3) ≤ #E * (m - 3) + #E ^ 2 := by
  classical
  let T : Equiv.Perm (Fin m) → ℕ := fun π =>
    #{x ∈ E ×ˢ E | labelSum (x.1.map π) = labelSum (x.2.map π)}
  have hT (π : Equiv.Perm (Fin m)) :
      ∑ σ, #{e ∈ E | labelSum (e.map π) = σ} ^ 2 = T π := by
    simp only [T]
    rw [card_eq_sum_card_fiberwise (f := fun x : Sym2 (Fin m) × Sym2 (Fin m) =>
      labelSum (x.1.map π)) (t := univ) (by simp)]
    refine sum_congr rfl fun σ _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨e, e'⟩
    simp only [mem_product, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
  set N := Fintype.card (Equiv.Perm (Fin m)) with hN
  have hpair (e e') (he : e ∈ E) (he' : e' ∈ E) (hne : e ≠ e') :
      #{π : Equiv.Perm (Fin m) | labelSum (e.map π) = labelSum (e'.map π)} * (m - 3) ≤ N := by
    induction e with | _ a b
    induction e' with | _ c d
    have hab : a ≠ b := by simpa using hE _ he
    have hcd : c ≠ d := by simpa using hE _ he'
    simp only [Sym2.map_mk, labelSum_mk]
    have hzero : (∃ x y z : Fin m, y ≠ z ∧ ∀ π : Equiv.Perm (Fin m),
        (π a + π b = π c + π d ↔ π x + π y = π x + π z)) →
        #{π : Equiv.Perm (Fin m) | π a + π b = π c + π d} * (m - 3) ≤ N := by
      rintro ⟨x, y, z, hyz, h⟩
      rw [filter_false_of_mem, card_empty, zero_mul]
      · exact Nat.zero_le _
      · intro π _ h'
        exact hyz (π.injective (add_left_cancel ((h π).mp h')))
    by_cases h1 : d = a
    · refine hzero ⟨a, b, c, fun h' => hne ?_, fun π => by rw [h1, add_comm (π c)]⟩
      rw [h1, h', Sym2.eq_swap]
    by_cases h2 : d = b
    · refine hzero ⟨b, a, c, fun h' => hne ?_, fun π => by rw [h2, add_comm (π a), add_comm (π c)]⟩
      rw [h2, h']
    by_cases h3 : a = c
    · refine hzero ⟨a, b, d, fun h' => hne ?_, fun π => by rw [h3]⟩
      rw [h3, h']
    by_cases h4 : b = c
    · refine hzero ⟨b, a, d, fun h' => hne ?_, fun π => by rw [← h4, add_comm (π a)]⟩
      rw [← h4, h', Sym2.eq_swap]
    exact card_perm_collision_le h1 h2 hcd.symm hab h3 h4
  have htot : ∑ π, T π * (m - 3) ≤ ∑ _π : Equiv.Perm (Fin m), (#E * (m - 3) + #E ^ 2) := by
    rw [sum_const, card_univ, ← hN, smul_eq_mul, ← sum_mul]
    have h1 : ∑ π, T π = ∑ x ∈ E ×ˢ E,
        #{π : Equiv.Perm (Fin m) | labelSum (x.1.map π) = labelSum (x.2.map π)} :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        fun (π : Equiv.Perm (Fin m)) (x : Sym2 (Fin m) × Sym2 (Fin m)) =>
          labelSum (x.1.map π) = labelSum (x.2.map π)
    rw [h1, sum_mul]
    calc _ ≤ ∑ x ∈ E ×ˢ E, ((if x.1 = x.2 then N * (m - 3) else 0) + N) := by
          refine sum_le_sum fun x hx => ?_
          rw [mem_product] at hx
          split_ifs with h
          · rw [h]
            simp only [filter_true, card_univ]
            exact Nat.le_add_right _ _
          · rw [zero_add]; exact hpair _ _ hx.1 hx.2 h
      _ = N * (#E * (m - 3) + #E ^ 2) := by
          rw [sum_add_distrib, sum_const, card_product, sum_product]
          simp only [sum_ite_eq]
          rw [sum_ite_mem, inter_self, sum_const]
          simp only [smul_eq_mul]
          ring
  obtain ⟨π, -, hπ⟩ := exists_le_of_sum_le (univ_nonempty) htot
  exact ⟨π, by rw [hT]; exact hπ⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
