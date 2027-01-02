/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Compressing disjoint pairs of nearby terms

Replacing a pair `x < y` by `y - x` costs a fixed translation by `x`: choose either
`x` or `y` in the original multiset. When no close pair remains, each bin of width `r`
contains only one distinct value.
-/

namespace MathlibExt.NumberTheory.MultisetProgression

private lemma leftover_bound {s : Multiset ℕ} {r H : ℕ} (hr : 0 < r)
    (hb : ∀ x ∈ s, 0 < x ∧ x ≤ 8 * r) (hc : ∀ x, s.count x ≤ H)
    (hp : ¬ ∃ x ∈ s, ∃ y ∈ s, x < y ∧ y - x ≤ r) : s.card ≤ 8 * H := by
  let bin (x : ℕ) := (x - 1) / r
  have close {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (he : bin x = bin y) : y ≤ x := by
    by_contra! hxy
    apply hp
    refine ⟨x, hx, y, hy, hxy, ?_⟩
    have h₁ := Nat.div_mul_le_self (x - 1) r
    have h₂ := Nat.lt_mul_div_succ (y - 1) hr
    change (x - 1) / r = (y - 1) / r at he
    rw [← he, Nat.mul_add, Nat.mul_one, Nat.mul_comm r] at h₂
    omega
  have hbins : s.toFinset.card ≤ 8 := by
    calc s.toFinset.card ≤ (Finset.range 8).card := Finset.card_le_card_of_injOn bin ?_ ?_
         _ = 8 := Finset.card_range 8
    · intro x hx
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hr).mpr
      obtain ⟨h₁, h₂⟩ := hb x (Multiset.mem_toFinset.mp hx)
      omega
    · intro x hx y hy he
      have h₁ := Multiset.mem_toFinset.mp hx
      have h₂ := Multiset.mem_toFinset.mp hy
      exact le_antisymm (close h₂ h₁ he.symm) (close h₁ h₂ he)
  calc s.card = ∑ x ∈ s.toFinset, s.count x := s.toFinset_sum_count_eq.symm
       _ ≤ ∑ _x ∈ s.toFinset, H := Finset.sum_le_sum fun x _ ↦ hc x
       _ = s.toFinset.card * H := by simp
       _ ≤ 8 * H := Nat.mul_le_mul_right _ hbins

private lemma lift_pair {p D : Multiset ℕ} {b x y : ℕ} (hxy : x < y)
    (h : ∀ t ≤ D, ∃ u ≤ p, u.sum = b + t.sum) :
    ∀ t ≤ (y - x) ::ₘ D, ∃ u ≤ x ::ₘ y ::ₘ p, u.sum = x + b + t.sum := by
  intro t ht
  by_cases hm : y - x ∈ t
  · obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hm
    obtain ⟨u, hu, he⟩ := h v ((Multiset.cons_le_cons_iff _).mp ht)
    refine ⟨y ::ₘ u, (Multiset.cons_le_cons y hu).trans (Multiset.le_cons_self ..), ?_⟩
    simp only [Multiset.sum_cons, he]
    omega
  · obtain ⟨u, hu, he⟩ := h t ((Multiset.le_cons_of_notMem hm).mp ht)
    exact ⟨x ::ₘ u, Multiset.cons_le_cons x (hu.trans (Multiset.le_cons_self ..)), by
      simp [he, Nat.add_assoc]⟩

/-- If the terms of `p` lie in `[1, 8 * r]`, where `r > 0`, and have multiplicity at most `H`,
there are a multiset `D` with terms in `[1, r]` and a shift `b` such that
`p.card ≤ 2 * D.card + 8 * H`. For every submultiset `t` of `D`, some submultiset of `p` has
sum `b + t.sum`. -/
public theorem compress (p : Multiset ℕ) {r H : ℕ} (hr : 0 < r)
    (hb : ∀ x ∈ p, 0 < x ∧ x ≤ 8 * r) (hc : ∀ x, p.count x ≤ H) :
    ∃ (D : Multiset ℕ) (b : ℕ), (∀ z ∈ D, 0 < z ∧ z ≤ r) ∧ p.card ≤ 2 * D.card + 8 * H ∧
      ∀ t ≤ D, ∃ u ≤ p, u.sum = b + t.sum := by
  by_cases hp : ∃ x ∈ p, ∃ y ∈ p, x < y ∧ y - x ≤ r
  · obtain ⟨x, hx, y, hy, hxy, hd⟩ := hp
    obtain ⟨p₁, rfl⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hy).resolve_left hxy.ne')
    have hq : q ≤ x ::ₘ y ::ₘ q := (Multiset.le_cons_self q y).trans (Multiset.le_cons_self ..)
    obtain ⟨D, b, hD, hsize, hlift⟩ := compress q hr
      (fun z hz ↦ hb z (Multiset.mem_of_le hq hz))
      (fun z ↦ (Multiset.count_le_of_le z hq).trans (hc z))
    refine ⟨(y - x) ::ₘ D, x + b, ?_, ?_, lift_pair hxy hlift⟩
    · simpa using And.intro (And.intro (Nat.sub_pos_of_lt hxy) hd) hD
    · simp only [Multiset.card_cons]
      omega
  · exact ⟨0, 0, by simp, by simpa using leftover_bound hr hb hc hp,
      fun t ht ↦ ⟨t, ht.trans zero_le, by simp⟩⟩
termination_by p.card
decreasing_by subst_vars; simp; omega

end MathlibExt.NumberTheory.MultisetProgression
