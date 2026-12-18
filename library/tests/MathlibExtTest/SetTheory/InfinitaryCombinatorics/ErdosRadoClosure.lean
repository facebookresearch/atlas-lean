/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.InfinitaryCombinatorics.ErdosRadoClosure

open Cardinal Order Set MetaMathlibExt

namespace MathlibExtTest

universe u

-- At n = 0, the empty set tests every singleton colour. Use the full colour bound.
example (g : Set (Set ℕ) → Set ℕ) :
    ∃ A : Set (Set (Set ℕ)), #A = 2 ^ ℵ₀ ∧ ∀ u, ∃ v ∈ A, g u = g v := by
  have hX : 2 ^ ℵ₀ ≤ #(Set (Set ℕ)) := by simpa using (cantor (2 ^ ℵ₀ : Cardinal.{0})).le
  have hY : #(Set ℕ) ≤ 2 ^ ℵ₀ := by simp
  obtain ⟨A, hA, h⟩ := exists_erdosRado_closure_of_le le_rfl hX hY (n := 0) (fun s ↦ g (⋃₀ s.val))
  refine ⟨A, hA, fun u ↦ ?_⟩
  obtain ⟨v, hv, he⟩ := h ∅ (empty_subset _) (by simp) u (by simp)
  exact ⟨v, hv.1, by simpa using he ⟨∅, by simp⟩ (empty_subset _)⟩

-- At n = 1, one vertex in A outside C matches every edge to C simultaneously.
example {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    let X := (succ (2 ^ κ : Cardinal)).ord.ToType
    ∀ f : Set X → κ.ord.ToType, ∃ A : Set X, #A = 2 ^ κ ∧ ∀ C ⊆ A, #C = κ →
      ∀ u ∉ C, ∃ v ∈ A \ C, ∀ x ∈ C, f {u, x} = f {v, x} := by
  intro X f
  obtain ⟨A, hA, h⟩ := exists_erdosRado_closure hκ (n := 1) one_pos (fun s ↦ f s.val)
  refine ⟨A, hA, fun C hCA hC u hu ↦ ?_⟩
  obtain ⟨v, hv, he⟩ := h C hCA hC u hu
  refine ⟨v, hv, fun x hx ↦ ?_⟩
  exact he ⟨{x}, (mk_singleton x).trans Nat.cast_one.symm⟩ (singleton_subset_iff.mpr hx)

-- For triples, fix u outside the whole of A before choosing the set C of size 2^κ.
example {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    let κ₁ := (2 ^ κ : Cardinal)
    let κ₂ := (2 ^ κ₁ : Cardinal)
    let X := (succ κ₂).ord.ToType
    ∀ f : {s : Set X // #s = 2 + 1} → κ.ord.ToType,
      ∃ A : Set X, #A = κ₂ ∧ ∃ u, ∃ hu : u ∉ A, ∀ C, ∀ hCA : C ⊆ A, #C = κ₁ →
        ∃ v, ∃ hv : v ∈ A \ C, ∀ s : {s : Set X // #s = 2}, ∀ hs : s.val ⊆ C,
          f ⟨insert u s.val, by rw [mk_insert (notMem_subset (hs.trans hCA) hu), s.property]⟩ =
          f ⟨insert v s.val, by rw [mk_insert (notMem_subset hs hv.2), s.property]⟩ := by
  intro κ₁ κ₂ X f
  obtain ⟨A, hA, h⟩ := exists_erdosRado_closure hκ (n := 2) (by decide)
    (fun s ↦ f ⟨s.val, by simpa using s.property⟩)
  have hlt : #A < #(univ : Set X) := by rw [hA, mk_univ, mk_ord_toType]; exact lt_succ _
  obtain ⟨u, _, hu⟩ := sdiff_nonempty_of_mk_lt_mk hlt
  refine ⟨A, hA, u, hu, fun C hCA hC ↦ ?_⟩
  obtain ⟨v, hv, he⟩ := h C hCA hC u (notMem_subset hCA hu)
  exact ⟨v, hv, fun s hs ↦ he ⟨s.val, by simpa using s.property⟩ hs⟩

end MathlibExtTest
