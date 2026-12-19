/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.TriangleFreeSchurTripleErdosProblem895Complete
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic

open MathlibExt.GraphTheory.TriangleFreeSchurTripleErdosProblem895Wanted

namespace MathlibExtTest.GraphTheory.TriangleFreeSchurTripleErdosProblem895Complete

/-- Positive test: `triangleFreeIndependentSchurTriple_holds` proves Erdős Problem 895. -/
example : triangleFreeIndependentSchurTriple :=
  triangleFreeIndependentSchurTriple_holds

/-- Positive test: from `triangleFreeIndependentSchurTriple_holds`, there exists a threshold `N`
such that the empty triangle-free graph on `{1, …, N}` has an independent Schur triple. -/
example : ∃ N : ℕ, ∀ n ≥ N, ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a ≠ b ∧ a + b ≤ n := by
  have h := triangleFreeIndependentSchurTriple_holds
  rw [triangleFreeIndependentSchurTriple, Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a, b, ha, hb, hne, hsum, _⟩ := hN n hn (⊥ : SimpleGraph ℕ) (by
    intro s hs
    have hcard : s.card = 3 := hs.2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    exact hs.1 hx hy hxy)
  exact ⟨a, b, ha, hb, hne, hsum⟩

private def edges17 : List (ℕ × ℕ) :=
  [(1, 3), (1, 5), (1, 10), (1, 12), (1, 14), (1, 16), (2, 5), (2, 6), (2, 9), (2, 12), (2, 13), 
   (2, 16), (3, 7), (3, 9), (3, 11), (3, 13), (3, 15), (4, 5), (4, 9), (4, 10), (4, 11), (4, 12), 
   (4, 13), (5, 8), (5, 15), (6, 7), (6, 10), (6, 11), (6, 14), (6, 15), (7, 8), (7, 12), 
   (7, 16), (8, 9), (8, 10), (8, 13), (9, 14), (10, 17), (11, 16), (12, 17), (14, 17), (15, 16), 
   (15, 17)]

private def adj17 (u v : ℕ) : Bool :=
  edges17.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

private def graph17 : SimpleGraph ℕ where
  Adj u v := adj17 u v = true
  symm := ⟨by
    intro u v h
    simp only [adj17, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    intro u h
    have hne : ∀ e ∈ edges17, e.1 ≠ e.2 := by decide
    simp only [adj17, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact hne e he (h1.trans h2.symm)⟩

/-- Genuine negative boundary test: at the sharp threshold `n = 17` (one below `18`),
`graph17` is a triangle-free graph on `ℕ` with NO independent Schur triple `a, b, a + b`
in `{1, …, 17}` (`a ≠ b`). -/
example : graph17.CliqueFree 3 ∧
    ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a ≠ b ∧ a + b ≤ 17 ∧
      ¬ graph17.Adj a b ∧ ¬ graph17.Adj a (a + b) ∧ ¬ graph17.Adj b (a + b) := by
  constructor
  · intro s ⟨hcl, hcard⟩
    have hsub : ∀ x ∈ s, x ≤ 17 := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) x
      have hadj : adj17 x y = true := hcl hx hy hxy.symm
      have hbound : ∀ e ∈ edges17, e.1 ≤ 17 ∧ e.2 ≤ 17 := by decide
      simp only [adj17, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
      rcases hadj with ⟨e, he, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
      · exact (hbound e he).1
      · exact (hbound e he).2
    have hnotri : ∀ i j k : Fin 18,
        !(adj17 i.val j.val && adj17 j.val k.val && adj17 i.val k.val) := by decide
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    have hx : x ∈ ({x, y, z} : Finset ℕ) := by simp
    have hy : y ∈ ({x, y, z} : Finset ℕ) := by simp
    have hz : z ∈ ({x, y, z} : Finset ℕ) := by simp
    have h1 : adj17 x y = true := hcl hx hy hxy
    have h2 : adj17 y z = true := hcl hy hz hyz
    have h3 : adj17 x z = true := hcl hx hz hxz
    have := hnotri ⟨x, by have := hsub x hx; omega⟩
      ⟨y, by have := hsub y hy; omega⟩
      ⟨z, by have := hsub z hz; omega⟩
    simp [h1, h2, h3] at this
  · rintro ⟨a, b, ha, hb, hne, hsum, h1, h2, h3⟩
    have hsch : ∀ a b : Fin 18, 1 ≤ a.val → 1 ≤ b.val → a.val ≠ b.val → a.val + b.val ≤ 17 →
        adj17 a.val b.val || adj17 a.val (a.val + b.val) || adj17 b.val (a.val + b.val) := by
      decide
    have := hsch ⟨a, by omega⟩ ⟨b, by omega⟩ ha hb hne hsum
    simp only [graph17] at h1 h2 h3
    have h1' : adj17 a b = false := Bool.eq_false_iff.mpr h1
    have h2' : adj17 a (a + b) = false := Bool.eq_false_iff.mpr h2
    have h3' : adj17 b (a + b) = false := Bool.eq_false_iff.mpr h3
    simp [h1', h2', h3'] at this

end MathlibExtTest.GraphTheory.TriangleFreeSchurTripleErdosProblem895Complete
