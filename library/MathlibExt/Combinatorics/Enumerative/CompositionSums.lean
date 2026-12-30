/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Sums over compositions by first part

The empty composition gives the base case. For a positive total, group the compositions by
first part and sum over the remaining blocks. The two sum lemmas keep their names from
`ColoredCompositionPartialBell`.
-/

open Finset

namespace MetaMathlibExt.coloredCompositionCount_eq_partialBell

variable {M : Type*} [AddCommMonoid M]

/-- **Sum over compositions of zero.** For any function `f` from lists of natural numbers to
an additive commutative monoid, the sum of `f` over the block lists of all compositions of zero
is its value on the empty list. -/
public theorem sum_zero (f : List ℕ → M) : ∑ c : Composition 0, f c.blocks = f [] := by
  simp [(Composition.blocks_eq_nil _).mpr rfl, composition_card, one_nsmul]

/-- Remove the first part `a + 1` of a composition. -/
private def tailComp {m k : ℕ} (a : ℕ) (c : Composition m) (ha : c.blocks.headI = a + 1)
    (h : a + 1 + k = m) : Composition k where
  blocks := c.blocks.tail
  blocks_pos hi := c.blocks_pos (List.mem_of_mem_tail hi)
  blocks_sum := by
    have hs := c.blocks_sum
    cases hc : c.blocks with
    | nil => rw [hc] at ha; simp at ha
    | cons b t =>
      rw [hc] at ha hs
      simp only [List.headI_cons] at ha
      simp only [List.sum_cons] at hs
      simp only [List.tail_cons]
      omega

/-- Prepend the part `a + 1` to a composition. -/
private def consComp {m k : ℕ} (a : ℕ) (c : Composition m) (h : a + 1 + m = k) :
    Composition k where
  blocks := (a + 1) :: c.blocks
  blocks_pos hi := by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.succ_pos a
    · exact c.blocks_pos hi
  blocks_sum := by
    rw [List.sum_cons, c.blocks_sum, h]

/-- A composition of `n + 1` has a first part. -/
private theorem exists_blocks_eq_cons {n : ℕ} (c : Composition (n + 1)) :
    ∃ a t, c.blocks = (a + 1) :: t ∧ a + 1 + t.sum = n + 1 := by
  have hs := c.blocks_sum
  rcases hc : c.blocks with _ | ⟨b, t⟩
  · rw [hc] at hs; simp at hs
  · have hb : 0 < b := c.blocks_pos (by rw [hc]; exact List.mem_cons_self)
    refine ⟨b - 1, t, by rw [Nat.sub_add_cancel hb], ?_⟩
    rw [hc, List.sum_cons] at hs
    omega

/-- **Sum over compositions by first part.** Let `n` be a natural number and `f` a function
from lists of natural numbers to an additive commutative monoid. The sum of `f` over the block
lists of all compositions of `n + 1` equals the sum, over all natural pairs `a + b = n` and
all compositions of `b`, of `f` on the block list with `a + 1` prepended. -/
public theorem sum_succ (n : ℕ) (f : List ℕ → M) :
    ∑ c : Composition (n + 1), f c.blocks =
      ∑ p ∈ antidiagonal n, ∑ c : Composition p.2, f ((p.1 + 1) :: c.blocks) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun c : Composition (n + 1) => (c.blocks.headI - 1, n + 1 - c.blocks.headI))
    (t := antidiagonal n) (fun c _ => by
      obtain ⟨a, t, hc, hs⟩ := exists_blocks_eq_cons c
      simp only [mem_antidiagonal, hc, List.headI_cons]
      omega)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = n := mem_antidiagonal.mp hp
  refine Finset.sum_bij'
    (fun c hc => tailComp p.1 c (by
        obtain ⟨a, t, hct, hs⟩ := exists_blocks_eq_cons c
        simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc ⊢
        omega) (by omega))
    (fun c _ => consComp p.1 c (by omega)) ?_ ?_ ?_ ?_ ?_
  · intro c _
    exact mem_univ _
  · intro c _
    simp only [mem_filter, mem_univ, true_and, consComp, List.headI_cons, Prod.ext_iff]
    omega
  · intro c hc
    obtain ⟨a, t, hct, hs⟩ := exists_blocks_eq_cons c
    simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
    ext1
    simp only [consComp, tailComp, hct, List.tail_cons]
    congr 1
    omega
  · intro c _
    ext1
    simp [consComp, tailComp]
  · intro c hc
    obtain ⟨a, t, hct, hs⟩ := exists_blocks_eq_cons c
    simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
    simp only [tailComp, hct, List.tail_cons]
    congr 2
    omega

end MetaMathlibExt.coloredCompositionCount_eq_partialBell
