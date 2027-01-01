/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Data.Set.Finite.Basic
import MathlibExt.GroupTheory.FreeGroupIsolatedBiOrderKourovka12Problem51

/-!
# Tests for isolated bi-orders of free groups (Kourovka Problem 12.51)

The refutation is written out in full, and iterated: if a finite set of elements of a free group of
finite rank at least two is positive in some bi-order, then it is positive in infinitely many. The
bound on the rank is needed: in the free group of rank one the generator is positive in exactly one
bi-order.
-/

open MathlibExt.GroupTheory.FreeGroupIsolatedBiOrderKourovka12Problem51Wanted

private theorem exists_ne_biOrder {n : ℕ} (hn : 2 ≤ n) (S : Finset (FreeGroup (Fin n)))
    {r : FreeGroup (Fin n) → FreeGroup (Fin n) → Prop} (hr : IsBiOrder r) (hS : ∀ s ∈ S, r 1 s) :
    ∃ r', IsBiOrder r' ∧ (∀ s ∈ S, r' 1 s) ∧ r' ≠ r := by
  by_contra! h
  exact freeGroupHasIsolatedBiOrder_refuted ⟨n, hn, S, r, ⟨hr, hS⟩, fun r' h' => h r' h'.1 h'.2⟩

-- A bi-order is determined by its positive elements.
private theorem eq_of_pos {G : Type*} [Group G] {r r' : G → G → Prop} (hr : IsBiOrder r)
    (hr' : IsBiOrder r') (h : ∀ g, r 1 g → r' 1 g) : r' = r := by
  have key : ∀ a b, r a b → r' a b := fun a b hab => by
    simpa using hr'.2 1 (a⁻¹ * b) a 1 (h _ (by simpa using hr.2 a b a⁻¹ 1 hab))
  funext a b
  refine propext ⟨fun hab => ?_, key a b⟩
  by_contra hab'
  rcases eq_or_ne a b with rfl | hne
  · exact hr'.1.irrefl a hab
  · exact hne (hr.1.trichotomous a b hab' fun hba =>
      hr'.1.irrefl a (hr'.1.trans a b a hab (key b a hba)))

example {n : ℕ} (hn : 2 ≤ n) (S : Finset (FreeGroup (Fin n)))
    (h : ∃ r : FreeGroup (Fin n) → FreeGroup (Fin n) → Prop, IsBiOrder r ∧ ∀ s ∈ S, r 1 s) :
    {r : FreeGroup (Fin n) → FreeGroup (Fin n) → Prop |
      IsBiOrder r ∧ ∀ s ∈ S, r 1 s}.Infinite := by
  classical
  intro hf
  obtain ⟨r, hr, hS⟩ := h
  -- Add to `S`, for each other bi-order of the set, an element that is positive only in `r`.
  have hg : ∀ r', IsBiOrder r' → r' ≠ r → ∃ g, r 1 g ∧ ¬ r' 1 g := fun r' hr' hne => by
    by_contra! h
    exact hne (eq_of_pos hr hr' h)
  choose! g hg1 hg2 using hg
  let S' := S ∪ (hf.toFinset.filter (· ≠ r)).image g
  have hS' : ∀ s ∈ S', r 1 s := fun s hs => by
    rcases Finset.mem_union.1 hs with hs | hs
    · exact hS s hs
    · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr'
      exact hg1 r' (hf.mem_toFinset.1 h1).1 h2
  obtain ⟨r', hr', h1, hne⟩ := exists_ne_biOrder hn S' hr hS'
  have h2 : r' ∈ hf.toFinset :=
    hf.mem_toFinset.2 ⟨hr', fun s hs => h1 s (Finset.mem_union_left _ hs)⟩
  exact hg2 r' hr' hne (h1 _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨h2, hne⟩))))

example : ∃ S : Finset (FreeGroup (Fin 1)),
    ∃! r : FreeGroup (Fin 1) → FreeGroup (Fin 1) → Prop, IsBiOrder r ∧ ∀ s ∈ S, r 1 s := by
  let e : FreeGroup (Fin 1) ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  have he : IsBiOrder fun a b => e a < e b := by
    refine ⟨{ irrefl a := lt_irrefl _, trans a b c := lt_trans, trichotomous a b h1 h2 := ?_ },
      fun a b c d h => ?_⟩
    · exact e.injective (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
    · simpa using h
  refine ⟨{e.symm (.ofAdd 1)}, _, ⟨he, fun s hs => ?_⟩, fun r hr => eq_of_pos he hr.1 fun g hg => ?_⟩
  · rw [Finset.mem_singleton.1 hs, map_one, MulEquiv.apply_symm_apply]
    decide
  · have h1 : r 1 (e.symm (.ofAdd 1)) := hr.2 _ (Finset.mem_singleton_self _)
    have h2 : ∀ k : ℕ, r 1 (e.symm (.ofAdd 1) ^ (k + 1)) := fun k => by
      induction k with
      | zero => simpa using h1
      | succ k ih =>
        refine hr.1.1.trans _ _ _ ih ?_
        simpa [pow_succ] using hr.1.2 1 (e.symm (.ofAdd 1)) (e.symm (.ofAdd 1) ^ (k + 1)) 1 h1
    rw [map_one] at hg
    obtain ⟨k, hk⟩ := Int.eq_succ_of_zero_lt (Multiplicative.toAdd_lt.2 hg)
    convert h2 k
    rw [← map_pow, MulEquiv.eq_symm_apply, ← ofAdd_nsmul]
    exact Multiplicative.toAdd.injective (by simpa using hk)
