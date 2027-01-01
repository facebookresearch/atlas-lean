/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.DataStructures.DynamicRankSelect
import Mathlib.Order.Fin.Basic

/-!
# Tests for dynamic rank/select dictionaries

The examples check that the sets of keys themselves, with the obvious operations, meet the
contract; that `select` at `0` returns no key in every state of every such structure; and the
answers of such a structure in a state storing `{1, 3} ⊆ Fin 4` and after inserting `2`.
-/

namespace Cslib.Algorithms.Lean.DynamicRankSelect

/-- A select on a set of keys: some key with exactly `i - 1` smaller keys, if there is one. -/
private noncomputable def refSelect {U : ℕ} (S : Finset (Fin U)) (i : ℕ) : Option (Fin U) :=
  open Classical in
  if h : ∃ y ∈ S, (S.filter (· < y)).card + 1 = i then some (Classical.choose h) else none

/-- Two keys of a set with the same number of smaller keys are equal. -/
private theorem eq_of_card_filter_lt_eq {U : ℕ} (S : Finset (Fin U)) {y₁ y₂ : Fin U}
    (h₁ : y₁ ∈ S) (h₂ : y₂ ∈ S)
    (h : (S.filter (· < y₁)).card = (S.filter (· < y₂)).card) : y₁ = y₂ := by
  have key : ∀ {a b : Fin U}, a ∈ S → a < b →
      (S.filter (· < a)).card < (S.filter (· < b)).card := by
    intro a b ha hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hab⟩
    · intro heq
      have ha' : a ∈ S.filter (· < b) := Finset.mem_filter.2 ⟨ha, hab⟩
      rw [← heq, Finset.mem_filter] at ha'
      exact lt_irrefl a ha'.2
  rcases lt_trichotomy y₁ y₂ with hlt | heq | hgt
  · exact absurd h (key h₁ hlt).ne
  · exact heq
  · exact absurd h (key h₂ hgt).ne'

/-- The sets of keys themselves, with insertion, erasure, counting of smaller keys and
`refSelect`, form a dynamic rank/select dictionary. -/
example {U : ℕ} :
    IsDynamicRankSelectDictionary (U := U) (σ := Finset (Fin U)) id (fun S x => insert x S)
      (fun S x => S.erase x) (fun S x => (S.filter (· < x)).card) refSelect := by
  refine (isDynamicRankSelectDictionary_iff _ _ _ _ _).2
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro S i y
  simp only [id]
  unfold refSelect
  split_ifs with h
  · have hc := Classical.choose_spec h
    constructor
    · intro hy
      rw [Option.some.injEq] at hy
      rw [← hy]
      exact hc
    · rintro ⟨hy, hr⟩
      rw [Option.some.injEq]
      exact eq_of_card_filter_lt_eq S hc.1 hy (by omega)
  · constructor
    · intro hy
      exact absurd hy (by simp)
    · rintro ⟨hy, hr⟩
      exact absurd ⟨y, hy, hr⟩ h

/-- In every state of a dynamic rank/select dictionary, `select` at `0` returns no key. -/
example {U : ℕ} {σ : Type*} (keys : σ → Finset (Fin U)) (insertKey deleteKey : σ → Fin U → σ)
    (rank : σ → Fin U → ℕ) (select : σ → ℕ → Option (Fin U))
    (h : IsDynamicRankSelectDictionary keys insertKey deleteKey rank select) (s : σ) :
    select s 0 = none := by
  obtain ⟨-, -, -, hsel⟩ := (isDynamicRankSelectDictionary_iff _ _ _ _ _).1 h
  cases hs : select s 0 with
  | none => rfl
  | some y => exact absurd ((hsel s 0 y).1 hs).2 (by omega)

/-- In a state storing `{1, 3} ⊆ Fin 4`, a dynamic rank/select dictionary answers rank `1` at
`2` and selects `3` at `2`; after inserting `2`, it selects `2` at `2`. -/
example {σ : Type*} (keys : σ → Finset (Fin 4)) (insertKey deleteKey : σ → Fin 4 → σ)
    (rank : σ → Fin 4 → ℕ) (select : σ → ℕ → Option (Fin 4))
    (h : IsDynamicRankSelectDictionary keys insertKey deleteKey rank select) (s : σ)
    (hs : keys s = {1, 3}) :
    rank s 2 = 1 ∧ select s 2 = some 3 ∧ select (insertKey s 2) 2 = some 2 := by
  obtain ⟨hins, -, hrank, hsel⟩ := (isDynamicRankSelectDictionary_iff _ _ _ _ _).1 h
  have hs' : keys (insertKey s 2) = {1, 2, 3} := by
    rw [hins s 2 (by rw [hs]; decide), hs]
    decide
  refine ⟨by rw [hrank, hs]; decide, (hsel s 2 3).2 ⟨by rw [hs]; decide, by rw [hs]; decide⟩,
    (hsel _ 2 2).2 ⟨by rw [hs']; decide, by rw [hs']; decide⟩⟩

end Cslib.Algorithms.Lean.DynamicRankSelect
