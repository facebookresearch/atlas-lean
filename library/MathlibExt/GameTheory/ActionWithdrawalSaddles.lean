/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LocalPureSaddle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Pure saddle points after withdrawing actions -/

@[expose] public section
namespace MathlibExt.GameTheory.ActionWithdrawalSaddles
open Finset

private theorem pure_iff {I J : Type*} (A : I → J → ℝ) (S : Finset I) (T : Finset J) (i : I)
    (j : J) : LocalPureSaddle.Pure A S T i j ↔
      i ∈ S ∧ j ∈ T ∧ (∀ k ∈ S, A k j ≤ A i j) ∧ ∀ l ∈ T, A i j ≤ A i l :=
  ⟨fun ⟨hi, hj, h⟩ => ⟨hi, hj, fun k hk => h j hj k hk, fun l hl => h l hl i hi⟩,
    fun ⟨hi, hj, hS, hT⟩ => ⟨hi, hj, fun l hl k hk => (hS k hk).trans (hT l hl)⟩⟩

private theorem slices {I : Type*} [Fintype I] [DecidableEq I] (i : I) (P : I → Prop)
    [DecidablePred P] (hi : P i) (s : ℕ) :
    let pool := univ.filter fun k => k ≠ i ∧ P k
    ∃ F : Finset (Finset I), (∀ S, S ∈ F ↔ S.card=s + 1 ∧ i ∈ S ∧ ∀ k ∈ S, P k) ∧
      F.card=pool.card.choose s := by
  classical
  intro pool
  let X := pool.powersetCard s
  have absent S (h : S ∈ X) : i ∉ S :=
    fun m => (mem_filter.mp ((mem_powersetCard.mp h).1 m)).2.1 rfl
  refine ⟨X.image (insert i), ?_, ?_⟩
  · intro S; constructor
    · intro h; obtain ⟨V, hV, rfl⟩ := mem_image.mp h
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hV
      refine ⟨by rw [card_insert_of_notMem (absent _ hV), sz], mem_insert_self .., ?_⟩
      intro k hk; rcases mem_insert.mp hk with rfl|v
      · exact hi
      · exact (mem_filter.mp (sub v)).2.2
    · rintro ⟨sz, m, ok⟩; apply mem_image.mpr
      refine ⟨S.erase i, mem_powersetCard.mpr ⟨?_, ?_⟩, insert_erase m⟩
      · intro k hk; obtain ⟨ne, v⟩ := mem_erase.mp hk; exact mem_filter.mpr ⟨mem_univ _, ne, ok k v⟩
      · rw [card_erase_of_mem m, sz]; omega
  · rw [card_image_of_injOn, card_powersetCard]; intro S hs T ht eq
    have e := congrArg (fun V : Finset I => V.erase i) eq
    simpa [erase_insert (absent S hs), erase_insert (absent T ht)] using e

/-- **Number of row and column slates admitting a pure saddle.** All matrix entries are
distinct. The row player maximizes and the column player minimizes the entry. Retain $s+1$
rows and $t+1$ columns. A retained cell is a saddle when its payoff is maximal down its
retained column and minimal across its retained row; actions outside the two retained sets
are not available as deviations. For cell $(i,j)$ let $r$ be the number of
other rows paying at most its value in column $j$, and $c$ the number of other columns
paying at least its value in row $i$. The number of pairs of slates admitting a saddle
is the sum over cells of $\binom r s\binom c t$. Slates are sets, not ordered lists.
An oversized slate contributes no possibilities; a one-row, one-column slate always works.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.4.1, p. 38, specifies the saddle
orientation. The census under action withdrawals is proved here. -/
theorem census {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → J → ℝ) (distinct : Function.Injective (fun e : I × J => A e.1 e.2)) (s t : ℕ) :
    let r := fun i j => (univ.filter fun k => k ≠ i ∧ A k j ≤ A i j).card
    let c := fun i j => (univ.filter fun l => l ≠ j ∧ A i j ≤ A i l).card
    ∃ F : Finset (Finset I × Finset J),
      (∀ S T, (S, T) ∈ F ↔ S.card=s + 1 ∧ T.card=t + 1 ∧ ∃ i j, LocalPureSaddle.Pure A S T i j) ∧
      F.card=∑ i,∑ j, (r i j).choose s * (c i j).choose t := by
  classical
  intro r c
  choose R hr cr using fun (e : I × J) => slices e.1 (fun k => A k e.2 ≤ A e.1 e.2) le_rfl s
  choose C hc cc using fun (e : I × J) => slices e.2 (fun k => A e.1 e.2 ≤ A e.1 k) le_rfl t
  let E := fun e => (R e) ×ˢ (C e)
  have mem (e : I × J) S T : (S, T) ∈ E e ↔ S.card=s + 1 ∧ T.card=t + 1 ∧
      LocalPureSaddle.Pure A S T e.1 e.2 := by
    dsimp [E]; rw [mem_product, hr, hc, pure_iff]; tauto
  refine ⟨univ.biUnion E, ?_, ?_⟩
  · intro S T; simp only [mem_biUnion, mem_univ, true_and, mem]; constructor
    · rintro ⟨⟨i, j⟩, sz, st, h⟩; exact ⟨sz, st, i, j, h⟩
    · rintro ⟨sz, st, i, j, h⟩; exact ⟨(i, j), sz, st, h⟩
  · rw [card_biUnion]; swap
    · intro e _ f _ ne; apply disjoint_left.mpr; rintro ⟨S, T⟩ he hf
      obtain ⟨ei, ej, ec, er⟩ := (pure_iff ..).1 ((mem e S T).1 he).2.2
      obtain ⟨fi, fj, fc, fr⟩ := (pure_iff ..).1 ((mem f S T).1 hf).2.2
      exact ne (distinct (le_antisymm ((er _ fj).trans (fc _ ei)) ((fr _ ej).trans (ec _ fi))))
    dsimp only [E]; simp_rw [card_product, cr, cc]; rw [Fintype.sum_prod_type]

end MathlibExt.GameTheory.ActionWithdrawalSaddles
