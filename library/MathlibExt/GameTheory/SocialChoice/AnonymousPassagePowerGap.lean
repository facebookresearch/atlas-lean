/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Anonymous turnout counts need not identify the most pivotal shareholder -/

@[expose] public section
namespace MathlibExt.GameTheory.AnonymousPassagePowerGap
open Finset

/-- **Passing coalitions in a turnout-size register.** A finite voter roster $V$
has nonnegative integer weights $w$ and a fixed integer quota $q$. A motion passes
when the combined weight of its yes voters is at least the quota. For a nonnegative
integer $r$ record all passing subsets of size $r$; their count is the public datum.
This register does not identify the voters in any particular coalition.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns collective
decisions. The anonymous size register for weighted yes votes is defined here. -/
def passes (V : Finset ℕ) (w : ℕ → ℕ) (q r : ℕ) :=
  (V.powersetCard r).filter (fun S => q≤∑ i ∈ S, w i)

/-- **Turnout-size totals can hide an arbitrarily large gap in pivotal reach.**
 For every integer $k≥3$ there are two positive-integer-weight rules on the
same finite roster, with respective quotas eight and nine. They agree in the number
of passing coalitions at every turnout size. No singleton passes. In the first rule
no voter can turn more than $k-1$ distinct other single yes votes into passing pairs.
In the second a single voter can do so for exactly $\binom{k}{2}$ others. Thus even
observing every anonymous attendance level does not bound their ratio by a constant.
Pair success here tests adding the named voter to an existing one-person coalition.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, gives the aggregation
context. The two rules and the gap in pivotal reach are constructed here. -/
theorem registers (k : ℕ) (many : 3 ≤ k) :
    ∃ V : Finset ℕ,∃ a b : ℕ → ℕ, (∀ i ∈ V, 0<a i ∧ 0<b i) ∧
      (∀ r, (passes V a 8 r).card=(passes V b 9 r).card) ∧
      (∀ i ∈ V, a i<8 ∧ b i<9) ∧
      (∀ i ∈ V, (V.filter (fun j => j≠i ∧ 8≤a i + a j)).card≤k - 1) ∧
      ∃ i ∈ V, (V.filter (fun j => j≠i ∧ 9≤b i + b j)).card=k.choose 2 := by
  classical
  let M := k.choose 2; let o := M + k; let V := range (o + 1)
  let a := fun i : ℕ => if i < k then 4 else 3
  let b := fun i : ℕ => if i=o then 5 else if i < M then 4 else 3
  have kv : range k ⊆ V := by intro i hi; dsimp [V, o]; simp only [mem_range] at hi ⊢; omega
  have ov : o ∈ V := by simp [V]
  have om : M≤o := by dsimp [o]; omega
  have leaf t (lt : t<M) : t ∈ V ∧ t≠o := by dsimp [V]; simp only [mem_range]; omega
  have ac i j : 8≤a i + a j ↔ i < k ∧ j < k := by dsimp [a]; split_ifs <;> omega
  have bc i j (ne : i≠j) : 9≤b i + b j ↔ (i=o ∧ j < M) ∨ (j=o ∧ i < M) := by
    dsimp [b]; split_ifs <;> omega
  have A : passes V a 8 2=(range k).powersetCard 2 := by
    ext S; simp only [passes, mem_filter, mem_powersetCard]; constructor
    · rintro ⟨⟨_, sz⟩, w⟩; obtain ⟨i, j, ne, rfl⟩ := card_eq_two.1 sz
      have win : 8≤a i + a j := by simpa [ne] using w
      have hh := (ac i j).1 win; refine ⟨?_, sz⟩
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl <;> apply mem_range.mpr <;> tauto
    · rintro ⟨sub, sz⟩; refine ⟨⟨sub.trans kv, sz⟩, ?_⟩; obtain ⟨i, j, ne, rfl⟩ := card_eq_two.1 sz
      have win := (ac i j).2 ⟨mem_range.mp (sub (by simp)), mem_range.mp (sub (by simp))⟩
      simpa [ne] using win
  let pair := fun t : ℕ => ({o, t} : Finset ℕ)
  have B : passes V b 9 2=(range M).image pair := by
    ext S; simp only [passes, mem_filter, mem_powersetCard, mem_image, mem_range]; constructor
    · rintro ⟨⟨_, sz⟩, w⟩; obtain ⟨i, j, ne, rfl⟩ := card_eq_two.1 sz
      have win : 9≤b i + b j := by simpa [ne] using w
      rcases (bc i j ne).1 win with ⟨rfl, jj⟩|⟨rfl, ii⟩
      · exact ⟨_, jj, rfl⟩
      · exact ⟨_, ii, pair_comm ..⟩
    · rintro ⟨t, lt, rfl⟩; obtain ⟨tv, ne⟩ := leaf t lt; dsimp [pair]
      refine ⟨⟨?_, by simp [ne.symm]⟩, ?_⟩
      · intro j hj; simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl|rfl <;> assumption
      · simpa [ne.symm] using (bc o t ne.symm).2 (Or.inl ⟨rfl, lt⟩)
  have inj : Set.InjOn pair (range M) := by
    intro i hi j hj eq; have h : i ∈ pair j := eq ▸ (by simp [pair]); simp [pair] at h
    exact h.resolve_left (leaf _ (mem_range.mp hi)).2
  have low (w : ℕ → ℕ) (S : Finset ℕ) (h : ∀ i, 3≤w i) : 3 * S.card≤∑ i ∈ S, w i := by
    simpa [mul_comm] using (sum_le_sum (s := S) (fun i _ => h i))
  have high (w : ℕ → ℕ) (S : Finset ℕ) (h : ∀ i, w i≤5) : (∑ i ∈ S, w i)≤5 * S.card := by
    simpa [mul_comm] using (sum_le_sum (s := S) (fun i _ => h i))
  refine ⟨V, a, b, ?_, ?_, ?_, ?_, o, ov, ?_⟩
  · intro i _; dsimp [a, b]; split_ifs <;> decide
  · intro r; rcases lt_trichotomy r 2 with l|e|g
    · congr 1; ext S; simp only [passes, mem_filter, mem_powersetCard]
      constructor <;> rintro ⟨⟨_, sz⟩, pass⟩
      · have v := high a S (by intro i; dsimp [a]; split_ifs <;> decide); omega
      · have v := high b S (by intro i; dsimp [b]; split_ifs <;> decide); omega
    · subst r; rw [A, B, card_image_of_injOn inj, card_range, card_powersetCard, card_range]
    · congr 1; ext S; simp only [passes, mem_filter, mem_powersetCard]
      constructor <;> rintro ⟨⟨sub, sz⟩, _⟩ <;>
        refine ⟨⟨sub, sz⟩, ?_⟩
      · have v := low b S (by intro i; dsimp [b]; split_ifs <;> decide); omega
      · have v := low a S (by intro i; dsimp [a]; split_ifs <;> decide); omega
  · intro i _; dsimp [a, b]; split_ifs <;> decide
  · intro i _; by_cases hk : i < k
    · have eq : V.filter (fun j => j≠i ∧ 8≤a i + a j)=(range k).erase i := by
        ext j; simp only [mem_filter, mem_erase, mem_range, ac]; constructor
        · rintro ⟨_, ne, _, h⟩; exact ⟨ne, h⟩
        · rintro ⟨ne, h⟩; exact ⟨kv (mem_range.mpr h), ne, hk, h⟩
      rw [eq, card_erase_of_mem (mem_range.mpr hk), card_range]
    · have eq : V.filter (fun j => j≠i ∧ 8≤a i + a j)=∅ := by ext j; simp [ac, hk]
      simp [eq]
  · have eq : V.filter (fun j => j≠o ∧ 9≤b o + b j)=range M := by
      ext j; simp only [mem_filter, mem_range]; constructor
      · rintro ⟨_, ne, h⟩; rcases (bc o j ne.symm).1 h with a|a <;> omega
      · intro lt; have h := leaf j lt; exact ⟨h.1, h.2, (bc o j h.2.symm).2 (Or.inl ⟨rfl, lt⟩)⟩
    rw [eq, card_range]

end MathlibExt.GameTheory.AnonymousPassagePowerGap
