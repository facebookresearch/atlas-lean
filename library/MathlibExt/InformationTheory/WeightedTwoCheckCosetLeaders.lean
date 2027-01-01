/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# All cheapest positive-weight repairs for two parity checks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, parity checks and error correction, pp. 161–162. Vadhan discusses decoding with parity
checks. The exact weighted leader classification for two overlapping checks is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.WeightedTwoCheckCosetLeaders
open Finset

/-- **The two-check syndrome with both bits set.** The three edit sets belong to
separate blocks, exclusive to the first check, exclusive to the second, and common to
both. The zero column need not be represented because a positive-cost zero-column edit
cannot improve any repair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, parity checks and error correction, pp. 161–162. Vadhan discusses parity checks on
corrupted symbols. The two-check feasible repair predicate is defined here. -/
def feasible {I J K : Type*} (A : Finset I) (B : Finset J) (C : Finset K) :=
  (A.card+C.card)%2=1 ∧ (B.card+C.card)%2=1

private theorem price {I : Type*} (w : I → ℝ) (a : I) (low : ∀ i, w a ≤ w i)
    (pos : ∀ i, 0 < w i) (S : Finset I) (ne : S.Nonempty) :
    w a ≤ ∑ i∈S,w i := by
  classical
  obtain ⟨i,hi⟩ := ne; exact (low i).trans (single_le_sum (fun k _ ↦ (pos k).le) hi)

private theorem exactPrice {I : Type*} (w : I → ℝ) (a : I) (low : ∀ i, w a ≤ w i)
    (pos : ∀ i, 0 < w i) (S : Finset I) (ne : S.Nonempty) (hit : ∑ i ∈ S, w i = w a) :
    ∃ i,S={i} ∧ w i=w a := by
  classical
  obtain ⟨i,hi⟩ := ne; refine ⟨i,?_,?_⟩
  · ext j; constructor
    · intro hj; by_contra h; have ji : j≠i := by simpa using h
      have lt := single_lt_sum (f := w) ji hi hj (pos j) (fun k _ _ ↦ (pos k).le)
      linarith only [lt,low i,hit]
    · intro h; simpa only [mem_singleton.mp h] using hi
  · have le := single_le_sum (f := w) (fun k _ ↦ (pos k).le) hi; linarith only [le,low i,hit]

private theorem emptyOfCost {T : Type*} (g : T → ℝ) (p : ∀ i, 0 < g i) (S : Finset T)
    (le : ∑ i ∈ S, g i ≤ 0) : S=∅ := by
  by_contra n; exact (sum_pos (fun i _ ↦ p i) (nonempty_iff_ne_empty.mpr n)).not_ge le

/-- **All least-cost repairs are cheapest shared singletons or cheapest exclusive pairs.**
Each of the three column classes is nonempty with strictly positive site costs and a
specified minimum-cost site. For the syndrome with both bits set, the least bill is the
smaller of the shared minimum and the sum of the two exclusive minima. The stated
patterns describe every minimizer, including equality of those two bills and arbitrary
multiplicity of the least site price in each class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, parity checks and error correction, pp. 161–162. Vadhan uses parity checks to locate and
correct errors. The weighted minimum and full equality cases for two-check repairs are proved
here. -/
theorem leaders {I J K : Type*}
    (u : I → ℝ) (v : J → ℝ) (w : K → ℝ) (i : I) (j : J) (k : K)
    (up : ∀ a, 0 < u a) (vp : ∀ b, 0 < v b) (wp : ∀ c, 0 < w c)
    (um : ∀ a, u i ≤ u a) (vm : ∀ b, v j ≤ v b) (wm : ∀ c, w k ≤ w c) :
    let cost := fun (A : Finset I) (B : Finset J) (C : Finset K) ↦
      (∑ a∈A,u a)+(∑ b∈B,v b)+∑ c∈C,w c
    let m := min (u i+v j) (w k)
    IsLeast {z : ℝ | ∃ A B C,feasible A B C ∧ cost A B C=z} m ∧
      ∀ A B C,feasible A B C → (cost A B C=m ↔
        (A=∅ ∧ B=∅ ∧ ∃ c,C={c} ∧ w c=m) ∨
        (C=∅ ∧ ∃ a b,A={a} ∧ B={b} ∧ u a+v b=m)) := by
  classical
  intro cost m
  have le₁ : m≤u i+v j := min_le_left ..; have le₂ : m≤w k := min_le_right ..
  have req (A : Finset I) (B : Finset J) (h : feasible A B (∅ : Finset K)) :
      A.Nonempty ∧ B.Nonempty := by
    dsimp [feasible] at h
    constructor <;> apply nonempty_iff_ne_empty.mpr <;> rintro rfl <;> simp at h
  have lower A B C (h : feasible A B C) : m ≤ cost A B C := by
    dsimp only [cost]; by_cases e : C=∅
    · subst C; obtain ⟨ha,hb⟩ := req A B h; simp only [sum_empty,add_zero]
      linarith only [price u i um up A ha,price v j vm vp B hb,le₁]
    · have t := price w k wm wp C (nonempty_iff_ne_empty.mpr e)
      linarith only [le₂,t,sum_nonneg (s := A) (fun a _ ↦ (up a).le),
        sum_nonneg (s := B) (fun b _ ↦ (vp b).le)]
  refine ⟨⟨?_,fun z ⟨A,B,C,h,e⟩ ↦ e ▸ lower A B C h⟩,?_⟩
  · rcases le_total (u i+v j) (w k) with h|h
    · exact ⟨{i},{j},∅,by simp [feasible],by simp [cost,m,min_eq_left h]⟩
    · exact ⟨∅,∅,{k},by simp [feasible],by simp [cost,m,min_eq_right h]⟩
  · intro A B C h; constructor
    · intro eq; dsimp only [cost] at eq; by_cases e : C=∅
      · subst C; obtain ⟨ha,hb⟩ := req A B h; rw [sum_empty,add_zero] at eq
        have pa := price u i um up A ha; have pb := price v j vm vp B hb
        obtain ⟨a,aa,ae⟩ := exactPrice u i um up A ha (by linarith only [pb,le₁,pa,eq])
        obtain ⟨b,bb,be⟩ := exactPrice v j vm vp B hb (by linarith only [pb,le₁,pa,eq])
        exact Or.inr ⟨rfl,a,b,aa,bb,by simpa [aa,bb] using eq⟩
      · have non := nonempty_iff_ne_empty.mpr e; have lc := price w k wm wp C non
        have a := emptyOfCost u up A (by
          linarith only [eq,sum_nonneg (s := B) (fun b _ ↦ (vp b).le),le₂,lc])
        have b := emptyOfCost v vp B (by
          linarith only [eq,sum_nonneg (s := A) (fun a _ ↦ (up a).le),le₂,lc])
        subst A; subst B; simp only [sum_empty,zero_add] at eq
        obtain ⟨c,cc,_⟩ := exactPrice w k wm wp C non (by linarith only [eq,le₂,lc])
        exact Or.inl ⟨rfl,rfl,c,cc,by simpa [cc] using eq⟩
    · rintro (⟨rfl,rfl,c,rfl,hc⟩|⟨rfl,a,b,rfl,rfl,hc⟩) <;> simpa [cost] using hc

end MathlibExt.InformationTheory.WeightedTwoCheckCosetLeaders
