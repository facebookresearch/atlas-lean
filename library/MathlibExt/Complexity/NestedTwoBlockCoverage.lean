/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Shortest intervals for two uniform blocks have a nested choice at or below the gap limit.**
The dense and sparse blocks have masses $0<P<Q$ and widths per unit mass $0<a<b$. The empty
space between them has length $g$. At mass $m$, let $x$ be the amount collected on the
dense block. A shortest realization of that split can be chosen to touch the gap from
each occupied side, so its width is $ax+b(m-x)$ plus $g$ if both amounts are positive.
Simultaneous optimal choices with both captured amounts nondecreasing exist exactly when the gap is
no wider than the saving from collecting the whole dense block rather than sparse mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses a uniform draw on the unit interval. The
shortest-interval nesting criterion for two separated constant-density blocks is proved here. -/
theorem nested_two_block_coverage (a b g P Q : ℝ) (ab : a < b) (ng : 0 ≤ g) (pP : 0 < P)
    (pq : P < Q) :
    let ok := fun m x : ℝ => x∈Icc (0:ℝ) P ∧ m-x∈Icc (0:ℝ) Q
    let width := fun m x : ℝ => a*x+b*(m-x)+(if 0<x ∧ x<m then g else 0)
    let win := fun m x : ℝ => ok m x ∧ ∀ y,ok m y → width m x≤width m y
    (∃ x : ℝ → ℝ,(∀ m∈Icc (0:ℝ) (P+Q),win m (x m)) ∧
        MonotoneOn x (Icc (0:ℝ) (P+Q)) ∧ MonotoneOn (fun m => m-x m) (Icc (0:ℝ) (P+Q))) ↔
      g≤(b-a)*P := by
  intro ok width win
  have low {m x : ℝ} (bound : m∈Icc (0:ℝ) P) (h : win m x) : x=m := by
    have test := h.2 m (show ok m m by exact ⟨bound,by simp [pq.le.trans' pP.le]⟩)
    have le := h.1.2.1; apply le_antisymm (by linarith only [le]); by_contra! lt
    dsimp only [width] at test; rw [ite_eq_right (by simp : ¬(0<m ∧ m<m))] at test
    have save := mul_pos (sub_pos.mpr ab) (sub_pos.mpr lt)
    split at test <;> linarith only [test,save,ng]
  have dense m (hm : m∈Icc (0:ℝ) (P+Q)) : ok m (min m P) := by
    rcases le_total m P with l|r
    · rw [min_eq_left l]; exact ⟨⟨hm.1,l⟩,by simp [(pP.trans pq).le]⟩
    · rw [min_eq_right r]; exact ⟨⟨pP.le,le_rfl⟩,sub_nonneg.mpr r,by linarith only [hm.2]⟩
  constructor
  · rintro ⟨x,win,mono,_⟩; by_contra! too
    have pp : P∈Icc (0:ℝ) (P+Q) := ⟨pP.le,by linarith only [pP,pq]⟩
    have qq : Q∈Icc (0:ℝ) (P+Q) := ⟨(pP.trans pq).le,by linarith only [pP]⟩
    have atP : x P=P := low ⟨pP.le,le_rfl⟩ (win P pp)
    have atQ := mono pp qq pq.le; rw [atP] at atQ
    have same : x Q=P := le_antisymm (win Q qq).1.1.2 atQ
    have test := (win Q qq).2 0 (show ok Q 0 by simp [ok,pP.le,(pP.trans pq).le])
    rw [same] at test; dsimp only [width] at test
    rw [ite_eq_left ⟨pP,pq⟩,ite_eq_right (by simp : ¬(0<(0:ℝ) ∧ 0<Q))] at test
    linarith only [test,too]
  · intro gap; refine ⟨fun m => min m P,?_,fun _ _ _ _ h => min_le_min_right _ h,?_⟩
    · intro m hm; refine ⟨dense m hm,fun y hy => ?_⟩
      change width m (min m P)≤width m y
      have yp := hy.1; have rest := hy.2; have ym : y≤m := by linarith only [rest.1]
      rcases le_or_gt m P with l|r
      · rw [min_eq_left l]; dsimp only [width]; rw [ite_eq_right (by simp : ¬(0<m ∧ m<m))]
        have s := mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr ym)
        split <;> linarith only [s,ng]
      · rw [min_eq_right r.le]; dsimp only [width]; rw [ite_eq_left ⟨pP,r⟩]
        by_cases zero : y=0
        · subst y; rw [ite_eq_right (by simp : ¬(0<(0:ℝ) ∧ 0<m))]; linarith only [gap]
        · rw [ite_eq_left ⟨lt_of_le_of_ne yp.1 (Ne.symm zero),yp.2.trans_lt r⟩]
          nlinarith only [mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr yp.2)]
    · intro x hx y hy h; dsimp only; rcases le_or_gt y P with l|r
      · rw [min_eq_left l,min_eq_left (h.trans l)]; simp
      · rw [min_eq_right r.le]; rcases le_or_gt x P with l|k
        · rw [min_eq_left l]; linarith only [r]
        · rw [min_eq_right k.le]; linarith only [h]

end MathlibExt.Probability
