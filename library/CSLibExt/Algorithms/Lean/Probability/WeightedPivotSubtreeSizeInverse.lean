/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Pivot rates from incomplete aggregate subtree-size observations -/

@[expose] public section
namespace PivotSize
open Finset

/-- **A tag’s mean subtree size sums its interval winning shares.**
On finitely many tags, independent exponential priorities use the smaller clock first. A tag is
ancestor
of another precisely when it is first on their closed intervening interval. The
interval includes both endpoints; its share includes the tag itself as a descendant.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite random choices.
The aggregate pivot reading is local. Defined here. -/
def mean {I : Type*} [LinearOrder I] [Fintype I] (w : I → ℚ) (i : I) :=
  ∑ j : I,w i/(∑ k ∈ univ.filter (fun k => min i j≤k ∧ k≤max i j),w k)

/-- **One missing tag mean does not hide relative pivot rates, even without pairwise data.**
Weights on a finite nonempty ordered key set are strictly positive. Suppose the
two laws give equal mean subtree sizes at every measured tag. Unless the weights
are proportional, every measured tag has its rate ratio strictly bracketed by
ratios at unmeasured tags. In particular, omitting one arbitrary tag still leaves
only global rescaling. No individual ancestor probability is needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random choices. The
missing-mean identifiability result is local. Proved here. -/
theorem inverse {I : Type*} [LinearOrder I] [Fintype I] [Nonempty I] (w v : I → ℚ)
    (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i) (probe : I → Prop) :
    let prop := ∃ c : ℚ,0<c ∧ ∀ i,w i=c*v i
    ((∀ i,probe i → mean w i=mean v i) → ¬prop → ∀ i,probe i →
      ∃ lo hi,¬probe lo ∧ ¬probe hi ∧ w lo/v lo<w i/v i ∧ w i/v i<w hi/v hi) ∧
      (∀ miss,((∀ i,i≠miss → mean w i=mean v i) ↔ prop)) := by
  classical
  intro prop
  let S := fun i j : I => univ.filter (fun k => min i j≤k ∧ k≤max i j)
  have site i j : i ∈ S i j ∧ j ∈ S i j := by simp [S]
  let M := fun i j (f : I → ℚ) => ∑ k ∈ S i j,f k
  have pos i j f (p : ∀ k,0<f k) : 0<M i j f := sum_pos' (fun k _ => (p k).le) ⟨i,(site ..).1,p i⟩
  have extreme (a b : I → ℚ) (pa : ∀ i,0<a i) (pb : ∀ i,0<b i) i
      (top : ∀ j,a j/b j≤a i/b i) (eq : mean a i=mean b i) : ∀ j,a j/b j=a i/b i := by
    let r := a i/b i; have ri : a i=r*b i := by exact (div_mul_cancel₀ _ (pb i).ne').symm
    have le k : a k≤r*b k := (div_le_iff₀ (pb k)).mp (top k)
    have bound j : M i j a≤r*M i j b := by
      dsimp only [M]; rw [mul_sum]; exact sum_le_sum (fun k _ => le k)
    have ge j : b i/M i j b≤a i/M i j a := by
      apply (div_le_div_iff₀ (pos _ _ _ pb) (pos _ _ _ pa)).2
      rw [ri]; nlinarith [mul_le_mul_of_nonneg_left (bound j) (pb i).le]
    intro j; by_contra ne
    have less : a j<r*b j := (div_lt_iff₀ (pb j)).mp (lt_of_le_of_ne (top j) ne)
    have strict : M i j a<r*M i j b := by
      dsimp only [M]; rw [mul_sum]; exact sum_lt_sum (fun k _ => le k) ⟨j,(site ..).2,less⟩
    have s : b i/M i j b<a i/M i j a := by
      apply (div_lt_div_iff₀ (pos _ _ _ pb) (pos _ _ _ pa)).2
      rw [ri]; nlinarith [mul_lt_mul_of_pos_left strict (pb i)]
    exact (ne_of_lt (sum_lt_sum (fun z _ => ge z) ⟨j,mem_univ _,s⟩)) eq.symm
  have effect (probe : I → Prop) (obs : ∀ i,probe i → mean w i=mean v i) (notp : ¬prop) :
      ∀ i,probe i → ∃ lo hi,¬probe lo ∧ ¬probe hi ∧ w lo/v lo<w i/v i ∧ w i/v i<w hi/v hi := by
    obtain ⟨hi,_,top⟩ := exists_max_image univ (fun i => w i/v i) univ_nonempty
    obtain ⟨lo,_,bot⟩ := exists_max_image univ (fun i => v i/w i) univ_nonempty
    have high := fun j => top j (mem_univ _); have low := fun j => bot j (mem_univ _)
    have varying (i : I) : ¬∀ j,w j/v j=w i/v i := fun h => notp
      ⟨_,div_pos (pw i) (pv i),fun j => (div_eq_iff (pv j).ne').mp (h j)⟩
    have var' (i : I) : ¬∀ j,v j/w j=v i/w i := by
      intro h; apply varying i; intro j
      exact (div_eq_div_iff (pv j).ne' (pv i).ne').2 (by
        have e := (div_eq_div_iff (pw j).ne' (pw i).ne').1 (h j); linarith)
    have nh : ¬probe hi := fun h => varying hi (extreme w v pw pv hi high (obs hi h))
    have nl : ¬probe lo := fun h => var' lo (extreme v w pv pw lo low (obs lo h).symm)
    intro i m; refine ⟨lo,hi,nl,nh,?_,?_⟩
    · have b := low i; have ne : v i/w i≠v lo/w lo := by
        intro e; exact var' i (extreme v w pv pw i (fun j => (low j).trans e.ge) (obs i m).symm)
      exact (div_lt_div_iff₀ (pv lo) (pv i)).2 (by
        have h := (div_lt_div_iff₀ (pw i) (pw lo)).1 (lt_of_le_of_ne b ne); linarith)
    · exact lt_of_le_of_ne (high i) (fun e => varying i
        (extreme w v pw pv i (fun j => (high j).trans e.ge) (obs i m)))
  refine ⟨effect probe,?_⟩; intro miss; constructor
  · intro obs; by_contra np; by_cases all : ∀ i,i=miss
    · exact np ⟨_,div_pos (pw miss) (pv miss),by
        intro i; rw [all i]; exact (div_mul_cancel₀ _ (pv miss).ne').symm⟩
    · obtain ⟨i,im⟩ := Classical.not_forall.mp all
      obtain ⟨lo,hi,ln,hn,l,h⟩ := effect (fun j => j≠miss) obs np i im
      have el : lo=miss := not_not.mp ln; have eh : hi=miss := not_not.mp hn
      rw [el] at l; rw [eh] at h; linarith
  · rintro ⟨c,cp,h⟩ i _; apply sum_congr rfl; intro j _
    rw [h i]; simp_rw [h]; rw [←mul_sum]; exact mul_div_mul_left _ _ cp.ne'

end PivotSize
