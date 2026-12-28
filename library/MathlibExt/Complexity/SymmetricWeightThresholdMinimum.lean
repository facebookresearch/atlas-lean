/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Adjacent layer jumps count the weight thresholds a symmetric score needs.**
Let $h(j)$ be the value on inputs with exactly $j$ true bits. In an expansion in the
constant and the steps $1_{j>i}$, the constant and every weight are forced: they are
$h(0)$ and the successive differences. A cutoff budget suffices exactly when it covers all
nonzero differences. This minimality concerns Hamming-weight cutoffs only.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.12(a), p. 135, asks for a representation of symmetric sign
functions by linear thresholds and a constant. The unique step coefficients for arbitrary real
layer values and the minimum number of distinct Hamming-weight cutoffs in a weighted
representation are proved here; the minimum is only among such cutoffs, not all threshold gates. -/
theorem symmetric_weight_threshold_minimum {n : ℕ} (h : ℕ → ℝ) :
    let wt := fun x : BoolCube n => (univ.filter (fun i => x i=true)).card
    let g := fun i : Fin n => h (i.val+1)-h i.val
    let rep := fun (c : ℝ) (w : Fin n → ℝ) => ∀ x : BoolCube n,
      h (wt x)=c+∑ i : Fin n,if i.val < wt x then w i else 0
    (∀ c w,rep c w ↔ c=h 0 ∧ w=g) ∧ ∀ k : ℕ,
      (∃ (B : Finset (Fin n)) (c : ℝ) (w : Fin n → ℝ),B.card≤k ∧ (∀ i,i∉B → w i=0) ∧ rep c w) ↔
        (univ.filter (fun i => g i≠0)).card≤k := by
  classical
  intro wt g rep
  let cut := fun (w : Fin n → ℝ) (j : ℕ) => ∑ i : Fin n,if i.val < j then w i else 0
  have succ w (i : Fin n) : cut w (i.val+1)=cut w i.val+w i := by
    have step (j : Fin n) : (if j.val < i.val + 1 then w j else 0)=
        (if j.val < i.val then w j else 0)+(if j=i then w j else 0) := by
      by_cases e : j=i
      · simp [e]
      · have ne : j.val≠i.val := fun h => e (Fin.ext h)
        by_cases l : j.val < i.val
        · simp [e,l,show j.val < i.val+1 by omega]
        · simp [e,l,show ¬j.val < i.val+1 by omega]
    dsimp only [cut]; simp_rw [step,sum_add_distrib]; simp
  have surj j (hj : j≤n) : ∃ x,wt x=j := by
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hj)
    exact ⟨fun i => decide (i∈S),by simpa [wt] using hs⟩
  have iff c w : rep c w ↔ c=h 0 ∧ w=g := by
    constructor
    · intro eq; have e j (hj : j≤n) : h j=c+cut w j := by
        obtain ⟨x,hx⟩ := surj j hj; rw [←hx]; exact eq x
      have zero := e 0 (Nat.zero_le _); simp [cut] at zero
      refine ⟨zero.symm,?_⟩; funext i
      have s := e (i.val+1) i.isLt; rw [succ] at s
      dsimp only [g]; linarith only [s,e i.val i.isLt.le]
    · rintro ⟨rfl,rfl⟩; have eq j (hj : j≤n) : h j=h 0+cut g j := by
        induction j with
        | zero => simp [cut]
        | succ j ih =>
          let i : Fin n := ⟨j,hj⟩
          rw [show cut g (j+1)=cut g j+g i from succ g i]
          dsimp [g,i]; linarith only [ih (by omega)]
      intro x
      exact eq _ (by dsimp [wt]; simpa using card_le_univ (univ.filter (fun i => x i=true)))
  refine ⟨iff,?_⟩; intro k; constructor
  · rintro ⟨B,c,w,size,out,ok⟩; obtain ⟨_,rfl⟩ := (iff c w).mp ok
    exact (card_le_card (fun i hi => by
      by_contra e; exact (mem_filter.mp hi).2 (out i e))).trans size
  · intro size; exact ⟨_,h 0,g,size,fun i e => by simpa using e,(iff ..).mpr ⟨rfl,rfl⟩⟩

end BooleanCube
