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
open Finset
open scoped BigOperators

/-- **When coordinate overlaps fail to multiply for a whole block.** For two finite products of
strictly positive laws on finite alphabets, the common mass of the two block laws is at least the
product of their coordinatewise common masses. Equality holds exactly when at most one pair of
coordinate laws differs. In particular independent maximal couplings do not maximize whole-block
agreement if two different coordinates each have distinct marginals in the two laws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about total variation of finite cube
laws. The strict product-overlap criterion is proved here. -/
theorem product_overlap_strictness {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (p q : I → X → ℝ) (pp : ∀ i x, 0 < p i x) (pq : ∀ i x, 0 < q i x)
    (wp : ∀ i, (∑ x, p i x) = 1) (wq : ∀ i, (∑ x, q i x) = 1) :
    let block := ∑ x : I → X,min (∏ i,p i (x i)) (∏ i,q i (x i))
    let coord := ∏ i,∑ x,min (p i x) (q i x)
    coord≤block ∧ (coord=block ↔ ∀ i j,p i≠q i → p j≠q j → i=j) := by
  classical
  intro block coord
  let a := fun (x : I → X) => ∏ i,min (p i (x i)) (q i (x i))
  let b := fun (x : I → X) => min (∏ i,p i (x i)) (∏ i,q i (x i))
  have prodEq : coord=∑ x,a x := Fintype.prod_sum ..
  have both x : a x≤b x := le_min
    (prod_le_prod₀ (fun i _ => (lt_min (pp ..) (pq ..)).le) (fun i _ => min_le_left ..))
    (prod_le_prod₀ (fun i _ => (lt_min (pp ..) (pq ..)).le) (fun i _ => min_le_right ..))
  have le i (ne : p i≠q i) : ∃ x,p i x<q i x := by
    by_contra! no; apply ne; funext x; apply le_antisymm _ (no x)
    by_contra! bad
    have h := sum_lt_sum (s := univ) (fun j _ => no j) ⟨x,mem_univ _,bad⟩
    linarith only [h,wp i,wq i]
  have gt i (ne : p i≠q i) : ∃ x,q i x<p i x := by
    by_contra! no; apply ne; funext x; apply le_antisymm (no x) _; by_contra! bad
    have h := sum_lt_sum (s := univ) (fun j _ => no j) ⟨x,mem_univ _,bad⟩
    linarith only [h,wp i,wq i]
  rw [prodEq]; change (∑ x,a x)≤∑ x,b x ∧ _
  refine ⟨sum_le_sum (fun x _ => both x),⟨?_,?_⟩⟩
  · intro eq i j di dj; by_contra ne
    obtain ⟨s,hs⟩ := gt i di; obtain ⟨t,ht⟩ := le j dj
    let x := Function.update (fun _ : I => s) j t
    have xi : x i=s := Function.update_of_ne ne ..; have xj : x j=t := Function.update_self ..
    have lo : a x<b x := by
      apply lt_min
      · apply prod_lt_prod₀ (fun k _ => lt_min (pp ..) (pq ..)) (fun k _ => min_le_left ..)
        exact ⟨i,mem_univ _,by rw [xi,min_eq_right hs.le]; exact hs⟩
      · apply prod_lt_prod₀ (fun k _ => lt_min (pp ..) (pq ..)) (fun k _ => min_le_right ..)
        exact ⟨j,mem_univ _,by rw [xj,min_eq_left ht.le]; exact ht⟩
    exact (sum_lt_sum (fun k _ => both k) ⟨x,mem_univ _,lo⟩).ne eq
  · intro unique; apply sum_congr rfl; intro x _
    by_cases all : ∀ i,p i (x i)≤q i (x i)
    · dsimp only [a,b]; simp only [min_eq_left (all _),min_eq_left (prod_le_prod₀
        (fun i _ => (pp ..).le) (fun i _ => all i))]
    · push Not at all; obtain ⟨i,hi⟩ := all
      have di : p i≠q i := fun e => hi.ne' (congrFun e _)
      have rev j : q j (x j)≤p j (x j) := by
        by_contra! less; have dj : p j≠q j := fun e => less.ne (congrFun e _)
        obtain rfl := unique i j di dj; exact hi.not_ge less.le
      dsimp only [a,b]; simp only [min_eq_right (rev _),min_eq_right (prod_le_prod₀
        (fun i _ => (pq ..).le) (fun i _ => rev i))]

end MathlibExt.Probability
