/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Deletion-only feasibility for capped block sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; §6.3, Definition 6.26, block sources, p. 189. Vadhan
bounds
conditional atom probabilities in a block source. The two-level criterion for retaining a
submeasure without redistribution is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DeletionOnlyBlockCapacity
open Finset

private def cost {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) (T : Finset J) :=
  ∑ j,if j∈T then 0 else p j

/-- **Capacity of a retained row under a conditional atom cap.** For a subset $T$
of columns charging each member the fractional cap $b$, the other columns contribute at
most their full original masses. Minimize the resulting upper bounds over the subsets for
which the denominator is positive. The empty subset always supplies a bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; §6.3, Definition 6.26, block sources, p. 189. Vadhan
limits
conditional atom probabilities. The cut formula for submeasure capacity is defined here. -/
noncomputable def capacity {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) (b : ℝ) :=
  let sets := (univ : Finset (Finset J)).filter (fun T ↦ (T.card:ℝ)*b<1)
  let vals := sets.image (fun T ↦ (∑ j,if j∈T then 0 else p j)/(1-(T.card:ℝ)*b))
  vals.min' (by apply Nonempty.image; exact ⟨∅,by simp [sets]⟩)

private theorem fill {I : Type*} [Fintype I] (c : I → ℝ) (nn : ∀ i, 0 ≤ c i) (t : ℝ) (pt : 0 ≤ t) :
    (∃ f : I → ℝ,(∑ i,f i)=t ∧ ∀ i,0 ≤ f i ∧ f i ≤ c i) ↔ t ≤ ∑ i,c i := by
  constructor
  · rintro ⟨f,rfl,h⟩; exact sum_le_sum (fun i _ ↦ (h i).2)
  · intro le; let S := ∑ i,c i
    by_cases z : S=0
    · have tz : t=0 := le_antisymm (le.trans_eq z) pt; subst t
      exact ⟨fun _ ↦ 0,by simp,fun i ↦ ⟨le_rfl,nn i⟩⟩
    · have ps : 0 < S := lt_of_le_of_ne (sum_nonneg fun i _ ↦ nn i) (Ne.symm z)
      refine ⟨fun i ↦ (t/S)*c i,?_,?_⟩
      · rw [← mul_sum]; exact div_mul_cancel₀ _ z
      · intro i; refine ⟨mul_nonneg (div_nonneg pt ps.le) (nn i),?_⟩
        simpa using mul_le_mul_of_nonneg_right ((div_le_one ps).mpr le) (nn i)

private theorem rowCut {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) (b t : ℝ)
    (nn : ∀ j, 0 ≤ p j) (pt : 0 ≤ t) :
    t ≤ capacity p b ↔ t ≤ ∑ j,min (p j) (b*t) := by
  classical
  let val := fun T : Finset J ↦ cost p T/(1-(T.card:ℝ)*b)
  let C := (univ : Finset (Finset J)).filter (fun T ↦ (T.card:ℝ)*b<1)
  have mem (T : Finset J) : T∈C ↔ (T.card:ℝ)*b<1 := by simp [C]
  have pos (T : Finset J) : 0 ≤ cost p T := by
    dsimp only [cost]; apply sum_nonneg; intro j _; split_ifs <;> simp [nn]
  have split (T : Finset J) : (∑ j,if j∈T then b*t else p j)=cost p T+(T.card:ℝ)*b*t := by
    have proj : (∑ j : J,if j∈T then b*t else 0)=(T.card:ℝ)*(b*t) := by
      rw [← sum_filter]; simp [nsmul_eq_mul]
    dsimp only [cost]; rw [mul_assoc,← proj,← sum_add_distrib]; apply sum_congr rfl; intro j _
    by_cases hj : j∈T <;> simp [hj]
  constructor
  · intro bound; let T := univ.filter (fun j ↦ b*t ≤ p j)
    have v : (∑ j,min (p j) (b*t))=cost p T+(T.card:ℝ)*b*t := by
      rw [← split]; apply sum_congr rfl; intro j _; dsimp [T]; by_cases h : b*t ≤ p j
      · simp [h]
      · simp [h,min_eq_left (le_of_not_ge h)]
    rw [v]; by_cases h : (T.card:ℝ)*b<1
    · have k : capacity p b ≤ val T := min'_le (C.image val) _ (mem_image.mpr ⟨T,(mem T).mpr h,rfl⟩)
      have le := (le_div_iff₀ (sub_pos.mpr h)).mp (bound.trans k); nlinarith only [le]
    · nlinarith only [pos T,mul_nonneg pt (sub_nonneg.mpr (le_of_not_gt h))]
  · intro h; unfold capacity; apply le_min'; intro x hx; obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
    have ht := (mem T).mp hT
    have le : t ≤ ∑ j,if j∈T then b*t else p j := h.trans (sum_le_sum (fun j _ ↦ by
      split_ifs
      · exact min_le_right ..
      · exact min_le_left ..))
    change t ≤ cost p T/(1-(T.card:ℝ)*b)
    rw [split] at le; apply (le_div_iff₀ (sub_pos.mpr ht)).mpr; nlinarith only [le]

/-- **A mass fits both block caps exactly when the outer clipped row capacities cover it.**
For a finite nonnegative starting table, require a retained subtable below it entry by
entry. The proposed total and both atom-cap fractions are nonnegative. Bound each row mass
by the outer fraction of the total and each entry by the inner fraction of its own row's
mass. The sum of the row capacities clipped at the outer bound must reach the total, and
this condition suffices, including for zero rows and zero total mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; §6.3, Definition 6.26, block sources, p. 189. Vadhan
bounds
successive blocks conditionally. The deletion-only two-level feasibility test is proved here. -/
theorem feasible {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (P : I → J → ℝ)
    (a b t : ℝ) (nn : ∀ i j, 0 ≤ P i j) (pa : 0 ≤ a) (pb : 0 ≤ b) (pt : 0 ≤ t) :
    (∃ (r : I → ℝ) (f : I → J → ℝ),(∑ i,r i)=t ∧ ∀ i,r i ≤ a*t ∧ (∑ j,f i j)=r i ∧
      ∀ j,0 ≤ f i j ∧ f i j ≤ P i j ∧ f i j ≤ b*r i) ↔
        t ≤ ∑ i,min (a*t) (capacity (P i) b) := by
  classical
  let c := fun i ↦ min (a*t) (capacity (P i) b)
  have nc i : 0 ≤ c i := le_min (mul_nonneg pa pt) ((rowCut (P i) b 0 (nn i) le_rfl).mpr
    (sum_nonneg (fun j _ ↦ le_min (nn i j) (by simp))))
  constructor
  · rintro ⟨r,f,tot,h⟩; apply (fill c nc t pt).mp; refine ⟨r,tot,?_⟩; intro i
    obtain ⟨cap,sum,bd⟩ := h i; have nr : 0 ≤ r i := sum ▸ sum_nonneg (fun j _ ↦ (bd j).1)
    refine ⟨nr,le_min cap ((rowCut _ _ _ (nn i) nr).mpr ?_)⟩
    calc r i = ∑ j,f i j := sum.symm
         _ ≤ _ := sum_le_sum (fun j _ ↦ le_min (bd j).2.1 (bd j).2.2)
  · intro h; obtain ⟨r,tot,bd⟩ := (fill c nc t pt).mpr h
    have each i : ∃ f : J → ℝ,(∑ j,f j)=r i ∧ ∀ j,0 ≤ f j ∧ f j ≤ min (P i j) (b*r i) := by
      apply (fill _ (fun j ↦ le_min (nn i j) (mul_nonneg pb (bd i).1)) _ (bd i).1).mpr
      exact (rowCut _ _ _ (nn i) (bd i).1).mp ((bd i).2.trans (min_le_right ..))
    choose f sum bounds using each; refine ⟨r,f,tot,?_⟩; intro i
    exact ⟨(bd i).2.trans (min_le_left ..),sum i,fun j ↦ ⟨(bounds i j).1,
      (bounds i j).2.trans (min_le_left ..),(bounds i j).2.trans (min_le_right ..)⟩⟩

end MathlibExt.Probability.DeletionOnlyBlockCapacity
