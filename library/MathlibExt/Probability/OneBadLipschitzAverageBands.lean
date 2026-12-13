/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Mean ambiguity after one faulty Lipschitz reading

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for additive oracle-mean estimation. The
metric score restriction, adversarial bad reading and exact ambiguity bands are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneBadLipschitzAverageBands
open Finset

/-- **One-Lipschitz unit scores fitting the designated clean readings.** For arbitrary `d`
this tests the two ordered slope inequalities, unit range and agreement on `K`; `bands` below
assumes a finite pseudometric.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates oracle mean estimation. This bounded
metric-score class with a designated set of trustworthy observations is defined here. -/
def fits {I : Type*} (d : I → I → ℝ) (y : I → ℝ) (K : Finset I) (f : I → ℝ) :=
  (∀ i,0≤f i ∧ f i≤1) ∧ (∀ i j,f i≤f j+d i j) ∧ ∀ i∈K,f i=y i

/-- **One inconsistent pair gives two possibly coincident intervals of weighted sums.**
On a finite set of sites with a pseudometric $d$, the observed scores are in the unit interval.
The readings at $a,b$ violate their slope constraint, while deleting either of them leaves
consistent data. With at most one arbitrary error and nonnegative weights, the attainable
weighted sums $\sum_i w_i f_i$ form the union of the two closed intervals computed by the
clipped lower and upper cones. These sums are means when $\sum_i w_i=1$. A two-site example
has feasible sums zero and one but not their midpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for the mean of a bounded oracle. The
conflicting-pair decomposition and exact achievable intervals under a Lipschitz restriction are
derived here. -/
theorem bands {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (d : I → I → ℝ)
    (w y : I → ℝ) (a b : I) (sites : a ∈ S ∧ b ∈ S ∧ a ≠ b) (weights : ∀ i, 0 ≤ w i)
    (unit : ∀ i ∈ S, 0 ≤ y i ∧ y i ≤ 1) (nn : ∀ i j, 0 ≤ d i j) (diag : ∀ i, d i i = 0)
    (sym : ∀ i j, d i j = d j i) (tri : ∀ i j k, d i k ≤ d i j + d j k)
    (bad : y b + d a b < y a)
    (good : ∀ t ∈ ({a, b} : Finset I),
       ∀ i ∈ S.erase t, ∀ j ∈ S.erase t, y i ≤ y j + d i j) :
    let low := fun t i ↦ max 0 ((S.erase t).sup' (by
      by_cases z : b=t
      · exact ⟨a,mem_erase.mpr ⟨by simpa [←z] using sites.2.2,sites.1⟩⟩
      · exact ⟨b,mem_erase.mpr ⟨z,sites.2.1⟩⟩) (fun j ↦ y j-d j i))
    let high := fun t i ↦ min 1 ((S.erase t).inf' (by
      by_cases z : b=t
      · exact ⟨a,mem_erase.mpr ⟨by simpa [←z] using sites.2.2,sites.1⟩⟩
      · exact ⟨b,mem_erase.mpr ⟨z,sites.2.1⟩⟩) (fun j ↦ y j+d j i))
    let avg := fun f : I → ℝ ↦ ∑ i,w i*f i
    (∀ z,(∃ t∈S,∃ f,fits d y (S.erase t) f ∧ avg f=z) ↔
      z∈Set.Icc (avg (low a)) (avg (high a)) ∪ Set.Icc (avg (low b)) (avg (high b))) ∧
      (let D := fun i j : Bool ↦ if i=j then (0:ℝ) else 1/4
       let Y := fun i : Bool ↦ if i then (1:ℝ) else 0
       let V := fun c : ℝ ↦ ∃ t : Bool,∃ f,fits D Y (univ.erase t) f ∧ (f false+f true)/2=c
       V 0 ∧ V 1 ∧ ¬V (1/2)) := by
  classical
  intro low high avg
  have branch t (ht : t∈({a,b} : Finset I)) z : (∃ f,fits d y (S.erase t) f ∧ avg f=z) ↔
      z∈Set.Icc (avg (low t)) (avg (high t)) := by
    let K := S.erase t; have ne : K.Nonempty := by
      by_cases e : t=a
      · exact ⟨b,mem_erase.mpr ⟨e ▸ sites.2.2.symm,sites.2.1⟩⟩
      · exact ⟨a,mem_erase.mpr ⟨Ne.symm e,sites.1⟩⟩
    have lFit : fits d y K (low t) := by
      refine ⟨fun i ↦ ⟨le_max_left ..,?_⟩,?_,?_⟩
      · apply max_le (by norm_num); apply sup'_le; intro j hj
        linarith only [(unit j (mem_of_mem_erase hj)).2,nn j i]
      · intro i j; apply max_le (by have h : 0≤low t j := le_max_left ..; linarith [nn i j])
        apply sup'_le
        intro h hh
        have z : y h-d h j≤low t j := (le_sup' (fun x ↦ y x-d x j) hh).trans (le_max_right ..)
        linarith only [z,tri h i j,sym i j]
      · intro i hi; apply le_antisymm
        · apply max_le (unit i (mem_of_mem_erase hi)).1; apply sup'_le; intro j hj
          linarith only [good t ht j hj i hi]
        · have h := (le_sup' (fun j ↦ y j-d j i) hi).trans (le_max_right 0 _)
          rw [diag,sub_zero] at h; exact h
    have hFit : fits d y K (high t) := by
      refine ⟨fun i ↦ ⟨?_,min_le_left ..⟩,?_,?_⟩
      · apply le_min (by norm_num); apply le_inf'; intro j hj
        linarith only [(unit j (mem_of_mem_erase hj)).1,nn j i]
      · intro i j; suffices bound : high t i-d i j≤high t j by linarith
        apply le_min
        · have z : high t i≤1 := min_le_left ..; linarith [nn i j]
        · apply le_inf'; intro k hk
          have z : high t i≤y k+d k i := (min_le_right 1 _).trans (inf'_le (fun z ↦ y z+d z i) hk)
          linarith only [z,tri k j i,sym i j]
      · intro i hi; apply le_antisymm
        · have h := (min_le_right 1 _).trans (inf'_le (fun j ↦ y j+d j i) hi)
          rw [diag,add_zero] at h; exact h
        · apply le_min (unit i (mem_of_mem_erase hi)).2; apply le_inf'; intro j hj
          linarith only [good t ht i hi j hj,sym i j]
    constructor
    · rintro ⟨f,h,rfl⟩; constructor <;> apply sum_le_sum <;> intro i _ <;>
          apply mul_le_mul_of_nonneg_left _ (weights i)
      · apply max_le (h.1 i).1; apply sup'_le; intro j hj; have z := h.2.1 j i
        rw [h.2.2 j hj] at z; linarith
      · apply le_min (h.1 i).2; apply le_inf'; intro j hj; have z := h.2.1 i j
        rw [h.2.2 j hj,sym i j] at z; exact z
    · rintro ⟨l,h⟩
      by_cases eq : avg (high t)=avg (low t)
      · exact ⟨low t,lFit,by linarith⟩
      · let u := (z-avg (low t))/(avg (high t)-avg (low t))
        have den : 0<avg (high t)-avg (low t) :=
          sub_pos.mpr (lt_of_le_of_ne (l.trans h) (Ne.symm eq))
        have pu : 0≤u := div_nonneg (by linarith) den.le
        have up : u≤1 := (div_le_one₀ den).mpr (by linarith)
        let f := fun i ↦ (1-u)*low t i+u*high t i
        have mix x y X Y (lx : x≤X) (ly : y≤Y) : (1-u)*x+u*y≤(1-u)*X+u*Y :=
          add_le_add (mul_le_mul_of_nonneg_left lx (by linarith)) (mul_le_mul_of_nonneg_left ly pu)
        refine ⟨f,⟨fun i ↦ ⟨?_,?_⟩,?_,?_⟩,?_⟩
        · simpa only [mul_zero,add_zero] using mix _ _ _ _ (lFit.1 i).1 (hFit.1 i).1
        · have bound := mix _ _ _ _ (lFit.1 i).2 (hFit.1 i).2; dsimp [f]; linarith only [bound]
        · intro i j; have bound := mix _ _ _ _ (lFit.2.1 i j) (hFit.2.1 i j)
          dsimp [f]; linarith only [bound]
        · intro i hi; dsimp [f]; rw [lFit.2.2 i hi,hFit.2.2 i hi]; ring
        · have ex i : w i*f i=(1-u)*(w i*low t i)+u*(w i*high t i) := by dsimp [f]; ring
          dsimp only [avg]; simp only [ex,sum_add_distrib,←mul_sum]
          change (1-u)*avg (low t)+u*avg (high t)=z
          have e := div_mul_cancel₀ (z-avg (low t)) den.ne'
          change u*_= _ at e; linear_combination e
  constructor
  · intro z; constructor
    · rintro ⟨t,ht,f,h,v⟩; by_cases e : a=t
      · subst t; exact .inl ((branch a (by simp) z).mp ⟨f,h,v⟩)
      · by_cases g : b=t
        · subst t; exact .inr ((branch b (by simp) z).mp ⟨f,h,v⟩)
        · have u := h.2.1 a b
          rw [h.2.2 a (mem_erase.mpr ⟨e,sites.1⟩),
              h.2.2 b (mem_erase.mpr ⟨g,sites.2.1⟩)] at u; linarith
    · rintro (h|h)
      · obtain ⟨f,h,v⟩ := (branch a (by simp) z).mpr h; exact ⟨a,sites.1,f,h,v⟩
      · obtain ⟨f,h,v⟩ := (branch b (by simp) z).mpr h; exact ⟨b,sites.2.1,f,h,v⟩
  · intro D Y V; refine ⟨⟨true,fun _ ↦ 0,?_,by norm_num⟩,⟨false,fun _ ↦ 1,?_,by norm_num⟩,?_⟩
    · refine ⟨by intro; norm_num,?_,?_⟩
      · intro i j; cases i <;> cases j <;> norm_num [D]
      · intro i hi; cases i <;> simp_all [Y]
    · refine ⟨by intro; norm_num,?_,?_⟩
      · intro i j; cases i <;> cases j <;> norm_num [D]
      · intro i hi; cases i <;> simp_all [Y]
    · rintro ⟨t,f,h,e⟩; cases t
      · have z := h.2.2 true (by simp); have q := h.2.1 true false; norm_num [D,Y] at z q; linarith
      · have z := h.2.2 false (by simp); have q := h.2.1 true false; norm_num [D,Y] at z q; linarith

end MathlibExt.Probability.OneBadLipschitzAverageBands
