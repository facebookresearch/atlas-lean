/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Means after individual group deletion and duplication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates estimation of an oracle average. The
joint mean-and-group inverse from two reweightings is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.GroupDoublingDeletionMeanFibers
open Finset

/-- **Two reweighted means for one group of an oracle population.** Its normalized
mass satisfies $0\le w<1$ and its contribution to the full mean is $x$. Delete the whole group for
the first reading and duplicate it for the second; $t$ denotes the original mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates an average-estimation problem. The
two named group perturbations are defined here. -/
noncomputable def means (w x t : ℝ) := ((t-x)/(1-w),(t+x)/(1+w))

/-- **Deletion and duplication recover the global mean without observing it directly.**
All finitely many named group masses are nonnegative, strictly below one, and sum to one in each
candidate. Group score totals may be signed. Equality of every pair of readings forces the same
original mean and fixes the mass and score total of each nonneutral group. A group already at
the global mean per unit mass can change mass only with a proportional change in its score
total; these are exactly all ambiguities subject to normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies population means through oracle access.
The neutral-group characterization for paired reweightings is proved here. -/
theorem fibers {I : Type*} [Fintype I] (w x W X : I → ℝ) (mw : ∑ i, w i = 1) (mW : ∑ i, W i = 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i < 1) (hW : ∀ i, 0 ≤ W i ∧ W i < 1) :
    let t := ∑ i,x i; let T := ∑ i,X i
    (∀ i,means (w i) (x i) t=means (W i) (X i) T) ↔ t=T ∧ ∀ i,
      if x i=t*w i then X i=t*W i else W i=w i ∧ X i=x i := by
  intro t T
  constructor
  · intro eq; let l := fun i ↦ (means (w i) (x i) t).1; let r := fun i ↦ (means (w i) (x i) t).2
    let h := fun i ↦ (r i+l i)/2; let d := fun i ↦ (r i-l i)/2
    have split (v y u : ℝ) (i : I) (hv : 0≤v ∧ v<1) (a : means v y u=(l i,r i)) :
        u=h i+d i*v ∧ y=d i+h i*v := by
      have L := congrArg Prod.fst a; have R := congrArg Prod.snd a; change (u-y)/(1-v)=l i at L
      change (u+y)/(1+v)=r i at R; have z := (div_eq_iff (sub_ne_zero.mpr hv.2.ne')).mp L
      have k := (div_eq_iff (by linarith only [hv.1] : 1+v≠0)).mp R
      dsimp only [h,d]; constructor <;> linarith only [z,k]
    have orig i := split _ _ _ i (hw i) rfl
    have alt i := split _ _ _ i (hW i) (eq i).symm
    let Δ := T-t; let g := fun i ↦ W i-w i
    have diff i : Δ=d i*g i := by dsimp only [Δ,g]; linear_combination (alt i).1-(orig i).1
    have scores i : X i-x i=t*g i-Δ*w i := by
      dsimp only [g,Δ]; linear_combination (alt i).2-(orig i).2-
        (W i-w i)*(orig i).1+w i*((alt i).1-(orig i).1)
    have G : ∑ i,g i=0 := by simp only [g,sum_sub_distrib,mW,mw,sub_self]
    have v := sum_congr (s₁ := univ) rfl (fun i _ ↦ scores i)
    simp only [sum_sub_distrib,← mul_sum,mw,G,mul_zero,mul_one,zero_sub] at v
    have total : t=T := by change T-t= -(T-t) at v; linarith only [v]
    refine ⟨total,fun i ↦ ?_⟩
    by_cases z : d i=0
    · have a := (orig i).1; have b := (orig i).2; have c := (alt i).2
      rw [z] at a b c; have e : x i=t*w i := by linear_combination b-w i*a
      simp only [e,↓reduceIte]; linear_combination c-W i*a
    · have e : W i=w i := by
        apply sub_eq_zero.mp; change g i=0; apply mul_left_cancel₀ z
        rw [← diff,mul_zero]; exact sub_eq_zero.mpr total.symm
      have ex : X i=x i := by
        have k := scores i; dsimp [g,Δ] at k; rw [e,total] at k; linarith only [k]
      split_ifs with b <;> grind
  · rintro ⟨tot,all⟩ i; rw [← tot]; by_cases eq : x i=t*w i
    · have e : X i=t*W i := by simpa [eq] using all i
      have diag (u : ℝ) (v : ℝ) (h : 0≤v ∧ v<1) : means v (u*v) u=(u,u) := by
        dsimp only [means]; congr 1 <;>
          field_simp [sub_ne_zero.mpr h.2.ne',show 1+v≠0 by linarith only [h.1]]
      rw [eq,e,diag _ _ (hw i),diag _ _ (hW i)]
    · obtain ⟨a,b⟩ : W i=w i ∧ X i=x i := by simpa [eq] using all i
      rw [a,b]

end MathlibExt.Probability.GroupDoublingDeletionMeanFibers
