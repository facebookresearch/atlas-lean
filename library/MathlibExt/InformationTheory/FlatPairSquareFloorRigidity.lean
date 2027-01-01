/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Flat-pair contrast recovery behind an unknown floor

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan considers uniform laws on finite supports. The centered
squared pair readouts with a common floor and their dimension threshold are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FlatPairSquareFloorRigidity
open Finset

/-- **Floor-corrupted squared sum on a two-ticket flat support.** A centered contrast
$x$ has mean $(x_i+x_j)/2$ on the uniform pair. Use four times its squared mean and
add a constant floor; the diagonal is not sampled. The raw scale of $x$ is fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes sources uniform on a set. The squared two-ticket
readout with an unknown additive floor is defined here. -/
def panel {I : Type*} (x : I → ℝ) (b : ℝ) (i j : I) := b+(x i+x j)^2

/-- **Five labels force the floor and a global sign; four allow arbitrary lower floors.**
Compare centered real contrast vectors on a finite set with at least five labels.
Equal readings on all distinct pairs determine the floor and the contrast up to
global sign. At four labels, for every centered reference and every proposed floor
no greater than its own, some centered rival gives exactly the same unequal-pair
table. The ambiguity is not restricted to a permutation of labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan studies uniform finite sources. The sharp distinction
between four and at least five labels in the floor-calibration experiment is derived here. -/
theorem rigidity {I : Type*} [Fintype I] (i j k : I) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (size : 5 ≤ Fintype.card I) (x y : I → ℝ) (b B : ℝ)
    (center : ∑ s, x s = 0 ∧ ∑ s, y s = 0) :
    ((∀ s t,s≠t → panel x b s t=panel y B s t) ↔ b=B ∧ (x=y ∨ x= -y)) ∧
      ∀ (X : Fin 4 → ℝ) (v w : ℝ), (∑ s,X s)=0 → w≤v →
        ∃ Y : Fin 4 → ℝ,(∑ s,Y s)=0 ∧ ∀ s t,s≠t → panel X v s t=panel Y w s t := by
  classical
  constructor
  · constructor
    · intro obs; let n : ℝ := Fintype.card I; have big : 5≤n := by dsimp [n]; exact_mod_cast size
      let D := fun s t ↦ x s*x t-y s*y t
      have full (f : I → ℝ) h s (z : (∑ l,f l)=0) :
          (∑ l,panel f h s l)=n*(h+(f s)^2)+∑ l,(f l)^2 := by
        have e l : panel f h s l=(h+(f s)^2)+(2*f s)*f l+(f l)^2 := by dsimp [panel]; ring
        simp only [e,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,z,mul_zero,add_zero]
        dsimp only [n]; ring
      have row s : (n-4)*D s s+(n-1)*(b-B)+(∑ l,(x l)^2)-(∑ l,(y l)^2)=0 := by
        have eq : (∑ l,(panel x b s l-panel y B s l))=panel x b s s-panel y B s s := by
          apply sum_eq_single s
          · intro t _ ne; rw [obs s t ne.symm,sub_self]
          · simp
        rw [sum_sub_distrib,full x b s center.1,full y B s center.2] at eq
        dsimp only [panel] at eq; dsimp only [D]; linear_combination eq
      let a := D i i; let t := (B-b-2*a)/2
      have diag s : D s s=a := by
        apply mul_left_cancel₀ (show n-4≠0 by linarith); linear_combination row s-row i
      have off s l (ne : s≠l) : D s l=t := by
        have eq := obs s l ne; have p := diag s; have q := diag l
        dsimp only [panel,D] at eq p q ⊢; dsimp only [t]; linear_combination (eq-p-q)/2
      have balance : a+(n-1)*t=0 := by
        have eq (s : I) : D i s=(if s=i then a-t else 0)+t := by
          by_cases h : s=i
          · subst s; rw [diag,ite_eq_left rfl]; ring
          · rw [off _ _ (Ne.symm h),ite_eq_right h,zero_add]
        have z : (∑ s,D i s)=0 := by
          dsimp only [D]; rw [sum_sub_distrib,←mul_sum,←mul_sum,center.1,center.2]; ring
        simp only [eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
          card_univ,nsmul_eq_mul] at z
        change a-t+n*t=0 at z; linear_combination z
      have det : D i i*(D j j*D k k-D j k*D k j)-D i j*(D j i*D k k-D j k*D k i)+
          D i k*(D j i*D k j-D j j*D k i)=0 := by dsimp only [D]; ring
      rw [diag,diag,diag,off _ _ jk,off _ _ jk.symm,off _ _ ij,off _ _ ij.symm,
        off _ _ ik.symm,off _ _ ik] at det
      have zero : t=0 := by
        have z : (a-t)^2*(a+2*t)=0 := by linear_combination det
        rcases mul_eq_zero.mp z with h|h
        · have e := sub_eq_zero.mp (sq_eq_zero_iff.mp h); rw [e] at balance
          apply mul_left_cancel₀ (show n≠0 by linarith); linear_combination balance
        · apply mul_left_cancel₀ (show n-3≠0 by linarith); linear_combination balance-h
      have az : a=0 := by simpa [zero] using balance
      have floor : b=B := by dsimp only [t] at zero; linarith
      have gram s l : x s*x l=y s*y l := by
        by_cases h : s=l
        · subst l; exact sub_eq_zero.mp ((diag s).trans az)
        · exact sub_eq_zero.mp ((off s l h).trans zero)
      refine ⟨floor,?_⟩; by_cases nz : ∃ s,x s≠0
      · obtain ⟨s,hs⟩ := nz; have eq := gram s s
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (x s)^2=(y s)^2 by nlinarith only [eq]) with h|h
        · left; funext l; have e := gram s l; rw [←h] at e; exact mul_left_cancel₀ hs e
        · right; funext l; change x l= -(y l); apply mul_left_cancel₀ hs
          have e := gram s l; rw [←neg_eq_iff_eq_neg.mpr h] at e; linear_combination e
      · push Not at nz; left; funext s; have e := gram s s; rw [nz s] at e ⊢
        nlinarith only [e,sq_nonneg (y s)]
    · rintro ⟨rfl,rfl|rfl⟩ s t _ <;> simp [panel]; ring
  · intro X v w z le; let p := fun j : Fin 4 ↦ Real.sqrt (panel X v 0 j-w)
    have sq j : (p j)^2=panel X v 0 j-w := Real.sq_sqrt (by
      dsimp [panel]; nlinarith only [le,sq_nonneg (X 0+X j)])
    let a := p 1; let b := p 2; let c := p 3
    refine ⟨![(a+b+c)/2,(a-b-c)/2,(-a+b-c)/2,(-a-b+c)/2],by simp [Fin.sum_univ_succ]; ring,?_⟩
    have h := sq 1; have g := sq 2; have f := sq 3
    change a^2=_ at h; change b^2=_ at g; change c^2=_ at f
    have z0 : X 0= -(X 1+X 2+X 3) := by
      have e0 : X 0+(X 1+(X 2+X 3))=0 := by simpa [Fin.sum_univ_succ] using z
      linarith only [e0]
    dsimp only [panel] at h g f
    intro s t ne; fin_cases s <;> fin_cases t
    all_goals first | contradiction | norm_num [panel]
    all_goals first | linear_combination -h | linear_combination -g | linear_combination -f |
      (rw [z0] at h g f; nlinarith only [h,g,f])

end MathlibExt.InformationTheory.FlatPairSquareFloorRigidity
