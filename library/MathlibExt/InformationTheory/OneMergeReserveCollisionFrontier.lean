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
# Capped ordinary labels and the cost of one adverse merger

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan uses collision probability for finite output laws. The
adverse merge, reserve allocation and equality classification are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OneMergeReserveCollisionFrontier
open Finset

/-- **A uniform upper budget for pair-merger collision risk.**
Finitely many ordinary labels have masses $x_i$ and the two reserve masses are $a,b$. The intact
collision mass is their sum of squares. Merging distinct labels of masses $u,v$ adds $2uv$.
The merger of the tested pair occurs with probability $r$, independently of two independent
draws. The expected sum of squared masses is a collision probability only for unit total
mass. Test the reserve pair, each reserve with an ordinary label, and every distinct ordinary
pair against the same budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan uses collision probability of independent outputs.
The adverse single-merger collision budget with reserve labels is defined here. -/
def covers {I : Type*} [Fintype I] (x : I → ℝ) (a b r t : ℝ) : Prop :=
  let S := (∑ i,(x i)^2)+a^2+b^2
  S+2*r*a*b≤t ∧ (∀ i,S+2*r*a*x i≤t ∧ S+2*r*b*x i≤t) ∧
    ∀ i j,i≠j → S+2*r*x i*x j≤t

/-- **At certain merger the optimal reserve splits form an interval.**
The interval is nontrivial exactly when all caps are strictly below $m$.
Fill each of finitely many ordinary labels to its nonnegative cap $c_i$. Suppose the remaining
mass $2m$ is positive with $m$ at least every cap. Splitting that residual equally attains the
least uniform budget over all allocations with the same total. Every optimal layout fills all
ordinary caps. For merger probability below one it must split the reserves equally. At
probability one any split works precisely when both reserve masses dominate every cap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan expresses collision mass as the chance of matching
independent draws. This minimax allocation and the change in its equality set are derived here.
-/
theorem frontier {I : Type*} [Fintype I] (c : I → ℝ) (m r : ℝ) (pm : 0 < m)
    (risk : 0 < r ∧ r ≤ 1) (cap : ∀ i, 0 ≤ c i ∧ c i ≤ m) :
    let N := (∑ i,c i)+2*m; let T := (∑ i,(c i)^2)+2*(1+r)*m^2
    let legal := fun x a b ↦ (∀ i,0≤x i ∧ x i≤c i) ∧ 0≤a ∧ 0≤b ∧ (∑ i,x i)+a+b=N
    IsLeast {t | ∃ x a b,legal x a b ∧ covers x a b r t} T ∧
      ∀ x a b,legal x a b → (covers x a b r T ↔ x=c ∧
        ((a=m ∧ b=m) ∨ r=1 ∧ ∀ i,c i≤a ∧ c i≤b)) := by
  classical
  intro N T legal
  have limit x a b z (ok : legal x a b) (good : covers x a b r z) :
      T+2*r*m*((∑ i,c i)-(∑ i,x i))+(1-r)*(a-b)^2/2≤z := by
    obtain ⟨hx,_,_,mass⟩ := ok
    let D := (∑ i,c i)-(∑ i,x i)
    have line : a+b=2*m+D := by dsimp only [D,N] at *; linarith only [mass]
    have single i : (c i)^2-(x i)^2≤2*m*(c i-x i) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hx i).2)
        (show 0≤2*m-c i-x i by linarith [(cap i).2,(hx i).2])]
    have sum := sum_le_sum (s:=(univ : Finset I)) (fun i _ ↦ single i)
    simp only [sum_sub_distrib,←mul_sum] at sum
    have iden : a^2+b^2+2*r*a*b=2*(1+r)*m^2+2*(1+r)*m*D+(1+r)*D^2/2+(1-r)*(a-b)^2/2 := by
      linear_combination (1+r)*(a+b+2*m+D)*line/2
    have base := good.1; dsimp only [T,D] at *
    nlinarith only [sum,base,iden,mul_nonneg (show 0≤1+r by linarith [risk.1])
      (sq_nonneg ((∑ i,c i)-(∑ i,x i)))]
  have valid : legal c m m := ⟨fun i ↦ ⟨(cap i).1,le_rfl⟩,pm.le,pm.le,by dsimp [N]; ring⟩
  have feasible a b (ok : legal c a b)
      (h : a=m ∧ b=m ∨ r=1 ∧ ∀ i,c i≤a ∧ c i≤b) : covers c a b r T := by
    have eq : a+b=2*m := by have v := ok.2.2.2; dsimp only [N] at v; linarith only [v]
    have pair : (∑ i,(c i)^2)+a^2+b^2+2*r*a*b=T := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,_⟩
      · dsimp [T]; ring
      · dsimp [T]; linear_combination (a+b+2*m)*eq
    have big i : c i≤a ∧ c i≤b := by
      rcases h with ⟨rfl,rfl⟩|⟨_,v⟩
      · exact ⟨(cap i).2,(cap i).2⟩
      · exact v i
    have bound u v (le : u*v≤a*b) : (∑ i,(c i)^2)+a^2+b^2+2*r*u*v≤T := by
      nlinarith only [mul_nonneg (show 0≤2*r by linarith [risk.1]) (sub_nonneg.mpr le),pair]
    refine ⟨pair.le,fun i ↦ ⟨bound _ _ (mul_le_mul_of_nonneg_left (big i).2 ok.2.1),?_⟩,?_⟩
    · apply bound; rw [mul_comm a b]; exact mul_le_mul_of_nonneg_left (big i).1 ok.2.2.1
    · intro i j _; exact bound _ _ (mul_le_mul (big i).1 (big j).2 (cap j).1 ok.2.1)
  have floor x a b z (ok : legal x a b) (good : covers x a b r z) := limit x a b z ok good
  have nn x a b (ok : legal x a b) : 0≤(∑ i,c i)-(∑ i,x i) :=
    sub_nonneg.mpr (sum_le_sum (fun i _ ↦ (ok.1 i).2))
  refine ⟨⟨⟨c,m,m,valid,feasible m m valid (.inl ⟨rfl,rfl⟩)⟩,?_⟩,?_⟩
  · rintro z ⟨x,a,b,ok,good⟩; have v := floor _ _ _ _ ok good
    nlinarith only [v,mul_nonneg (show 0≤2*r*m by have v := risk.1; positivity) (nn _ _ _ ok),
      mul_nonneg (sub_nonneg.mpr risk.2) (sq_nonneg (a-b))]
  · intro x a b ok; constructor
    · intro good; have z := floor _ _ _ _ ok good
      have gap := nn _ _ _ ok; have pos : 0<2*r*m := by have hr := risk.1; positivity
      have scr := mul_nonneg (sub_nonneg.mpr risk.2) (sq_nonneg (a-b))
      have zero : (∑ i,c i)-(∑ i,x i)=0 := by
        by_contra! ne; nlinarith only [z,scr,mul_pos pos (lt_of_le_of_ne gap (Ne.symm ne))]
      have all : x=c := by
        rw [←sum_sub_distrib] at zero; funext i
        exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (ok.1 i).2)).mp
          zero i (mem_univ _))).symm
      subst x; refine ⟨rfl,?_⟩
      have sum : a+b=2*m := by have v := ok.2.2.2; dsimp [N] at v; linarith only [v]
      by_cases e : r=1
      · right; refine ⟨e,?_⟩; intro i; obtain ⟨l,u⟩ := good.2.1 i; rw [e] at l u
        dsimp only [T] at l u; rw [e] at l u
        have L : a*(c i-b)≤0 := by nlinarith only [l,congrArg (fun z : ℝ ↦ z^2) sum]
        have U : b*(c i-a)≤0 := by nlinarith only [u,congrArg (fun z : ℝ ↦ z^2) sum]
        constructor <;> by_contra! h
        · have hh : 0<b := by linarith only [h,(cap i).2,sum,pm]
          nlinarith only [U,mul_pos hh (sub_pos.mpr h)]
        · have hh : 0<a := by linarith only [h,(cap i).2,sum,pm]
          nlinarith only [L,mul_pos hh (sub_pos.mpr h)]
      · left; rw [sub_self,mul_zero,add_zero] at z
        have eq : (1-r)*(a-b)^2=0 := by linarith only [z,scr]
        have eq' := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (Ne.symm e))
        constructor <;> nlinarith only [eq',sum]
    · rintro ⟨rfl,h⟩; exact feasible _ _ ok h

end MathlibExt.InformationTheory.OneMergeReserveCollisionFrontier
