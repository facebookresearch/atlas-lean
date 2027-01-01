/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **A correlation design equalizes endpoint regret for a debiased product of two readings.**
Two jointly Gaussian, centred, unit-variance measurement errors may be given any
correlation $c\in[-1,1]$.
Estimate the product of the two means by the product of the readings minus $c$. For a given
mean product $m$ the design-dependent risk is $c^2+2mc$. Suppose $m$ is only known to lie
in $[l,h]$ with $0\le l<1<h$. An oracle chooses $-\min(m,1)$. The unique design minimizing
worst excess risk is $c_*=(1-2h+l^2)/(2(h-l))$. The worst cases include both endpoints,
and the regret there is $(c_*+l)^2$. The moment calculation only needs the stated Gaussian
moments through degree four; it does not require independence of the two errors.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.8, p. 176, poses divergence calculations for Gaussian laws.
Proved here: the robust correlation choice for estimating a product under squared loss.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem correlated_product_regret_design (l h : ℝ) (hl : l ∈ Set.Ico (0 : ℝ) 1)
    (hh : 1 < h) :
    let Q := fun c m : ℝ => c^2+2*m*c; let O := fun m : ℝ => -min m 1
    let D := fun c m => Q c m-Q (O m) m; let R := fun c => max (D c l) (D c h)
    let b := (1-2*h+l^2)/(2*(h-l))
    (∀ c∈Icc (-1:ℝ) 1,∀ m∈Icc l h,0≤D c m ∧ D c m≤R c) ∧
      b∈Ioo (-1:ℝ) (-l) ∧ D b l=D b h ∧ R b=(b+l)^2 ∧
      (∀ c∈Icc (-1:ℝ) 1,R b≤R c ∧ (R b=R c ↔ c=b)) ∧
      ∀ {ι : Type} [Fintype ι] (p X Y : ι → ℝ) (c a b : ℝ),
        let E := fun f : ι → ℝ => ∑ i,p i*f i
        (∑ i,p i)=1 → E X=0 → E Y=0 → E (fun i => X i^2)=1 → E (fun i => Y i^2)=1 →
        E (fun i => X i*Y i)=c → E (fun i => X i^2*Y i)=0 → E (fun i => X i*Y i^2)=0 →
        E (fun i => X i^2*Y i^2)=1+2*c^2 →
          E (fun i => (a+X i)*(b+Y i)-c)=a*b ∧
          E (fun i => ((a+X i)*(b+Y i)-c-a*b)^2)=a^2+b^2+1+Q c (a*b) := by
  intro Q O D R b
  have lh := hl.2.trans hh; have pos := sub_pos.mpr lh
  have small c m (hm : m≤1) : D c m=(c+m)^2 := by dsimp only [D,Q,O]; rw [min_eq_left hm]; ring
  have big c m (hm : 1≤m) : D c m=(c+1)^2+2*(m-1)*(c+1) := by
    dsimp only [D,Q,O]; rw [min_eq_right hm]; ring
  have bl : -1<b := by
    dsimp only [b]; rw [lt_div_iff₀ (by positivity)]
    nlinarith only [sq_pos_of_neg (sub_neg.mpr hl.2)]
  have bu : b< -l := by
    dsimp only [b]; rw [div_lt_iff₀ (by positivity)]
    nlinarith only [mul_pos (sub_pos.mpr hl.2) (show 0<2*h-1-l by linarith only [hh,hl.2])]
  have equi : D b l=D b h := by
    rw [small _ _ hl.2.le,big _ _ hh.le]; dsimp only [b]; field_simp; ring
  have rbest : R b=(b+l)^2 := by dsimp only [R]; rw [←equi,max_self,small _ _ hl.2.le]
  refine ⟨?_,⟨bl,bu⟩,equi,rbest,?_,?_⟩
  · intro c hc m hm; have cn : 0≤c+1 := by linarith only [hc.1]
    have endle : (c+1)^2≤D c h := by
      rw [big _ _ hh.le]; nlinarith only [mul_nonneg (sub_nonneg.mpr hh.le) cn]
    by_cases le : m≤1
    · rw [small _ _ le]; refine ⟨sq_nonneg _,?_⟩; rcases le_total (c+m) 0 with neg|ps
      · apply le_trans _ (le_max_left _ _); rw [small _ _ hl.2.le]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hm.1)
          (show 0≤ -(c+l)-(c+m) by linarith only [neg,hm.1])]
      · exact ((sq_le_sq₀ ps cn).mpr (by linarith only [le])).trans (endle.trans (le_max_right _ _))
    · rw [big _ _ (le_of_not_ge le)]; have mp : 0≤m-1 := sub_nonneg.mpr (le_of_not_ge le)
      refine ⟨add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) mp) cn),?_⟩
      apply le_trans _ (le_max_right _ _); rw [big _ _ hh.le]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm.2) cn]
  · intro c hc; by_cases eq : c=b
    · rw [eq]; simp
    have strict : R b<R c := by
      rcases lt_or_gt_of_ne eq with lo|hi
      · apply lt_of_lt_of_le _ (le_max_left _ _); rw [rbest,small _ _ hl.2.le]
        nlinarith only [mul_pos (sub_pos.mpr lo) (show 0< -(c+l)-(b+l) by linarith only [lo,bu])]
      · apply lt_of_lt_of_le _ (le_max_right _ _); dsimp only [R]
        rw [equi,max_self,big _ _ hh.le,big _ _ hh.le]
        nlinarith only [mul_pos (sub_pos.mpr hi) (show 0<c+b+2*h by linarith only [bl,hc.1,hh])]
    exact ⟨strict.le,iff_of_false strict.ne eq⟩
  · intro ι _ p X Y c a d E mass mx my sx sy xy xxy xyy xxyy
    have add (f g : ι → ℝ) : E (fun i => f i+g i)=E f+E g := by
      dsimp only [E]; simp_rw [mul_add,sum_add_distrib]
    have smul (t : ℝ) (f : ι → ℝ) : E (fun i => t*f i)=t*E f := by
      dsimp only [E]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    have const (t : ℝ) : E (fun _ => t)=t := by dsimp only [E]; rw [←sum_mul,mass,one_mul]
    constructor
    · have row i : (a+X i)*(d+Y i)-c=(a*d-c)+a*Y i+d*X i+X i*Y i := by ring
      simp_rw [row]; rw [add,add,add,const,smul,smul,mx,my,xy]; ring
    · have row i : ((a+X i)*(d+Y i)-c-a*d)^2=a^2*(Y i)^2+d^2*(X i)^2+(X i)^2*(Y i)^2+
          (2*a*d-2*c)*(X i*Y i)+(2*a)*(X i*Y i^2)+(2*d)*(X i^2*Y i)+
          (-2*a*c)*Y i+(-2*d*c)*X i+c^2 := by ring
      simp_rw [row]; rw [add,add,add,add,add,add,add,add,const];
      rw [smul,smul,smul,smul,smul,smul,smul,sx,sy,xy,xxy,xyy,xxyy,mx,my]; dsimp only [Q]; ring

end InformationTheory
