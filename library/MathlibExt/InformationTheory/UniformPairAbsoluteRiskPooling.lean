/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory

/-- **Absolute loss gives a different pooling weight from squared loss for two uniform errors.**
Take independent centered uniform errors with half-widths $0<s\le t$. Give the wider error
weight $w\in[0,1]$ and the narrower one the remaining weight. Given the larger scaled
half-width $A$ and the smaller one $B$, the mean absolute error conditional on a shift $Bx$
is $(A^2+B^2x^2)/(2A)$ for $-1\le x\le1$. Averaging over $x$ gives a unique optimal weight
$1-t/\sqrt{3s^2+t^2}$ and minimum absolute loss $st/(t+\sqrt{3s^2+t^2})$.
The wider error receives strictly more weight than under squared loss whenever $s<t$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, asks about tail probabilities for sums of uniform
draws. Proved here: the optimal absolute-loss pool of two scaled uniform measurements.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_pair_absolute_risk_pooling (s t : ℝ) (sp : 0 < s) (st : s ≤ t) :
    let J := fun A B : ℝ => (∫ x in (-1:ℝ)..1,A^2+(B*x)^2)/(4*A)
    let a := fun w : ℝ => s*(1-w); let b := fun w : ℝ => t*w
    let R := fun w => J (max (a w) (b w)) (min (a w) (b w))
    let L := sqrt (3*s^2+t^2); let u := 1-t/L; let v := s*t/(t+L)
    0<u ∧ u≤s/(s+t) ∧ R u=v ∧ (s^2/(s^2+t^2)<u ↔ s<t) ∧
      ∀ w∈Set.Icc (0:ℝ) 1,R u≤R w ∧ (R u=R w ↔ u=w) := by
  intro J a b R L u v
  have tp := sp.trans_le st; have sum := add_pos sp tp
  have rad : 0<3*s^2+t^2 := by positivity
  have lp : 0<L := sqrt_pos.mpr rad; have sq : L^2=3*s^2+t^2 := sq_sqrt rad.le
  have tl : t<L := by nlinarith only [sq,sq_pos_of_pos sp,lp,tp]
  have bound : L≤s+t := by nlinarith only [sq,mul_nonneg sp.le (sub_nonneg.mpr st),lp,sp,tp]
  have ju A B (pa : 0<A) : J A B=(3*A^2+B^2)/(6*A) := by
    dsimp only [J]; simp_rw [mul_pow]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
    norm_num; ring
  have up : 0<u := sub_pos.mpr ((div_lt_one lp).mpr tl)
  have ut : u<1 := by dsimp only [u]; linarith only [div_pos tp lp]
  let w₀ := s/(s+t); have w₀p : 0<w₀ := div_pos sp sum
  have w₀t : w₀<1 := (div_lt_one sum).mpr (by linarith only [tp])
  have sides w : b w≤a w ↔ w≤w₀ := by
    dsimp only [a,b,w₀]; rw [le_div_iff₀ sum]
    constructor <;> intro z <;> linarith only [z]
  have u₀ : u≤w₀ := by
    dsimp only [u,w₀]; rw [le_div_iff₀ sum]; field_simp
    nlinarith only [mul_le_mul_of_nonneg_left bound tp.le]
  have gap w (lt : w<1) (left : w≤w₀) : R w-v=L^2*(w-u)^2/(6*s*(1-w)) := by
    dsimp only [R]; rw [max_eq_left ((sides _).mpr left),min_eq_right ((sides _).mpr left),
      ju _ _ (mul_pos sp (sub_pos.mpr lt))]
    dsimp only [v,u,a,b]; field_simp [(sub_pos.mpr lt).ne']
    nlinarith only [sq,congrArg (fun x : ℝ => x*(1-w)^2*(L+t)) sq,
      congrArg (fun x : ℝ => x*t) sq]
  have best : R u=v := by
    have g := gap u ut u₀; apply sub_eq_zero.mp
    simpa only [sub_self,zero_pow (by decide : 2≠0),mul_zero,zero_div] using g
  have better w (hi : w∈Set.Icc (0:ℝ) 1) (ne : w≠u) : v<R w := by
    by_cases le : w≤w₀
    · have lt := le.trans_lt w₀t; apply sub_pos.mp; rw [gap w lt le]
      exact div_pos (mul_pos (sq_pos_of_pos lp) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))
        (by have h := sub_pos.mpr lt; positivity)
    · have gt := lt_of_not_ge le; have ab := lt_of_not_ge (fun h => le ((sides w).mp h))
      have bw := mul_pos tp (w₀p.trans gt)
      have on : b w₀=a w₀ := by dsimp only [w₀,a,b]; field_simp; ring
      have V₀ : v≤R w₀ := sub_nonneg.mp ((gap w₀ w₀t le_rfl) ▸
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (by have hh := sub_pos.mpr w₀t; positivity))
      have left : R w₀=(a w₀+b w₀)/3 := by
        dsimp only [R]; rw [on,max_self,min_self,ju _ _ (mul_pos sp (sub_pos.mpr w₀t))]
        field_simp [show a w₀≠0 from (mul_pos sp (sub_pos.mpr w₀t)).ne']; ring
      have sumle : a w₀+b w₀≤a w+b w := by
        dsimp only [a,b]; nlinarith only [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr gt.le)]
      have strict : (a w+b w)/3<R w := by
        dsimp only [R]
        rw [max_eq_right ab.le,min_eq_left ab.le,ju _ _ bw,lt_div_iff₀ (by positivity)]
        nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ab.ne)]
      rw [left] at V₀; linarith only [V₀,sumle,strict]
  refine ⟨up,u₀,best,?_,?_⟩
  · have zz : 0<s^2+t^2 := by positivity
    have test : s^2/(s^2+t^2)<u ↔ s^2+t^2<t*L := by
      dsimp only [u]; rw [div_lt_iff₀ zz]; constructor <;> intro z
      · have zz' := mul_lt_mul_of_pos_right z lp; field_simp at zz'
        exact (mul_lt_mul_iff_right₀ tp).mp (by linarith only [zz'] : t*(s^2+t^2)<t*(t*L))
      · have z' := mul_lt_mul_of_pos_left z tp; apply (mul_lt_mul_iff_left₀ lp).mp
        field_simp; linarith only [z']
    rw [test,←sq_lt_sq₀ zz.le (mul_pos tp lp).le,mul_pow,sq]; constructor <;> intro z
    · by_contra! h; have e := le_antisymm st h; subst t; nlinarith only [z]
    · nlinarith only [mul_pos (sq_pos_of_pos sp) (sub_pos.mpr ((sq_lt_sq₀ sp.le tp.le).mpr z))]
  · intro w hw; by_cases e : w=u
    · subst w; simp
    · have z := better w hw e; rw [best]; exact ⟨z.le,iff_of_false z.ne (Ne.symm e)⟩

end InformationTheory
