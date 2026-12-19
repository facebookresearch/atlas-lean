/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Sharpness of the Hurwitz constant at the conjugate golden ratio -/

namespace MetaMathlibExt
open Real

private lemma normBound (r : ℚ) :
    1 ≤ (r.den : ℝ)^2 * |goldenConj - r| * |goldenRatio - r| := by
  let z : ℤ := r.num^2 - r.num*r.den - (r.den : ℤ)^2
  have den : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have E : (z : ℝ) = (r.den : ℝ)^2 * ((goldenConj-r)*(goldenRatio-r)) := by
    have P : (goldenConj-r)*(goldenRatio-r) = (r:ℝ)^2-r-1 := by
      calc _ = goldenConj*goldenRatio - (goldenRatio+goldenConj)*r + (r:ℝ)^2 := by ring
           _ = _ := by rw [goldenConj_mul_goldenRatio,goldenRatio_add_goldenConj]; ring
    dsimp [z]; push_cast; rw [P,Rat.cast_def]; field_simp
  have nz : z ≠ 0 := by
    intro e; rw [e,Int.cast_zero] at E
    exact (mul_ne_zero (pow_ne_zero 2 den.ne') (mul_ne_zero
      (sub_ne_zero.mpr (goldenConj_irrational.ne_rat r))
      (sub_ne_zero.mpr (goldenRatio_irrational.ne_rat r)))) E.symm
  have absE := congrArg abs E
  simp only [abs_mul,abs_of_nonneg (sq_nonneg (r.den : ℝ))] at absE
  rw [← mul_assoc] at absE
  rw [← absE]; exact_mod_cast Int.one_le_abs nz

/-- **Only finitely many rationals improve the Hurwitz constant at the conjugate golden ratio.**
Put $\alpha=(1-\sqrt5)/2$. For any $0<C<1/\sqrt5$, only finitely many reduced rationals $p/q$
satisfy $|\alpha-p/q|<C/q^2$, with positive denominator $q$.

Source: P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
§14.1, Theorem 14.2(c), p. 80. -/
public theorem hurwitz_conjugate_golden_finite_improvements (C : ℝ) (hC : 0 < C)
    (hsmall : C < 1 / √5) : {r : ℚ | |goldenConj - r| < C / (r.den : ℝ)^2}.Finite := by
  let δ := 1 / C - √5
  have dpos : 0 < δ := by
    dsimp [δ]; apply sub_pos.mpr; apply (lt_div_iff₀ hC).mpr
    linarith [(lt_div_iff₀ (by positivity : 0 < √(5:ℝ))).mp hsmall]
  obtain ⟨B,hB⟩ := exists_nat_gt (C / δ)
  obtain ⟨A,hA⟩ := exists_nat_gt ((|goldenConj|+C)*B)
  let f (r : ℚ) := (r.num,r.den)
  apply Set.Finite.of_finite_image (f := f) _ (fun x _ y _ h ↦
    Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  apply ((Set.finite_Icc (-(A:ℤ)) A).prod (Set.finite_Iic B)).subset
  rintro _ ⟨r,h,rfl⟩; change |goldenConj-r| < C/(r.den:ℝ)^2 at h
  have q1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have den : 0 < (r.den:ℝ) := by linarith
  have sq1 : (1:ℝ) ≤ (r.den:ℝ)^2 := by nlinarith
  have H := (lt_div_iff₀ (sq_pos_of_pos den)).mp h
  have tri := abs_sub_le goldenRatio goldenConj (r:ℝ)
  rw [goldenRatio_sub_goldenConj,abs_of_nonneg (Real.sqrt_nonneg _)] at tri
  have lb : δ ≤ |goldenConj-r| := by
    dsimp [δ]; rw [sub_le_iff_le_add, div_le_iff₀ hC]
    have := calc 1 ≤ (r.den:ℝ)^2 * |goldenConj-r| * |goldenRatio-r| := normBound r
                 _ ≤ C * |goldenRatio-r| := by gcongr; linarith
                 _ ≤ C * (√5 + |goldenConj-r|) := by gcongr
    linarith
  have qb : (r.den:ℝ) < B := by
    apply lt_trans _ hB; apply (lt_div_iff₀ dpos).mpr
    have := mul_le_mul_of_nonneg_right lb (sq_nonneg (r.den:ℝ))
    nlinarith [mul_nonneg dpos.le (show 0 ≤ (r.den:ℝ)^2-r.den by nlinarith)]
  have err : |goldenConj-r| < C := lt_of_le_of_lt
    (le_mul_of_one_le_right (abs_nonneg _) sq1) H
  have val : |(r:ℝ)| ≤ |goldenConj|+C := by
    have := abs_sub_le (r:ℝ) goldenConj 0; rw [sub_zero,sub_zero,abs_sub_comm] at this; linarith
  have num : |(r.num:ℝ)| < A := by
    have e : (r:ℝ) * r.den = r.num := by rw [Rat.cast_def]; field_simp
    rw [← e,abs_mul,abs_of_pos den]; exact (mul_le_mul val qb.le den.le (by positivity)).trans_lt hA
  have nb : |r.num| ≤ (A:ℤ) := by exact_mod_cast num.le
  exact ⟨abs_le.mp nb,by exact_mod_cast qb.le⟩

end MetaMathlibExt
