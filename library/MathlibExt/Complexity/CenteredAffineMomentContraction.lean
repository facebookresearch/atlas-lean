/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open BooleanCube StatMech.Probability Real Finset Set
open scoped BigOperators
noncomputable section

private lemma two (q : ℝ) (hq : 2 < q) (a y : ℝ) :
    let r := (sqrt (q-1))⁻¹
    (|a+r*y|^q+|a-r*y|^q)/2 ≤ (a^2+y^2)^(q/2) := by
  intro r; let f (x : BoolCube 1) := a+y*cubeVal (x 0)
  have S (g : BoolCube 1 → ℝ) : (∑ x,g x)=g (fun _ => true)+g (fun _ => false) := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp g,Fintype.sum_bool]; rfl
  have moved (x : BoolCube 1) : boolNoiseOp r f x = a+r*y*cubeVal (x 0) := by
    dsimp only [boolNoiseOp]; rw [S]; simp only [Fin.prod_univ_one,f,cubeVal_true,cubeVal_false]
    cases b : x 0 <;> simp only [cubeVal_false,cubeVal_true] <;> ring
  have H := hypercontractivity_theorem f (p := 2) (q := q) (ρ := r) (by norm_num) hq.le
    (inv_nonneg.mpr (sqrt_nonneg _)) (by norm_num [r,one_div,sqrt_inv])
  dsimp only [bnt_qnorm,bnt_qnormPow,bnt_uexp] at H; rw [S,S] at H
  simp only [moved,f,Fintype.card_fin,pow_one,cubeVal_true,cubeVal_false,rpow_two,sq_abs,mul_one,
    mul_neg_one, ← sub_eq_add_neg] at H
  rw [show ((a+y)^2+(a-y)^2)/2=a^2+y^2 by ring] at H
  have K := rpow_le_rpow (rpow_nonneg (by positivity) _) H (by linarith : 0≤q)
  rw [one_div,rpow_inv_rpow (by positivity) (by linarith : q≠0), ← rpow_mul (by positivity)] at K
  convert K using 2; ring

/-- **A higher moment gives a sufficient multiplier for a centered affine test.**
Let a real finite-support input $X$ have mean zero, second moment one, and $q$-norm $C$
for a finite real $q>2$. Put $r=1/(C\sqrt{q-1})$. For every real offset $a$ and slope $b$,
the $q$-norm of $a+(r/2)bX$ is at most the quadratic norm of $a+bX$. If $X$ and $-X$
have the same law then $r$ itself also satisfies this bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 10.16, p. 290, in its finite-support case for finite real q>2.
The theorem gives the sufficient multiplier for a centered input and removes the factor of one
half under symmetry. The finite-law sign averaging used here is explicit. -/
theorem centered_affine_moment_contraction {A : Type*} [Fintype A] (w X : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (law : (∑ i, w i) = 1) (mean : (∑ i, w i * X i) = 0)
    (unit : (∑ i, w i * (X i) ^ 2) = 1) (q : ℝ) (hq : 2 < q) :
    let C := (∑ i, w i*|X i|^q)^(1/q)
    let r := 1/(C*sqrt (q-1))
    let good := fun s : ℝ => ∀ a b : ℝ, (∑ i, w i*|a+s*b*X i|^q)^(1/q) ≤
      sqrt (∑ i, w i*(a+b*X i)^2)
    good (r/2) ∧ ((∀ g : ℝ → ℝ, (∑ i, w i*g (X i)) = ∑ i, w i*g (-X i)) → good r) := by
  intro C r good; have qp : 0<q := by linarith
  have Dp : 0<∑ i,w i*|X i|^q := by
    by_contra! h
    have z : (∑ i,w i*|X i|^q)=0 := le_antisymm h
      (sum_nonneg fun i _ => mul_nonneg (hw i) (rpow_nonneg (abs_nonneg _) _))
    have all := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hw i) (rpow_nonneg (abs_nonneg _) _)).mp z
    have E i : w i*(X i)^2=0 := by
      rcases mul_eq_zero.mp (all i (mem_univ i)) with h|h
      · simp [h]
      · have ne : X i=0 := by by_contra ne; exact (rpow_pos_of_pos (abs_pos.mpr ne) _).ne' h
        simp [ne]
    simp_rw [E] at unit; simp at unit
  have cp : 0<C := rpow_pos_of_pos Dp _
  have Cq : C^q=∑ i,w i*|X i|^q := by dsimp only [C]; rw [one_div,rpow_inv_rpow Dp.le qp.ne']
  let φ := fun x : ℝ => |x|^q
  have cv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ,?_⟩; intro x _ y _ u v hu hv H
    change |u*x+v*y|^q ≤ u*|x|^q+v*|y|^q; have t := abs_add_le (u*x) (v*y)
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv] at t
    exact (rpow_le_rpow (abs_nonneg _) t qp.le).trans
      ((convexOn_rpow (by linarith : 1≤q)).2 (abs_nonneg x) (abs_nonneg y) hu hv H)
  have proof (a b : ℝ) :
      (∑ i,w i*((φ (a+r*b*X i)+φ (a-r*b*X i))/2))≤(a^2+b^2)^(q/2) := by
    let U := a^2+b^2; have un : 0≤U := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rcases un.eq_or_lt with zero|up
    · have aa : a=0 := by dsimp [U] at zero; nlinarith [sq_nonneg b,sq_nonneg a]
      have bb : b=0 := by dsimp [U] at zero; nlinarith [sq_nonneg b,sq_nonneg a]
      simp [aa,bb,φ,zero_rpow qp.ne',zero_rpow (by linarith : q/2≠0)]
    let z i := (|X i|/C)^2
    have ez : (∑ i,w i*(z i)^(q/2))=1 := by
      dsimp only [z]; simp_rw [← rpow_natCast_mul (div_nonneg (abs_nonneg _) cp.le),
        show ((2:ℕ):ℝ)*(q/2)=q by push_cast; ring,div_rpow (abs_nonneg _) cp.le,mul_div_assoc']
      rw [← sum_div,Cq,div_self Dp.ne']
    have one i := (convexOn_rpow (by linarith : 1≤q/2)).2 (show 1∈Ici (0:ℝ) by norm_num)
      (show z i∈Ici (0:ℝ) from sq_nonneg _) (div_nonneg (sq_nonneg a) up.le)
      (div_nonneg (sq_nonneg b) up.le) (show a^2/U+b^2/U=1 by rw [← add_div,div_self up.ne'])
    have point i : (φ (a+r*b*X i)+φ (a-r*b*X i))/2 ≤ U^(q/2)*(a^2/U+b^2/U*(z i)^(q/2)) := by
      have h := two q hq a (b*X i/C)
      have eq : (sqrt (q-1))⁻¹*(b*X i/C)=r*b*X i := by dsimp only [r]; ring
      dsimp only at h; rw [eq] at h; apply h.trans
      have H := mul_le_mul_of_nonneg_left (one i) (rpow_nonneg un (q/2))
      simp only [smul_eq_mul,mul_one,one_rpow,
        ← mul_rpow un (show 0≤a^2/U+b^2/U*z i by positivity)] at H
      convert H using 2; dsimp only [z]; simp only [div_pow,mul_pow,sq_abs]; field_simp
    have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i)
    simp only [mul_left_comm (w _) (U^(q/2)), ← mul_sum,mul_add,
      mul_left_comm (w _) (b^2/U),sum_add_distrib, ← sum_mul,law,ez,one_mul,mul_one] at h
    rw [← mul_add, ← add_div,div_self up.ne',mul_one] at h; exact h
  have finish (a b s : ℝ) (H : (∑ i,w i*φ (a+s*b*X i))≤(a^2+b^2)^(q/2)) :
      (∑ i,w i*φ (a+s*b*X i))^(1/q)≤sqrt (∑ i,w i*(a+b*X i)^2) := by
    have h := rpow_le_rpow
      (sum_nonneg fun i _ => mul_nonneg (hw i) (rpow_nonneg (abs_nonneg _) _)) H
      (one_div_pos.mpr qp).le
    rw [← rpow_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      show q/2*(1/q)=1/2 by field_simp, ← sqrt_eq_rpow] at h
    have e i : w i*(a+b*X i)^2=w i*a^2+2*a*b*(w i*X i)+b^2*(w i*(X i)^2) := by ring
    simpa only [e,sum_add_distrib, ← sum_mul, ← mul_sum,law,mean,unit,
      zero_mul,mul_zero,add_zero,one_mul,mul_one] using h
  constructor
  · intro a b; apply finish; apply le_trans _ (proof a b)
    have j := cv.map_sum_le (t := univ) (p := fun i => a-r*b*X i)
      (fun i _ => hw i) law (fun _ _ => mem_univ _)
    simp only [smul_eq_mul,mul_sub,mul_left_comm (w _) (r*b),sum_sub_distrib,
      ← sum_mul, ← mul_sum,law,mean,mul_zero,sub_zero,one_mul] at j
    have pt i : φ (a+r/2*b*X i)≤(φ (a+r*b*X i)+φ a)/2 := by
      convert cv.2 (mem_univ (a+r*b*X i)) (mem_univ a)
        (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num) using 1 <;>
        simp only [smul_eq_mul] <;> congr 1 <;> ring
    have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (pt i) (hw i)
    simp only [mul_div_assoc',mul_add,sum_add_distrib, ← sum_div, ← sum_mul,law,one_mul] at h ⊢
    linarith only [h,j]
  · intro sym a b; apply finish; apply le_trans _ (proof a b)
    have h := sym (fun y => φ (a+r*b*y)); simp only [mul_neg, ← sub_eq_add_neg] at h
    simp only [mul_div_assoc',mul_add,sum_add_distrib, ← sum_div]; linarith only [h]

end
end MathlibExt.Complexity
