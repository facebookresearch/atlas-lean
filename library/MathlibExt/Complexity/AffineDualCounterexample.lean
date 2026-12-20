/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset Filter StatMech.Probability BooleanCube
open scoped Topology

private lemma rad (p : ℝ) (hp : 1 < p) (p2 : p < 2) (a b : ℝ) :
    sqrt (a^2+(p-1)*b^2) ≤ ((|a+b|^p+|a-b|^p)/2)^(1/p) := by
  let r := sqrt (p-1); let f (x : BoolCube 1) := a+b*cubeVal (x 0)
  have S (g : BoolCube 1 → ℝ) : (∑ x,g x)=g (fun _ => true)+g (fun _ => false) := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp g,Fintype.sum_bool]; rfl
  have E x : boolNoiseOp r f x=a+r*b*cubeVal (x 0) := by
    dsimp only [boolNoiseOp]; rw [S]; simp only [Fin.prod_univ_one,f,cubeVal_true,cubeVal_false]
    cases h : x 0 <;> simp only [cubeVal_false,cubeVal_true] <;> ring
  have H := hypercontractivity_theorem (ρ := r) f hp.le p2.le (sqrt_nonneg (p-1))
    (by norm_num [r] : r≤sqrt ((p-1)/(2-1)))
  dsimp only [bnt_qnorm,bnt_qnormPow,bnt_uexp] at H; rw [S,S] at H
  simp only [E,f,Fintype.card_fin,pow_one,cubeVal_true,cubeVal_false,rpow_two,sq_abs,mul_one,
    mul_neg_one, ← sub_eq_add_neg] at H
  rw [← sqrt_eq_rpow] at H; convert H using 2
  dsimp only [r]; nlinarith only [congrArg (· * b^2) (sq_sqrt (sub_nonneg.mpr hp.le))]

/-- **Affine moment contraction need not persist when the exponents are reversed.**
For every finite real $1<p<2$ put $q=p/(p-1)$. On four outcomes there is a symmetric
mean-zero real input $X$ and a multiplier $0<r<1$ such that $\|a+rbX\|_2\le\|a+bX\|_p$
for all real $a,b$, but $r\|X\|_q>\|X\|_2$. Thus the conjugate-exponent inequality already
fails with zero offset. The four probabilities are strictly positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.4(b), p. 314, which asks for a counterexample to the
converse of Proposition 10.8 for each 1<p<2. The finite symmetric four-outcome construction and
choice of multiplier are proved here. -/
theorem affine_dual_counterexample (p : ℝ) (hp : 1 < p) (p2 : p < 2) :
    let q := p/(p-1)
    ∃ (w X : Bool × Bool → ℝ) (r : Set.Ioo (0:ℝ) 1),
      (∀ i, 0 < w i) ∧ (∑ i,w i)=1 ∧ (∀ i j, w (!i,j)=w (i,j) ∧ X (!i,j)= -X (i,j)) ∧
      (∑ i,w i*X i)=0 ∧
      let N := fun (h : ℝ) (f : Bool × Bool → ℝ) => (∑ i,w i*|f i|^h)^(1/h)
      (∀ a b : ℝ, N 2 (fun i => a+r*b*X i) ≤ N p (fun i => a+b*X i)) ∧
        N 2 X < r*N q X := by
  intro q; have pp : 0<p := by linarith
  have qp : 2<q := (lt_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  let r := sqrt ((p-1)/2); have rp : 0<r := sqrt_pos.mpr (by linarith)
  have rs : r^2=(p-1)/2 := sq_sqrt (by linarith)
  have rt : r<1 := by nlinarith
  obtain ⟨M,m1,large⟩ : ∃ M : ℝ, 1<M ∧ (2/r)^q < M^(q-2) :=
    ((eventually_gt_atTop (1:ℝ)).and
      ((tendsto_rpow_atTop (by linarith : 0<q-2)).eventually (eventually_gt_atTop _))).exists
  let δ := 1/M^2; have pos : 0<δ := by dsimp [δ]; positivity
  have lt : δ<1 := (div_lt_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
  let m := (1-δ)+δ*M
  have m1' : 1≤m := by dsimp [m]; nlinarith [mul_nonneg pos.le (sub_nonneg.mpr m1.le)]
  let V := (1-δ)+δ*M^2
  have V2 : V≤2 := by dsimp [V,δ]; field_simp; nlinarith
  let w := fun z : Bool × Bool => (if z.2 then δ else 1-δ)/2
  let X := fun z : Bool × Bool => (if z.1 then 1 else -1 : ℝ)*(if z.2 then M else 1)
  refine ⟨w,X,⟨r,rp,rt⟩,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩; cases j <;> simp [w] <;> linarith
  · simp [w,Fintype.sum_prod_type]; ring
  · intro i j; cases i <;> cases j <;> simp [w,X]
  · simp [w,X,Fintype.sum_prod_type]; ring
  intro N
  have norm (h : ℝ) a b : N h (fun i => a+b*X i) =
      ((1-δ)*((|a+b|^h+|a-b|^h)/2)+δ*((|a+b*M|^h+|a-b*M|^h)/2))^(1/h) := by
    dsimp only [N]; congr 1; simp [w,X,Fintype.sum_prod_type]; ring
  have quad a b : N 2 (fun i => a+b*X i)=sqrt (a^2+b^2*V) := by
    rw [norm, ← sqrt_eq_rpow]; congr 1; simp only [rpow_two,sq_abs,V]; ring
  constructor
  · intro a b; rw [quad,norm]
    have base := rad p hp p2 a (b*m)
    apply (sqrt_le_sqrt (show a^2+(r*b)^2*V ≤ a^2+(p-1)*(b*m)^2 by
      rw [mul_pow,rs,mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left V2 (show 0≤(p-1)/2*b^2 by positivity),
        mul_nonneg (show 0≤(p-1)*b^2 by positivity) (show 0≤m^2-1 by nlinarith)] )).trans
    apply base.trans; apply rpow_le_rpow (by positivity) _ (one_div_pos.mpr pp).le
    let φ := fun x : ℝ => |x|^p
    have J (u v : ℝ) : φ ((1-δ)*u+δ*v)≤(1-δ)*φ u+δ*φ v := by
      have t := abs_add_le ((1-δ)*u) (δ*v)
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr lt.le),abs_of_pos pos] at t
      exact (rpow_le_rpow (abs_nonneg _) t pp.le).trans
        ((convexOn_rpow hp.le).2 (abs_nonneg u) (abs_nonneg v) (sub_nonneg.mpr lt.le) pos.le
          (by ring))
    have plus := J (a+b) (a+b*M); have minus := J (a-b) (a-b*M)
    rw [show (1-δ)*(a+b)+δ*(a+b*M)=a+b*m by dsimp [m]; ring] at plus
    rw [show (1-δ)*(a-b)+δ*(a-b*M)=a-b*m by dsimp [m]; ring] at minus
    dsimp only [φ] at plus minus; linarith only [plus,minus]
  · have Q : N 2 X=sqrt (0^2+1^2*V) := by simpa only [zero_add,one_mul] using quad 0 1
    have P : N q X=((1-δ)*((|0+1|^q+|0-1|^q)/2)+δ*((|0+1*M|^q+|0-1*M|^q)/2))^(1/q) := by
      simpa only [zero_add,one_mul] using norm q 0 1
    rw [Q,P]
    have mq : δ*M^q=M^(q-2) := by rw [rpow_sub (by linarith : 0<M),rpow_two]; dsimp [δ]; ring
    have powB : (2/r)^q < (1-δ)+δ*M^q := by rw [mq]; linarith
    have normB := rpow_lt_rpow (rpow_nonneg (by positivity : 0≤2/r) _) powB
      (one_div_pos.mpr (by linarith : 0<q))
    rw [one_div,rpow_rpow_inv (by positivity) (by linarith : q≠0)] at normB
    simp only [zero_add,zero_sub,one_mul,zero_pow (by decide : 2≠0),one_pow,abs_one,abs_neg,
      one_rpow,abs_of_pos (by linarith : 0<M)]
    have bound : sqrt V<2 := by
      nlinarith only [V2,sq_sqrt (show 0≤V by dsimp [V]; positivity),sqrt_nonneg V]
    have K := (div_lt_iff₀ rp).mp normB; convert bound.trans K using 1; ring

end MathlibExt.Complexity
