/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **The joint Laplace transform of random Walsh coefficients splits over the inputs.**
Choose every output sign independently and uniformly on the $N=2^n$ point cube. For
weights $w_S$, the exponential moment of $\sum_S w_S\widehat f(S)$ is the product over $x$
of $\cosh(\sum_S w_S\chi_S(x)/N)$. For two distinct frequencies with weights $u,v$, the
factors at $(u+v)/N$ and $(u-v)/N$ occur equally often.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.7, p. 35, asks for the mean and variance of each Walsh
coefficient of a uniformly random sign table. The joint Laplace transform of arbitrary real
coefficient combinations and its two-distinct-frequency specialization are proved here. -/
theorem random_walsh_joint_laplace (n : ℕ) :
    let N := (2:ℝ)^n
    let C := fun (b : BoolCube n → Bool) => boolFourierCoeff n (fun x => cubeVal (b x))
    (∀ w : Finset (Fin n) → ℝ, (𝔼 b,exp (∑ S,w S*C b S))=
      ∏ x : BoolCube n,cosh ((∑ S,w S*cubeChi n S x)/N)) ∧
      ∀ (S T : Finset (Fin n)), S≠T → ∀ u v : ℝ,
        (𝔼 b,exp (u*C b S+v*C b T)) =
          (cosh ((u+v)/N)*cosh ((u-v)/N))^(Fintype.card (BoolCube n)/2) := by
  classical
  intro N C
  have independent (a : BoolCube n → ℝ) :
      (𝔼 b : BoolCube n → Bool, exp (∑ x,cubeVal (b x)*a x))=∏ x,cosh (a x) := by
    rw [Fintype.expect_eq_sum_div_card]; simp_rw [Real.exp_sum]
    rw [←Fintype.prod_sum (fun x (b : Bool) => exp (cubeVal b*a x))]
    simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    have card : (∏ _ : BoolCube n,(2:ℝ))=2^(2^Fintype.card (Fin n)) := by
      simp [BoolCube]
    rw [←card,←prod_div_distrib]
    apply prod_congr rfl; intro x _; rw [Fintype.sum_bool,cosh_eq]; simp
  have cf b S : C b S=(∑ x,cubeVal (b x)*cubeChi n S x)/N := boolFourierCoeff_eq_sum_div_two_pow ..
  constructor
  · intro w; rw [←independent]; apply expect_congr rfl; intro b _; congr 1
    simp_rw [cf,mul_div_assoc',mul_sum,←sum_div]; rw [sum_comm]; apply congrArg (·/N)
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro S _; ring
  · intro S T ne u v
    let A := univ.filter fun x : BoolCube n => cubeChi n S x=cubeChi n T x
    let B := univ.filter fun x : BoolCube n => cubeChi n S x≠cubeChi n T x
    have orth := sum_cubeChi_mul_cubeChi_eq_ite S T; rw [ite_eq_right ne] at orth
    have e x : cubeChi n S x*cubeChi n T x = (if cubeChi n S x=cubeChi n T x then (1:ℝ) else 0)-
        (if cubeChi n S x≠cubeChi n T x then 1 else 0) := by
      rcases cubeChi_eq_one_or_neg_one S x with h|h <;>
        rcases cubeChi_eq_one_or_neg_one T x with g|g <;> norm_num [h,g]
    simp_rw [e,sum_sub_distrib,sum_boole] at orth
    have eq : A.card=B.card := by exact_mod_cast sub_eq_zero.mp orth
    have size : A.card+B.card=Fintype.card (BoolCube n) := by
      simpa [A,B] using card_filter_add_card_filter_not (s := (univ : Finset (BoolCube n)))
        (fun x => cubeChi n S x=cubeChi n T x)
    let a := fun x => (u*cubeChi n S x+v*cubeChi n T x)/N
    have t b : u*C b S+v*C b T=∑ x,cubeVal (b x)*a x := by
      simp_rw [cf,a,mul_div_assoc',mul_sum,←sum_div,←add_div,←sum_add_distrib]; congr 1
      apply sum_congr rfl; intro x _; ring
    simp_rw [t]; rw [independent]
    have val x : cosh (a x) =
        if cubeChi n S x=cubeChi n T x then cosh ((u+v)/N) else cosh ((u-v)/N) := by
      have ev (p q : ℝ) (h : p=q ∨ p= -q) : cosh p=cosh q := by rcases h with h|h <;> simp [h]
      rcases cubeChi_eq_one_or_neg_one S x with h|h <;>
        rcases cubeChi_eq_one_or_neg_one T x with g|g
      all_goals dsimp only [a]; rw [h,g]; norm_num
      all_goals apply ev; first | (left; ring; done) | (right; ring)
    simp_rw [val]; rw [prod_ite]; simp only [prod_const]; change _^A.card*_^B.card=_
    rw [mul_pow,show A.card=Fintype.card (BoolCube n)/2 by omega,
      show B.card=Fintype.card (BoolCube n)/2 by omega]

end BooleanCube
