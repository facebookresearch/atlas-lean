/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **One noisy cube observation admits a unique unbiased squared-loss score for bit denoising.**
Let $0<r\le1$. For each fixed clean sign vector $x$, the noisy vector $Y$ independently flips
each coordinate of $x$ with probability $(1-r)/2$; write $T_r$ for expectation under this law
(`boolNoiseOp r`). Let $g$ be any real function on the cube, an estimate of the clean sign $x_i$,
and write $A,D$ for the average and half-difference of $g(y)$ and its value after flipping bit
$i$. Then $v(y)=y_i(A/r+rD)$ satisfies $T_r v(x)=x_i\,T_r g(x)$ for every $x$. The score
$h(y)=1+g(y)^2-2v(y)$ satisfies $T_r h(x)=T_r[(g-x_i)^2](x)$ for every $x$, and $h$ is the
only real function on the cube with this property.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, gives the noise operator's degree multipliers.
The conjugation of coordinate-sign multiplication by invertible noise and the unique observable
estimating the conditional squared loss of an arbitrary bit denoiser at every clean input are
proved here; neither the estimator nor its uniqueness is stated there. -/
theorem cube_bit_denoising_risk_score {n : ℕ} (i : Fin n) (g : BoolCube n → ℝ) (r : ℝ)
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    let a := fun y => (g y+g (flipCoord y i))/2
    let d := fun y => (g y-g (flipCoord y i))/2
    let v := fun y => cubeVal (y i)*(a y/r+r*d y)
    let h := fun y => 1+g y^2-2*v y
    let risk := fun x => boolNoiseOp r (fun y => (g y-cubeVal (x i))^2) x
    (∀ x,boolNoiseOp r v x=cubeVal (x i)*boolNoiseOp r g x) ∧
      boolNoiseOp r h=risk ∧ ∀ u,boolNoiseOp r u=risk ↔ u=h := by
  classical
  intro a d v h risk
  let f := fun y => a y/r+r*d y
  have sgn (F : BoolCube n → ℝ) S : boolFourierCoeff n (fun y => cubeVal (y i)*F y) S=
      boolFourierCoeff n F (if i∈S then S.erase i else insert i S) := by
    simp only [boolFourierCoeff_eq_expect]; apply expect_congr rfl; intro y _; split_ifs with hi
    · rw [cubeChi,←mul_prod_erase S (fun j => cubeVal (y j)) hi,cubeChi]
      linear_combination (F y*(∏ j∈S.erase i,cubeVal (y j)))*(cubeVal_mul_self (y i))
    · rw [cubeChi,cubeChi,prod_insert hi]; ring
  have coef S : boolFourierCoeff n f S=(if i∈S then r else r⁻¹)*boolFourierCoeff n g S := by
    have e y : f y=(1/(2*r))*(g y+g (flipCoord y i))+(r/2)*(g y-g (flipCoord y i)) := by
      dsimp only [f,a,d]; ring
    rw [funext e,boolFourierCoeff_add,boolFourierCoeff_const_mul,boolFourierCoeff_const_mul,
      boolFourierCoeff_add,boolFourierCoeff_sub,boolFourierCoeff_comp_flipCoord]
    split_ifs <;> field_simp [hr.1.ne'] <;> ring
  have clean : boolNoiseOp r v=(fun x => cubeVal (x i)*boolNoiseOp r g x) := by
    apply boolFourierCoeff_injective; funext S
    change boolFourierCoeff n (boolNoiseOp r (fun y => cubeVal (y i)*f y)) S=_
    rw [boolFourierCoeff_boolNoiseOp,sgn,sgn,coef,boolFourierCoeff_boolNoiseOp]; by_cases hi : i∈S
    · simp only [ite_eq_left hi,notMem_erase,ite_false]
      have recu : S.card=(S.erase i).card+1 := by
        rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; omega
      rw [recu,pow_succ]; field_simp [hr.1.ne']
    · simp [hi,pow_succ]; ring
  have unbiased x : boolNoiseOp r h x=risk x := by
    let K := fun y : BoolCube n => ∏ j, (1+r*cubeVal (x j)*cubeVal (y j))/2
    have c := congrFun clean x; change (∑ y,K y*v y)=cubeVal (x i)*(∑ y,K y*g y) at c
    have mass := congrFun (boolNoiseOp_const (n := n) r 1) x
    change (∑ y,K y*1)=1 at mass; simp only [mul_one] at mass
    change (∑ y,K y*(1+g y^2-2*v y))=∑ y,K y*(g y-cubeVal (x i))^2
    have e y : K y*(g y-cubeVal (x i))^2=K y+K y*g y^2-(2*cubeVal (x i))*(K y*g y) := by
      linear_combination K y*(cubeVal_mul_self (x i))
    simp_rw [e,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib];
    have eq y : K y*(2*v y)=2*(K y*v y) := by ring
    simp_rw [eq,←mul_sum,c]; ring
  refine ⟨congrFun clean,funext unbiased,?_⟩; intro u; rw [←funext unbiased]; constructor
  · intro eq; have e := congrArg (boolNoiseOp r⁻¹) eq
    simpa [boolNoiseOp_boolNoiseOp,hr.1.ne'] using e
  · rintro rfl; rfl

end BooleanCube
