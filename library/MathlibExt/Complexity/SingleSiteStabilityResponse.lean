/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A one-vertex edit has an exact quadratic effect on cube noise stability.**
For a real table $f$, change its value by $t$ at $z$. The stability gain at rate $r$ is
$[2t(T_r f)(z)+t^2((1+r)/2)^n]/2^n$. If $f(z)\in\{-1,1\}$, with arbitrary real values
elsewhere, negating the value at $z$ does not increase stability if and only if
$f(z)(T_r f)(z)\ge((1+r)/2)^n$. The formula also applies
to the polynomial continuation of the noise kernel beyond the probabilistic interval.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.42, p. 53, defines noise stability, and Theorem 2.49, p.
56, gives its spectral expansion. The exact response to a one-site perturbation of a real cube
table and the sign-flip optimality test are proved here. -/
theorem single_site_stability_response {n : ℕ} (f : BoolCube n → ℝ) (z : BoolCube n) (r : ℝ) :
    let edit := fun (t : ℝ) x => f x+(if x=z then t else 0)
    let k := ((1+r)/2)^n
    (∀ t : ℝ, boolNoiseStab r (edit t)-boolNoiseStab r f = (2*t*boolNoiseOp r f z+t^2*k)/(2:ℝ)^n) ∧
      (f z=1 ∨ f z= -1 → (boolNoiseStab r (edit (-2*f z)) ≤ boolNoiseStab r f ↔
        k ≤ f z*boolNoiseOp r f z)) := by
  classical
  intro edit k
  let K := fun (x y : BoolCube n) => ∏ i, (1+r*cubeVal (x i)*cubeVal (y i))/2
  have sym x y : K x y=K y x := by apply prod_congr rfl; intro i _; ring
  have diag : K z z=k := by
    dsimp only [K,k]; simp_rw [mul_assoc r,cubeVal_mul_self,mul_one]; simp [div_pow]
  have op t x : boolNoiseOp r (edit t) x=boolNoiseOp r f x+K x z*t := by
    dsimp only [boolNoiseOp,edit,K]; simp_rw [mul_add,mul_ite,mul_zero,sum_add_distrib]; simp
  have delta t :
      boolNoiseStab r (edit t)-boolNoiseStab r f=(2*t*boolNoiseOp r f z+t^2*k)/(2:ℝ)^n := by
    dsimp only [boolNoiseStab]; rw [←expect_sub_distrib]; simp_rw [op]
    have each x : edit t x*(boolNoiseOp r f x+K x z*t)-f x*boolNoiseOp r f x =
        t*(K z x*f x)+(if x=z then t*(boolNoiseOp r f z+k*t) else 0) := by
      rw [sym z x]; by_cases e : x=z <;> simp [edit,e,diag] <;> ring
    simp_rw [each,expect_eq_sum_div_two_pow,sum_add_distrib,←mul_sum]
    simp only [sum_ite_eq',mem_univ,ite_true,ne_eq,pow_eq_zero_iff',OfNat.ofNat_ne_zero,
      false_and,not_false_eq_true,div_left_inj₀]
    change t*boolNoiseOp r f z+_=_; ring
  refine ⟨delta,?_⟩; intro sign
  have h := delta (-2*f z); have pos : 0<(2:ℝ)^n := by positivity
  have sqv : f z^2=1 := by rcases sign with e|e <;> rw [e] <;> norm_num
  rw [←sub_nonpos, h,div_le_iff₀ pos,zero_mul]; constructor <;> intro h <;>
    nlinarith only [h,congrArg (· * k) sqv]

end BooleanCube
