/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Polynomial Real

private lemma lowering (k : ℕ) : derivative (hermite (k+1)) = (k+1 : ℤ[X])*hermite k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hermite_succ (k+1),derivative_sub,derivative_mul,ih]
    rw [derivative_mul,hermite_succ k]; simp only [derivative_X,one_mul,derivative_add,
      derivative_one,derivative_natCast,zero_add,zero_mul,zero_add,Nat.cast_succ]; ring

/-- **Hermite tests are eigenfunctions of the Gaussian differential operator.**
For each nonnegative integer $k$, let $H_k$ be the probabilists' Hermite polynomial and
$h_k=H_k/\sqrt{k!}$. The derivatives of $H_{k+1}$ and $h_{k+1}$ are respectively
$(k+1)H_k$ and $\sqrt{k+1}\,h_k$. The next polynomial satisfies
$H_{k+2}(x)=xH_{k+1}(x)-(k+1)H_k(x)$. For every $k$, the operation $g\mapsto xg'-g''$
multiplies $H_k$ by $k$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.10(a–c), pp. 370–371, which asks for the derivative,
recursion and differential equation for the probabilists’ Hermite polynomials. Both unnormalized
and normalized derivative statements are proved here. -/
theorem hermite_test_generator (k : ℕ) (x : ℝ) :
    let H := fun (j : ℕ) (t : ℝ) => aeval t (hermite j)
    let h := fun (j : ℕ) (t : ℝ) => H j t / sqrt (j.factorial : ℝ)
    HasDerivAt (H (k+1)) ((k+1)*H k x) x ∧
      HasDerivAt (h (k+1)) (sqrt (k+1)*h k x) x ∧
      H (k+2) x = x*H (k+1) x-(k+1)*H k x ∧
      x*deriv (H k) x-deriv (deriv (H k)) x=k*H k x := by
  intro H h
  have low j t : HasDerivAt (H (j+1)) ((j+1)*H j t) t := by
    have A := (hermite (j+1)).hasDerivAt_aeval t
    rw [lowering] at A; simpa only [map_mul,map_add,map_one,map_natCast] using A
  have pos : 0 < (k.factorial:ℝ) := by positivity
  have step : sqrt ((k+1).factorial:ℝ)=sqrt (k+1)*sqrt (k.factorial:ℝ) := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,sqrt_mul (by positivity)]
  refine ⟨low k x,?_,?_,?_⟩
  · convert (low k x).div_const (sqrt ((k+1).factorial:ℝ)) using 1
    rw [step]; dsimp only [h]; field_simp; rw [sq_sqrt (by positivity)]
  · dsimp only [H]; rw [hermite_succ (k+1),lowering]
    simp only [map_sub,map_mul,aeval_X,map_add,map_natCast,map_one]
  · cases k with
    | zero => simp [H,hermite_zero]
    | succ k =>
      have D : deriv (H (k+1))=fun t => (k+1:ℝ)*H k t := funext fun t => (low k t).deriv
      rw [D,deriv_const_mul]; swap
      · exact (hermite k).differentiableAt_aeval
      dsimp only [H]; rw [Polynomial.deriv_aeval,hermite_succ k]; simp; ring

end MathlibExt.Complexity
