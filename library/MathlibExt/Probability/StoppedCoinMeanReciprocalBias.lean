/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A reciprocal-duration diagnostic for stopped sample means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and their average, pp. 22–23; §3.4, binary computation trees, pp.
59–60. Vadhan discusses averages of repeated trials and binary computation trees. The
terminal-polynomial bias diagnostic and unbiasedness criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.StoppedCoinMeanReciprocalBias
open Polynomial Finset

/-- **Terminal-path weight for a stopped coin experiment.** For fresh iid Bernoulli($X$) draws
with any auxiliary randomization independent of the draws and the bias, a terminal path with $a$
positive and $b$ negative draws has bias-dependent mass proportional to $X^a(1-X)^b$. The
coefficient can count paths or include random decisions independent of the draws and the bias.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and their average, pp. 22–23; §3.4, binary computation trees, pp.
59–60. Vadhan discusses independent decision repetitions and trees of coin choices. This terminal
path polynomial is defined here. -/
noncomputable def weight (c : ℝ) (a b : ℕ) : ℝ[X] := C c*X^a*(1-X)^b

private theorem identity (c : ℝ) (a b : ℕ) :
    X*(1-X)*derivative (weight c a b)=(C (a:ℝ)-C ((a:ℝ)+b)*X)*weight c a b := by
  have one (n : ℕ) : (X : ℝ[X])*derivative (X^n)=C (n:ℝ)*X^n := by
    cases n with
    | zero => simp
    | succ n => rw [derivative_pow_succ]; simp [pow_succ]; ring
  have two (n : ℕ) : (1-X : ℝ[X])*derivative ((1-X)^n)= -C (n:ℝ)*(1-X)^n := by
    cases n with
    | zero => simp
    | succ n => rw [derivative_pow_succ]; simp [pow_succ]; ring
  dsimp only [weight]; simp only [derivative_mul,derivative_C,zero_mul,zero_add,map_add]
  linear_combination (1-X)*C c*(1-X)^b*one a + X*C c*X^a*two b

/-- **Bias equals the derivative of the expected reciprocal duration multiplied by
$X(1-X)$.** Take fresh iid Bernoulli($X$)
draws with any auxiliary randomization independent of the draws and the bias. For a finite
normalized collection of terminal paths of these draws, each with a positive total draw count, let
$M$ be the expected fraction of positive draws and $R$ the expected reciprocal draw count, as
polynomials in the coin bias. Then $M-X=X(1-X)R'$. In particular, on the entire open unit interval
the empirical fraction is unbiased exactly when $R$ is a constant polynomial. The normalization is
polynomial, so randomized internal choices with bias-independent probabilities are allowed. Signed
weights satisfy the same algebraic identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and their average, pp. 22–23; §3.4, binary computation trees, pp.
59–60. Vadhan averages independent decisions and represents coin histories by a tree. The stopped
empirical fraction identity and global unbiasedness criterion are proved here. -/
theorem diagnostic {I : Type*} [Fintype I] (c : I → ℝ) (a b : I → ℕ)
    (long : ∀ i, 0 < a i + b i) (norm : (∑ i, weight (c i) (a i) (b i)) = 1) :
    let W := fun i ↦ weight (c i) (a i) (b i); let n := fun i ↦ (a i:ℝ)+b i
    let R := ∑ i,C ((n i)⁻¹)*W i; let M := ∑ i,C ((a i:ℝ)/n i)*W i
    M-X=X*(1-X)*derivative R ∧
      ((∀ p ∈ Set.Ioo (0:ℝ) 1,M.eval p=p) ↔ ∃ z : ℝ,R=C z) := by
  classical
  intro W n R M
  have nz i : n i≠0 := by have h := long i; dsimp [n]; exact_mod_cast h.ne'
  have cell i : (X*(1-X))*derivative (C ((n i)⁻¹)*W i)=C ((a i:ℝ)/n i)*W i-X*W i := by
    rw [derivative_C_mul]; have h := identity (c i) (a i) (b i)
    change X*(1-X)*derivative (W i)=(C (a i:ℝ)-C (n i)*X)*W i at h
    have eq : C ((n i)⁻¹)*C (n i)=(1 : ℝ[X]) := by rw [← map_mul,inv_mul_cancel₀ (nz i),map_one]
    rw [div_eq_mul_inv,map_mul]; linear_combination C ((n i)⁻¹)*h - X*W i*eq
  have main : M-X=X*(1-X)*derivative R := by
    dsimp only [R]; rw [derivative_sum,mul_sum]; simp_rw [cell,sum_sub_distrib,← mul_sum]
    change M-X=M-X*(∑ i,weight (c i) (a i) (b i)); rw [norm,mul_one]
  refine ⟨main,?_⟩; constructor
  · intro exactMean
    have eq : M=X := M.eq_of_infinite_eval_eq X
      ((Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).mono (by
        intro p hp; simpa using exactMean p hp))
    rw [eq,sub_self] at main; have other : (1-X : ℝ[X])≠0 := by
      intro z; have v := congrArg (fun f : ℝ[X] ↦ f.eval 0) z; norm_num at v
    have zero := (mul_eq_zero.mp main.symm).resolve_left (mul_ne_zero X_ne_zero other)
    exact ⟨_,eq_C_of_derivative_eq_zero zero⟩
  · rintro ⟨z,eq⟩ p _; rw [eq,derivative_C,mul_zero] at main
    rw [sub_eq_zero.mp main,eval_X]

end MathlibExt.Probability.StoppedCoinMeanReciprocalBias
