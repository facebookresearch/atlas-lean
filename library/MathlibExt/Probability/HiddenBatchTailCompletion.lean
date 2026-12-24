/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Completing the suppressed bins of two independent-sum surveys

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§2.2.3, Theorem 2.21, p. 22. Vadhan analyzes sums of independent bounded variables. The tail-only
completion threshold for differently sized batches is local. -/

@[expose] public section

namespace MathlibExt.Probability.HiddenBatchTailCompletion
open Polynomial

private noncomputable def euler (p : ℝ[X]) := X*derivative p

private theorem euler_top (p : ℝ[X]) : (euler p).leadingCoeff=p.leadingCoeff*p.natDegree := by
  simp [euler,leadingCoeff_derivative]

private theorem euler_bound (p : ℝ[X]) : (euler p).natDegree≤p.natDegree := by
  by_cases z : p.natDegree=0
  · simp [euler,derivative_eq_zero.mpr z]
  · have h := natDegree_mul_le (p := (X : ℝ[X])) (q := derivative p)
    rw [natDegree_X,natDegree_derivative] at h
    dsimp [euler]; omega

/-- **A tail-only comparison of unequal batch lengths can force all suppressed bins.**
Two independent-sum experiments use $k$ and $l$ draws from possibly different finite
count laws, each encoded by a polynomial taking value one at one. The largest possible
sum $D$ is shared. All counts up through $h$ go unreported, so the surviving bins of
the two histograms need only be proportional with one common scale. If $h$ plus the two
single-draw degrees is at most $D$, then the entire sum laws coincide and the scale is
one. The argument works for real coefficients without requiring nonnegativity. This
identifies the sum distribution, not the individual draw law or the hidden batch size.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§2.2.3, Theorem 2.21, p. 22. Vadhan considers sums of independent bounded variables. This completion
bound for two differently batched count surveys is derived here. -/
theorem complete (P Q : ℝ[X]) (k l h : ℕ) (p : 0 < P.natDegree) (q : 0 < Q.natDegree)
    (len : 2 ≤ k ∧ k < l) (same : k * P.natDegree = l * Q.natDegree) (small : h + P.natDegree +
        Q.natDegree ≤ k * P.natDegree)
    (np : P.eval 1 = 1) (nq : Q.eval 1 = 1) (a : ℝ) (tail : ∀ i : ℕ, h < i → (P ^ k).coeff i =
        a * (Q ^ l).coeff i) :
    a=1 ∧ P^k=Q^l := by
  let R := P^k-C a*Q^l
  have degree : R.natDegree≤h := natDegree_le_iff_coeff_eq_zero.mpr (fun i hi ↦ by
    simp only [R,coeff_sub,coeff_C_mul,tail i hi,sub_self])
  have pn : P≠0 := by intro e; simp [e] at p
  have qn : Q≠0 := by intro e; simp [e] at q
  suffices eq : R=0 by
    have full := sub_eq_zero.mp eq; have val := congrArg (fun f : ℝ[X] ↦ f.eval 1) full
    simp only [eval_pow,eval_mul,eval_C,np,nq,one_pow,mul_one] at val
    exact ⟨val.symm,by simpa [←val] using full⟩
  by_contra non
  let U := Q*euler R-C (l:ℝ)*euler Q*R
  have gap : R.natDegree<l*Q.natDegree := by omega
  have un : U≠0 := by
    intro z; have eq := congrArg leadingCoeff (sub_eq_zero.mp z)
    simp only [leadingCoeff_mul,leadingCoeff_C,euler_top] at eq
    have cancel : (R.natDegree:ℝ)=(l:ℝ)*Q.natDegree := by
      apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr qn)
          (leadingCoeff_ne_zero.mpr non))
      linear_combination eq
    exact gap.ne (by exact_mod_cast cancel)
  have ub : U.natDegree≤Q.natDegree+R.natDegree := by
    apply (natDegree_sub_le ..).trans; apply max_le
    · exact (natDegree_mul_le).trans (Nat.add_le_add_left (euler_bound R) _)
    · exact (natDegree_mul_le).trans (Nat.add_le_add_right ((natDegree_C_mul_le ..).trans
        (euler_bound Q)) _)
  let W := C (k:ℝ)*derivative P*Q-C (l:ℝ)*P*derivative Q
  have decomp : U=X*(P^(k-1)*W) := by
    have pk : P^k=P^(k-1)*P := by conv_lhs => rw [show k=(k-1)+1 by omega]; rw [pow_succ]
    have ql : Q^l=Q^(l-1)*Q := by conv_lhs => rw [show l=(l-1)+1 by omega]; rw [pow_succ]
    dsimp [U,euler,R,W]
    rw [derivative_sub,derivative_C_mul,derivative_pow,derivative_pow,pk,ql]
    ring
  have wn : W≠0 := by intro z; simp only [z,mul_zero] at decomp; exact un decomp
  rw [decomp,natDegree_mul X_ne_zero (mul_ne_zero (pow_ne_zero _ pn) wn),natDegree_X,
    natDegree_mul (pow_ne_zero _ pn) wn,natDegree_pow] at ub
  have mult := congrArg (fun j : ℕ ↦ j*P.natDegree) (show k-1+1=k by omega)
  simp only [Nat.add_mul,one_mul] at mult; omega

end MathlibExt.Probability.HiddenBatchTailCompletion
