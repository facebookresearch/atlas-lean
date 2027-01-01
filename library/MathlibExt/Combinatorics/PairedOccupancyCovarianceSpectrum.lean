/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Covariance spectra for two readers of a thinned directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash tables, pp. 66–67; §3.5.4, pairwise moment sums, pp. 68–69. Vadhan analyzes
static hashing and pairwise sampling moments. The two-reader occupancy curve and its load-spectrum
inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairedOccupancyCovarianceSpectrum
open Finset Polynomial

/-- **Covariance curve of two occupancy totals for independently thinned keys.** Each
key is absent with probability $x$. For a bucket of load $m$ its occupancy variance is
$x^m(1-x^m)$. The readers are independent conditional on the entire occupancy vector.
Their conditional means for each bucket are affine in its own occupancy with contrasts
$u,v$, so the bucket contributes $uv$ times that variance. Different buckets have
independent occupancies. Additive detector offsets do not contribute to covariance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash tables, pp. 66–67; §3.5.4, pairwise moment sums, pp. 68–69. Vadhan counts
hash bucket collisions and analyzes second moments. The paired occupancy readout with private
efficiencies is defined here. -/
noncomputable def curve {I : Type*} [Fintype I] (m : I → ℕ) (u v : I → ℝ) (x : ℝ) :=
  ∑ i,u i*v i*(x^(m i)-x^(2*m i))

private noncomputable def poly {I : Type*} [Fintype I] (m : I → ℕ) (w : I → ℝ) : ℝ[X] :=
  ∑ i,C (w i)*X^(m i)

private theorem evaluate {I : Type*} [Fintype I] (m : I → ℕ) (u v : I → ℝ) (x : ℝ) :
    let P := poly m (fun i ↦ u i*v i)
    curve m u v x=(P-P.comp (X^2)).eval x := by
  intro P; simp only [P,poly,eval_sub,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_comp]
  unfold curve; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; rw [pow_mul]; ring

/-- **The two-reader curve identifies each efficiency-weighted positive load class.**
For two finite directories with natural loads and arbitrary real reader contrasts, the
curves agree at all interior deletion probabilities precisely when the sums of contrast
products at each positive load agree. No equality at load zero is needed. The doubling of
exponents does not make different positive load spectra indistinguishable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash tables, pp. 66–67; §3.5.4, pairwise moment sums, pp. 68–69. Vadhan analyzes
bucketed keys and sampling moments. The identifiability of the two-reader covariance spectrum is
proved here. -/
theorem fibers {I J : Type*} [Fintype I] [Fintype J] (m : I → ℕ) (n : J → ℕ)
    (u v : I → ℝ) (a b : J → ℝ) :
    (∀ x : ℝ,0 < x → x < 1 → curve m u v x=curve n a b x) ↔
      ∀ k : ℕ,0 < k → (∑ i ∈ univ.filter (fun i ↦ m i=k),u i*v i)=
        ∑ j ∈ univ.filter (fun j ↦ n j=k),a j*b j := by
  classical
  let P := poly m (fun i ↦ u i*v i); let Q := poly n (fun j ↦ a j*b j)
  let D := P-Q
  have value x : curve m u v x-curve n a b x=(D-D.comp (X^2)).eval x := by
    rw [evaluate,evaluate]; simp only [D,P,Q,sub_comp,eval_sub]; ring
  have coeff (k : ℕ) : D.coeff k=(∑ i ∈ univ.filter (fun i ↦ m i=k),u i*v i)-
      ∑ j ∈ univ.filter (fun j ↦ n j=k),a j*b j := by
    simp only [D,P,Q,poly,coeff_sub,finsetSum_coeff,coeff_C_mul_X_pow,sum_filter]; simp [eq_comm]
  constructor
  · intro same; have zero : D-D.comp (X^2)=0 := by
      apply eq_zero_of_infinite_isRoot; apply (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono
      intro x hx; change (D-D.comp (X^2)).eval x=0; rw [← value,same x hx.1 hx.2,sub_self]
    have eq := sub_eq_zero.mp zero; have deg := congrArg natDegree eq
    rw [natDegree_comp,natDegree_pow,natDegree_X] at deg
    intro k pk; apply sub_eq_zero.mp; rw [← coeff]; apply coeff_eq_zero_of_natDegree_lt; omega
  · intro same; have zero k (hk : 0<k) : D.coeff k=0 := by rw [coeff,same k hk,sub_self]
    have const : D=C (D.coeff 0) := by
      ext k; cases k with
      | zero => simp
      | succ k => simp [zero _ (Nat.succ_pos _)]
    intro x _ _; apply sub_eq_zero.mp; rw [value,const,C_comp,sub_self,eval_zero]

end MathlibExt.Combinatorics.PairedOccupancyCovarianceSpectrum
