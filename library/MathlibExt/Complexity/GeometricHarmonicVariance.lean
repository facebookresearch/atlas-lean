/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Filter
open scoped BigOperators Topology

/-- **The variance of the harmonic score at a geometric wait.**
Independent trials have a common failure probability $q$ strictly between zero and one. Let $N$
count failures before the first success, so that $\Pr(N=n)=(1-q)q^n$, and let $H_N$ sum
reciprocal positive integers through $N$.
Its mean is $-\log(1-q)$. Its variance equals $\sum_{j\ge1}q^j/j^2$ and is bounded
by the convergent reciprocal-square sum independently of $q$, even for arbitrarily
rare successes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite product laws. The harmonic
waiting-score second moment and variance series are proved here. -/
theorem geometric_harmonic_variance (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let H := fun n : ℕ => ∑ j∈range n,1/((j:ℝ)+1)
    let E := fun f : ℕ → ℝ => ∑' n,(1-q)*q^n*f n
    E H = -log (1-q) ∧ E (fun n => (H n)^2)-(E H)^2=∑' j : ℕ,q^(j+1)/((j:ℝ)+1)^2 ∧
      E (fun n => (H n)^2)-(E H)^2 ≤ ∑' j : ℕ,1/((j:ℝ)+1)^2 := by
  intro H E
  let a := fun j : ℕ => q^(j+1)/((j:ℝ)+1)
  let d := fun j : ℕ => q^(j+1)/((j:ℝ)+1)^2
  have small : |q|<1 := by simpa [abs_of_pos hq.1] using hq.2
  have logsum : HasSum a (-log (1-q)) := hasSum_pow_div_log_of_abs_lt_one small
  have norm : Summable (fun j => ‖a j‖) := by
    have nn j : 0≤a j := div_nonneg (pow_nonneg hq.1.le _) (by positivity)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (nn _)] using logsum.summable
  have h0 : H 0=0 := by simp [H]
  have hrec n : H (n+1)=H n+1/((n:ℝ)+1) := sum_range_succ ..
  have bounds n : 0≤H n ∧ H n≤(n:ℝ) := by
    dsimp only [H]; refine ⟨sum_nonneg (fun j _ => by positivity),?_⟩
    have le := sum_le_sum (s := range n) (fun j _ => (div_le_one (by positivity : 0<(j:ℝ)+1)).mpr
      (by linarith only [Nat.cast_nonneg (α := ℝ) j] : (1:ℝ)≤j+1)); simpa using le
  have geom k : Summable (fun n : ℕ => (n:ℝ)^k*q^n) := by
    exact summable_pow_mul_geometric_of_norm_lt_one k (by simpa only [Real.norm_eq_abs] using small)
  have sh : Summable (fun n => q^n*H n) := by
    have major : Summable (fun n : ℕ => q^n*(n:ℝ)) := by simpa only [pow_one,mul_comm] using geom 1
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hq.1.le _) (bounds n).1)
      (fun n => mul_le_mul_of_nonneg_left (bounds n).2 (pow_nonneg hq.1.le n)) major
  have sh2 : Summable (fun n => q^n*H n^2) := by
    have cm n : q^n*H n^2≤(n:ℝ)^2*q^n := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bounds n).1 (bounds n).2 2)
        (pow_nonneg hq.1.le n)
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hq.1.le _) (sq_nonneg _))
      cm (geom 2)
  have parts f (z : f 0=0) (summ : Summable (fun n : ℕ => q^n*f n)) :
      E f=∑' n : ℕ,q^(n+1)*(f (n+1)-f n) := by
    have y := (summable_nat_add_iff 1).mpr summ
    have eq := summ.sum_add_tsum_nat_add 1
    simp only [sum_range_one,pow_zero,one_mul,z,zero_add] at eq
    dsimp only [E]; simp_rw [mul_assoc]; rw [tsum_mul_left]; simp_rw [mul_sub]; rw [y.tsum_sub]
    swap
    · simpa [pow_succ',mul_assoc] using summ.mul_left q
    rw [eq]; simp_rw [pow_succ',mul_assoc,tsum_mul_left]; ring
  have mean : E H= -log (1-q) := by
    rw [parts H h0 sh,←logsum.tsum_eq]; apply tsum_congr; intro n; rw [hrec]; dsimp only [a]; ring
  let b := fun n : ℕ => 2*q^(n+1)*H n/((n:ℝ)+1)
  have conv n : (∑ j∈range (n+1),a j*a (n-j))=b (n+1) := by
    have cell j (hj : j∈range (n+1)) : a j*a (n-j)=q^(n+2)/((n:ℝ)+2)*(1/((j:ℝ)+1)+1/((n-j:ℕ)+1:ℝ))
      := by
      have le := Nat.le_of_lt_succ (mem_range.mp hj); dsimp only [a]
      have pe : q^(j+1)*q^(n-j+1)=q^(n+2) := by rw [←pow_add]; congr 1; omega
      have nd : 0<((n-j:ℕ):ℝ)+1 := by positivity
      have nj : ((n-j:ℕ):ℝ)+j=n := by rw [Nat.cast_sub le]; ring
      rw [div_mul_div_comm,pe]; field_simp [nd.ne']; nlinarith only [congrArg (q^(n+2)*·) nj]
    rw [sum_congr rfl cell,←mul_sum,sum_add_distrib]
    have mirror := sum_range_reflect (fun j : ℕ => 1/((j:ℝ)+1)) (n+1)
    simp only [Nat.add_sub_cancel] at mirror; rw [mirror]; dsimp only [H,b]; push_cast; ring
  have product := hasSum_sum_range_mul_of_summable_norm norm norm
  have shifted : HasSum (fun n => b (n+1)) ((-log (1-q))^2) := by
    simpa only [conv,logsum.tsum_eq,pow_two] using product
  have sb : Summable b := (summable_nat_add_iff 1).mp shifted.summable
  have bv : (∑' n,b n)=(-log (1-q))^2 := by
    rw [←sb.sum_add_tsum_nat_add 1,sum_range_one,shifted.tsum_eq]; simp [b,h0]
  have major : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1<2
      by decide))
  have le n : d n≤1/((n:ℝ)+1)^2 := div_le_div_of_nonneg_right (pow_le_one₀ hq.1.le hq.2.le)
    (sq_nonneg _)
  have sd : Summable d := Summable.of_nonneg_of_le (fun n => div_nonneg (pow_nonneg hq.1.le _)
    (sq_nonneg _)) le major
  have var : E (fun n => H n^2)-(E H)^2=∑' n,d n := by
    have eq n : q^(n+1)*(H (n+1)^2-H n^2)=b n+d n := by
      rw [hrec]; dsimp only [b,d]; field_simp; ring
    rw [parts _ (by simp [h0]) sh2]; simp only [eq]; rw [sb.tsum_add sd,bv,mean]; ring
  exact ⟨mean,var,var.trans_le (sd.tsum_le_tsum le major)⟩

end MathlibExt.Probability
