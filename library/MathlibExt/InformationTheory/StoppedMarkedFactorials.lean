/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

private def ways (a b n : ℕ) := ∑ i ∈ range (n+1),(i+a).choose a*((n-i)+b).choose b

private theorem total_ways (a b n : ℕ) : ways a b n=(n+(a+b+1)).choose (a+b+1) := by
  induction a generalizing n with
  | zero =>
    dsimp only [ways]; simp only [Nat.add_zero,Nat.choose_zero_right,one_mul,zero_add]
    rw [sum_flip (fun i => (i+b).choose b)]
    simpa [Nat.add_assoc] using Nat.sum_range_add_choose n b
  | succ a ih =>
    induction n with
    | zero => simp [ways,Nat.add_comm]
    | succ n prev =>
      have recu : ways (a+1) b (n+1)=ways a b (n+1)+ways (a+1) b n := by
        dsimp only [ways]
        rw [sum_range_succ' (f:=fun i => (i+(a+1)).choose (a+1)*(((n+1)-i)+b).choose b),
          sum_range_succ' (f:=fun i => (i+a).choose a*(((n+1)-i)+b).choose b)]
        simp only [zero_add,Nat.choose_self,one_mul,Nat.sub_zero,Nat.add_sub_add_right]
        have split i : (i+1+(a+1)).choose (a+1)*((n-i)+b).choose b=
            (i+1+a).choose a*((n-i)+b).choose b+(i+(a+1)).choose (a+1)*((n-i)+b).choose b := by
          rw [show i+1+(a+1)=(i+(a+1))+1 by omega,Nat.choose_succ_succ']
          rw [show i+1+a=i+(a+1) by omega]; ring
        simp_rw [split,sum_add_distrib]; omega
      rw [recu,ih,prev]; have eq : a+1+b+1=(a+b+1)+1 := by omega
      rw [eq]; rw [show n+1+(a+b+1)=n+((a+b+1)+1) by omega,
        show n+1+((a+b+1)+1)=(n+((a+b+1)+1))+1 by omega,
        Nat.choose_succ_succ' (n+((a+b+1)+1)) (a+b+1)]

/-- **Unbiased factorial prevalence estimates at a marked-item stopping time.** Shuffle uniformly at
random a population with $K=r+s+1$ marked items and $b$ others. Stop when the $(r+1)$st mark
appears. If $i$ unmarked items have appeared by then, estimate the probability that $j$ draws
without replacement are all marked by $\binom rj/\binom{r+i}j$. For every $j\le r$ its expectation
is exactly $\binom Kj/\binom{K+b}j$. The stopping-count masses are given explicitly, including
immediate stops and a census.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.50, p. 186 (finite sampling without replacement).
Proved here: the inverse-sampling law and its factorial prevalence estimates.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem stopped_marked_factorials (r s b : ℕ) :
    let K := r+s+1
    let N := b+K
    let p := fun i : ℕ => (((i+r).choose r:ℝ)*((b-i+s).choose s:ℝ))/(N.choose K:ℝ)
    (∑ i ∈ range (b+1),p i)=1 ∧ ∀ j≤r,
      (∑ i ∈ range (b+1),p i*((r.choose j:ℝ)/(i+r).choose j))=(K.choose j:ℝ)/N.choose j := by
  intro K N p
  have kn : K≤N := Nat.le_add_left _ _
  have pos : (N.choose K:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos kn).ne'
  have Z a : (∑ i ∈ range (b+1),((i+a).choose a:ℝ)*((b-i+s).choose s:ℝ))=
      ((b+(a+s+1)).choose (a+s+1):ℝ) := by exact_mod_cast total_ways a s b
  constructor
  · dsimp only [p]; rw [←sum_div,Z]; exact div_self pos
  · intro j jr; have jk : j≤K := by dsimp [K]; omega
    have jn := jk.trans kn; have nj : (N.choose j:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos jn).ne'
    have pt i : p i*((r.choose j:ℝ)/(i+r).choose j)=
        ((i+(r-j)).choose (r-j):ℝ)*((b-i+s).choose s:ℝ)/(N.choose K:ℝ) := by
      have it : j ≤ i+r := by omega
      have iz : ((i+r).choose j:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos it).ne'
      have ch := Nat.choose_mul (n:=i+r) jr
      rw [show i+r-j=i+(r-j) by omega] at ch
      dsimp only [p]; field_simp [pos,iz]; norm_cast
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        congrArg (fun z => z*(b-i+s).choose s) ch
    simp_rw [pt,←sum_div,Z]; apply (div_eq_div_iff pos nj).mpr
    have ch := Nat.choose_mul (n:=N) jk
    have reduce : K-j=r-j+s+1 := by dsimp [K]; omega
    have reduceN : N-j=b+(r-j+s+1) := by dsimp [N,K]; omega
    rw [reduce,reduceN] at ch
    exact_mod_cast (by simpa [Nat.mul_comm] using ch.symm :
      (b+(r-j+s+1)).choose (r-j+s+1)*N.choose j=K.choose j*N.choose K)

end InformationTheory
