/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Pair and quartet parities separate a balanced population size from independent sign noise.**
Draw named units uniformly without replacement from a finite population of at least
four signs with zero total. The sign flips are mutually independent and independent
of the sampled tuple, each with mean $s\ne0$. They multiply an order-$j$ product
mean by $s^j$. If $P,Q$ are the noisy pair and
quartet product means, $Q/P^2=3(N-1)/(N-3)$. This recovers $N$ without knowing the
noise. The sign of $s$ is invisible to these two readings, but its magnitude is fixed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31, p. 239, relates uniform fixed-size subsets to prefixes of
a random ordering. Joint recovery of a hidden balanced population size and bit-noise level from
two parity readings is proved here. -/
theorem noisy_balanced_urn {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)
    (sign : ∀ i, (x i) ^ 2 = 1) (balanced : ∑ i, x i = 0) (many : 4 ≤ Fintype.card I)
    (s : ℝ) (noise : s ≠ 0) :
    let n : ℝ := Fintype.card I
    let rest := fun i j => (univ.erase i).erase j
    let S := ∑ i,∑ j∈univ.erase i,x i*x j
    let T := ∑ i,∑ j∈univ.erase i,∑ k∈rest i j,∑ l∈(rest i j).erase k,x i*x j*x k*x l
    let P := s^2*S/(n*(n-1)); let Q := s^4*T/(n*(n-1)*(n-2)*(n-3))
    let R := Q/P^2
    P<0 ∧ R>3 ∧ (3*R-3)/(R-3)=n ∧ ∀ m t : ℝ,3<m →
      ((P= -(t^2)/(m-1) ∧ Q=3*t^4/((m-1)*(m-3))) ↔ m=n ∧ (t=s ∨ t= -s)) := by
  classical
  intro n rest S T P Q R; have hn : (4:ℝ)≤n := by dsimp only [n]; exact_mod_cast many
  have n0 : 0<n := by linarith
  have n1 : 0<n-1 := by linarith
  have n2 : 0<n-2 := by linarith
  have n3 : 0<n-3 := by linarith
  have ex i : ∑ j∈univ.erase i,x j= -x i := by
    have v := sum_erase_add univ x (mem_univ i); linarith only [v,balanced]
  have row i : (∑ j∈univ.erase i,x i*x j)= -1 := by rw [←mul_sum,ex]; nlinarith only [sign i]
  have ss : S= -n := by dsimp only [S]; simp_rw [row]; simp [n]
  have localSum i j (hj : j∈univ.erase i) : ∑ k∈rest i j,x k= -x i-x j := by
    have v := sum_erase_add (univ.erase i) x hj; change (∑ k∈rest i j,x k)+x j=_ at v
    rw [ex] at v; linarith only [v]
  have size i j (hj : j∈univ.erase i) : ((rest i j).card:ℝ)=n-2 := by
    dsimp only [rest,n]; rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; push_cast; ring
  have four i j (hj : j∈univ.erase i) :
      (∑ k∈rest i j,∑ l∈(rest i j).erase k,x i*x j*x k*x l)=(4-n)*(x i*x j)+2 := by
    have reduce k (hk : k∈rest i j) :
        (∑ l∈(rest i j).erase k,x i*x j*x k*x l)=x i*x j*((-x i-x j)*x k-1) := by
      have e := sum_erase_add (rest i j) x hk; rw [localSum _ _ hj] at e; rw [←mul_sum]
      linear_combination (x i*x j*x k)*e-(x i*x j)*(sign k)
    rw [sum_congr rfl reduce,←mul_sum]; simp_rw [sum_sub_distrib,←mul_sum,localSum _ _ hj]
    simp only [sum_const,nsmul_eq_mul,mul_one,size _ _ hj]
    linear_combination x i*x j*(sign i)+x i*x j*(sign j)+2*(x j)^2*(sign i)+2*(sign j)
  have total : T=3*n*(n-2) := by
    have inner i : (∑ j∈univ.erase i,∑ k∈rest i j,∑ l∈(rest i j).erase k,x i*x j*x k*x l)=
        (4-n)*(-1)+2*(n-1) := by
      rw [sum_congr rfl (fun j hj => four i j hj),sum_add_distrib,←mul_sum,row]
      simp [n,card_erase_of_mem (mem_univ i),Nat.cast_sub (by omega : 1≤Fintype.card I)]; ring
    dsimp only [T]; simp_rw [inner]; simp [n]; ring
  have pform : P= -(s^2)/(n-1) := by dsimp only [P]; rw [ss]; field_simp
  have qform : Q=3*s^4/((n-1)*(n-3)) := by dsimp only [Q]; rw [total]; field_simp
  have ratio : R=3*(n-1)/(n-3) := by dsimp only [R]; rw [pform,qform]; field_simp [noise]
  have above : 3<R := by rw [ratio]; apply (lt_div_iff₀ n3).mpr; linarith
  have id : (3*R-3)/(R-3)=n := by
    apply (div_eq_iff (sub_pos.mpr above).ne').mpr; rw [ratio]; field_simp; ring
  refine ⟨pform ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero noise)) n1,above,id,
    fun m t hm => ⟨?_,?_⟩⟩
  · rintro ⟨v,w⟩; have pn : P≠0 := by
      rw [pform]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ noise)) n1.ne'
    have nt : t≠0 := by rintro rfl; exact pn (by simpa using v)
    have m1 : 0<m-1 := by linarith
    have m3 : 0<m-3 := by linarith
    have e : R=3*(m-1)/(m-3) := by dsimp only [R]; rw [v,w]; field_simp [nt]
    have mn : m=n := by
      rw [←id]; apply (eq_div_iff (sub_pos.mpr above).ne').mpr; rw [e]; field_simp; ring
    rw [mn,pform] at v; have tt := (div_left_inj₀ n1.ne').mp v
    exact ⟨mn,sq_eq_sq_iff_eq_or_eq_neg.mp (show t^2=s^2 by linarith only [tt])⟩
  · rintro ⟨rfl,rfl|rfl⟩ <;> simp [pform,qform]; ring

end MathlibExt.Probability
