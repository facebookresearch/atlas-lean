/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Distinct inputs give the finite-population covariance of shared Walsh estimates.**
Sample a uniform $k$-subset of the $N=2^n$ inputs, where $2\le k\le N$. Both sample means
of parity-weighted scores are unbiased. Their centered product averages to the population
covariance times $(N-k)/(k(N-1))$. Thus a full census has zero error, and the same formula
handles either equal or distinct frequencies and score tables.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.41(a), p. 90, asks about estimating low-degree coefficients
from one common sample batch. The exact covariance when that batch is instead a uniformly chosen
fixed-size subset of distinct inputs is proved here, not attributed to the exercise. -/
theorem without_replacement_walsh_covariance {n : ℕ} (f g : BoolCube n → ℝ) (S T : Finset (Fin n))
    (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 2 ^ n) :
    let N := Fintype.card (BoolCube n)
    let X := (univ : Finset (BoolCube n)).powersetCard k
    let est := fun (h : BoolCube n → ℝ) (U : Finset (Fin n)) (A : Finset (BoolCube n)) =>
      (∑ x∈A,h x*cubeChi n U x)/k
    let a := est f S
    let b := est g T
    let u := boolFourierCoeff n f S
    let v := boolFourierCoeff n g T
    (𝔼 A∈X,a A)=u ∧ (𝔼 A∈X,b A)=v ∧ (𝔼 A∈X,(a A-u)*(b A-v))=
      (((N:ℝ)-k)/(k*((N:ℝ)-1)))*((𝔼 x,(f x*cubeChi n S x)*(g x*cubeChi n T x))-u*v) := by
  classical
  intro N X est a b u v
  have kn : k≤N := by simpa [N] using hi
  let H : ℝ := N.choose k
  let L : ℝ := (N-1).choose (k-1)
  let R : ℝ := (N-2).choose (k-2)
  have one : (N:ℝ)*L=H*k := by
    have e := Nat.add_one_mul_choose_eq (N-1) (k-1)
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at e
    dsimp only [H,L]; exact_mod_cast e
  have two : ((N:ℝ)-1)*R=L*((k:ℝ)-1) := by
    have e := Nat.add_one_mul_choose_eq (N-2) (k-2)
    rw [show N-2+1=N-1 by omega,show k-2+1=k-1 by omega] at e
    dsimp only [L,R]
    rw [←Nat.cast_one (R := ℝ),←Nat.cast_sub (by omega : 1≤N),←Nat.cast_sub (by omega : 1≤k)]
    exact_mod_cast e
  have nn : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have kp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hp : 0<H := by dsimp only [H]; exact_mod_cast Nat.choose_pos kn
  have base : X.card=N.choose k := by simp [X,N]
  have count1 x : (((X.filter fun A => x∈A).card):ℝ)=L := by
    have e := card_filter_powersetCard_subset {x} (univ : Finset (BoolCube n)) k (subset_univ _)
      (by simpa using (by omega : 1≤k))
    simpa [L,X,N] using congrArg (fun z : ℕ => (z:ℝ)) e
  have count2 x y (ne : x≠y) : (((X.filter fun A => x∈A ∧ y∈A).card):ℝ)=R := by
    have e := card_filter_powersetCard_subset {x,y} (univ : Finset (BoolCube n)) k (subset_univ _)
      (by simpa [ne] using lo)
    simpa [R,X,N,ne,insert_subset_iff] using congrArg (fun z : ℕ => (z:ℝ)) e
  let U := fun h : BoolCube n → ℝ => ∑ x,h x
  let V := fun (h : BoolCube n → ℝ) (A : Finset (BoolCube n)) => ∑ x∈A,h x
  have expand h A : V h A=∑ x : BoolCube n,if x∈A then h x else 0 := by simp [V]
  have m1 h : (∑ A∈X,V h A)=L*U h := by
    simp_rw [expand]; rw [sum_comm]; dsimp only [U]; rw [mul_sum]; apply sum_congr rfl; intro x _
    rw [sum_ite,sum_const,sum_const_zero,add_zero,nsmul_eq_mul,count1]
  have m2 h j : (∑ A∈X,V h A*V j A)=R*U h*U j+(L-R)*U (fun x => h x*j x) := by
    have prod A : V h A*V j A=∑ x,∑ y,if x∈A ∧ y∈A then h x*j y else 0 := by
      simp_rw [expand,sum_mul,mul_sum]; apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      by_cases xx : x∈A <;> by_cases yy : y∈A <;> simp [xx,yy]
    simp_rw [prod]; rw [sum_comm]; dsimp only [U]
    rw [mul_assoc R,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro x _; rw [sum_comm]
    simp only [sum_ite,sum_const,add_zero,nsmul_eq_mul,smul_zero]
    have e y : ((X.filter fun A => x∈A ∧ y∈A).card:ℝ)*(h x*j y)=
        R*(h x*j y)+(if y=x then (L-R)*(h x*j x) else 0) := by
      by_cases eq : y=x
      · subst y; simp only [and_self,count1,ite_true]; ring
      · rw [count2 x y (Ne.symm eq),ite_eq_right eq,add_zero]
    simp_rw [e,sum_add_distrib]; simp [mul_sum]
  have avg h : (𝔼 A∈X,V h A/k)=U h/N := by
    rw [Finset.expect_eq_sum_div_card,←sum_div,m1,base]; change _/H=_
    field_simp [nn.ne',kp.ne',hp.ne']; linarith only [congrArg (· * U h) one]
  let f' := fun x => f x*cubeChi n S x
  let g' := fun x => g x*cubeChi n T x
  have uf : u=U f'/N := by dsimp only [u]; rw [boolFourierCoeff_eq_sum_div_two_pow]; simp [U,N,f']
  have vg : v=U g'/N := by dsimp only [v]; rw [boolFourierCoeff_eq_sum_div_two_pow]; simp [U,N,g']
  have avga : (𝔼 A∈X,a A)=u := (avg f').trans uf.symm
  have avgb : (𝔼 A∈X,b A)=v := (avg g').trans vg.symm
  refine ⟨avga,avgb,?_⟩
  have xy : (𝔼 A∈X,a A*b A)=(R*U f'*U g'+(L-R)*U (fun x => f' x*g' x))/(k*k*H) := by
    have term A : a A*b A=V f' A*V g' A/(k*k:ℝ) := by dsimp [a,b,est,V,f',g']; ring
    rw [Finset.expect_eq_sum_div_card]; simp_rw [term,←sum_div,m2,base]; change _/H=_; ring
  have xn : X.Nonempty := powersetCard_nonempty.mpr (by simpa using hi)
  have cent : (𝔼 A∈X,(a A-u)*(b A-v))=(𝔼 A∈X,a A*b A)-u*v := by
    have e A : (a A-u)*(b A-v)=a A*b A-a A*v-u*b A+u*v := by ring
    simp_rw [e,expect_add_distrib,expect_sub_distrib,←expect_mul,←mul_expect,avga,avgb,
      expect_const xn]; ring
  rw [cent,xy,uf,vg,Fintype.expect_eq_sum_div_card]
  change _=(_/(k*((N:ℝ)-1)))*(U (fun x => f' x*g' x)/N-_)
  have n1 : (N:ℝ)-1≠0 := by
    have h : (2:ℝ) ≤ N := by exact_mod_cast (lo.trans kn)
    linarith
  have lval : L=H*k/N := (eq_div_iff nn.ne').mpr (by linarith only [one])
  have rval : R=L*((k:ℝ)-1)/((N:ℝ)-1) := (eq_div_iff n1).mpr (by linarith only [two])
  rw [rval,lval]; field_simp [hp.ne',nn.ne',kp.ne',n1]; ring

end BooleanCube
