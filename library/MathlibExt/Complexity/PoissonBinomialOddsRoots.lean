/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial
open scoped Polynomial

/-- **Root criterion for a product of normalised linear factors.** For each positive real
number $a$, put $L_a(X)=(1+a)^{-1}(1+aX)$. A real polynomial $P$ is a product of these
factors, indexed by a finite multiset $A$ of positive real parameters, if and only if
$P(1)=1$, its real roots counted with multiplicity number $\deg P$, and every such root is
strictly negative. For every such representation, $A$ is the multiset obtained by replacing
each occurrence of a root $z$ by $-1/z$. The empty product is $1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, draws a uniform weight, then a uniform
string of that weight. The
polynomial factorization criterion and the formula recovering the multiset of parameters
are proved here. -/
theorem poisson_binomial_odds_roots (P : ℝ[X]) :
    let lin := fun a : ℝ => C ((1+a)⁻¹)*(1+C a*X)
    let ok := fun A : Multiset ℝ => (∀ a∈A,0<a) ∧ (A.map lin).prod=P
    ((∃ A,ok A) ↔ P.eval 1=1 ∧ P.roots.card=P.natDegree ∧ ∀ z∈P.roots,z<0) ∧
      ∀ A,ok A → P.roots.map (fun z => -z⁻¹)=A := by
  classical
  intro lin ok
  let negInv := fun a : ℝ => -a⁻¹
  have invol a : negInv (negInv a)=a := by simp [negInv]
  have invmap (A : Multiset ℝ) : (A.map negInv).map negInv=A := by
    simp [invol]
  have factor a (pa : 0<a) : lin a=C (a/(1+a))*(X-C (negInv a)) := by
    have t : a/(1+a)*a⁻¹=(1+a)⁻¹ := by field_simp
    dsimp only [lin,negInv]
    rw [map_neg,sub_neg_eq_add,mul_add,mul_add,←mul_assoc,←map_mul,
      ←map_mul,t,mul_one,add_comm]
    congr 2; congr 1; ring
  have properties (A : Multiset ℝ) (pos : ∀ a∈A,0<a) :
      ((A.map lin).prod.eval 1=1) ∧ (A.map lin).prod.roots=A.map negInv ∧
        (A.map lin).prod.natDegree=A.card := by
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a A ih =>
      have pa := pos a (by simp); obtain ⟨ev,rt,deg⟩ := ih (fun z hz => pos z (by simp [hz]))
      have unit : (lin a).eval 1=1 := by simp [lin,show 1+a≠0 by linarith]
      have na : a/(1+a)≠0 := (div_pos pa (by linarith)).ne'
      have mon := (monic_X_sub_C (negInv a)).ne_zero
      have ne : lin a≠0 := by rw [factor a pa]; exact mul_ne_zero (C_ne_zero.mpr na) mon
      have ne' : (A.map lin).prod≠0 := fun eq => by rw [eq,eval_zero] at ev; norm_num at ev
      simp only [Multiset.map_cons,Multiset.prod_cons,eval_mul,unit,ev,mul_one,true_and]
      rw [roots_mul (mul_ne_zero ne ne'),natDegree_mul ne ne',factor a pa,roots_C_mul _ na,
        roots_X_sub_C,rt,natDegree_C_mul na,natDegree_X_sub_C,deg]; simp [add_comm]
  have reconstruct A (h : ok A) : P.roots.map negInv=A := by
    rw [←h.2,(properties A h.1).2.1,invmap]
  refine ⟨⟨?_,?_⟩,reconstruct⟩
  · rintro ⟨A,pos,eq⟩; obtain ⟨ev,rt,deg⟩ := properties A pos
    rw [←eq,rt,deg,Multiset.card_map]; refine ⟨ev,rfl,?_⟩
    intro z hz; obtain ⟨a,mem,rfl⟩ := Multiset.mem_map.mp hz
    exact neg_neg_of_pos (inv_pos.mpr (pos a mem))
  · rintro ⟨ev,ct,negative⟩; let A := P.roots.map negInv
    have pos : ∀ a∈A,0<a := by
      intro a ha; obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ha
      exact neg_pos.mpr (inv_lt_zero.mpr (negative z hz))
    obtain ⟨norm,rt,deg⟩ := properties A pos
    rw [show A.map negInv=P.roots from invmap P.roots] at rt
    have all : (A.map lin).prod.roots.card=(A.map lin).prod.natDegree := by rw [rt,deg]; simp [A]
    let Q := (A.map lin).prod; let H := (P.roots.map fun z => X-C z).prod
    have repr : C Q.leadingCoeff*H=Q := by
      simpa only [Q,rt,H] using C_leadingCoeff_mul_prod_multiset_X_sub_C all
    have orig : C P.leadingCoeff*H=P := C_leadingCoeff_mul_prod_multiset_X_sub_C ct
    have a := congrArg (Polynomial.eval 1) repr; have b := congrArg (Polynomial.eval 1) orig
    have unitQ : Q.eval 1=1 := norm
    simp only [eval_mul,eval_C,unitQ,ev] at a b
    have hne : H.eval 1≠0 := by intro zero; rw [zero,mul_zero] at a; norm_num at a
    have lead : Q.leadingCoeff=P.leadingCoeff := mul_right_cancel₀ hne (a.trans b.symm)
    exact ⟨A,pos,repr.symm.trans (lead ▸ orig)⟩

end MathlibExt.Probability
