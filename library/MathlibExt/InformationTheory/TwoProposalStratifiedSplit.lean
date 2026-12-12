/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

private lemma expand_var {I : Type*} [Fintype I] (p a : I → ℝ) (hp : ∀ i, 0 < p i)
    (pm : ∑ i, p i = 1) : (∑ i,p i*(a i/p i-(∑ j,a j))^2) =
      (∑ i,(a i)^2/p i)-(∑ i,a i)^2 := by
  let m := ∑ i,a i
  have e i : p i*(a i/p i-m)^2=(a i)^2/p i-(2*m)*a i+m^2*p i := by field_simp [(hp i).ne']; ring
  change (∑ i,p i*(a i/p i-m)^2)=_; simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,pm,mul_one]; dsimp only [m]; ring

/-- **Variance-optimal split for two stratified importance samples.**
Take one independent draw from each of two distinct positive finite laws $p,q$. A signed
target total $\sum_i f_i$ can be split arbitrarily: estimate $h$ using $p$ and $f-h$
using $q$, with inverse-probability weights. Among all such unbiased splits the unique
variance minimizer is $u_i=p_i(f_i+c q_i)/(p_i+q_i)$, with the scalar $c$ specified below.
The usual split proportional to proposal mass is optimal exactly when $c=0$. The excess
variance is the sum of two variances for the displacement $h-u$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.28, p. 337 (importance sampling).
Proved here: the signed two-proposal split and its exact variance regret.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_proposal_stratified_split {I : Type*} [Fintype I] (p q f : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (pm : ∑ i, p i = 1) (qm : ∑ i, q i = 1)
    (different : p ≠ q) :
    let V := fun (r a : I → ℝ) => ∑ i,r i*(a i/r i-(∑ j,a j))^2
    let R := fun h : I → ℝ => V p h+V q (fun i => f i-h i)
    let A := ∑ i,p i*q i/(p i+q i)
    let base := fun i => p i*f i/(p i+q i)
    let c := (2*(∑ i,base i)-(∑ i,f i))/(1-2*A)
    let u := fun i => base i+c*(p i*q i/(p i+q i))
    0<1-2*A ∧ (∀ h : I → ℝ, R h-R u=V p (h-u)+V q (h-u) ∧ R u≤R h ∧ (R h=R u ↔ h=u)) ∧
      (R base=R u ↔ c=0) := by
  classical
  intro V R A base c u
  obtain ⟨j,ne⟩ : ∃ i,p i≠q i := by by_contra! h; exact different (funext h)
  have sumpos i := add_pos (hp i) (hq i)
  have arow i : (p i-q i)^2/(p i+q i)=p i+q i-4*(p i*q i/(p i+q i)) := by
    field_simp [(sumpos i).ne']; ring
  have pos := sum_pos' (s:=univ) (fun i _ => div_nonneg (sq_nonneg (p i-q i)) (sumpos i).le)
    ⟨j,mem_univ _,div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (sumpos j)⟩
  simp_rw [arow,sum_sub_distrib,sum_add_distrib,←mul_sum,pm,qm] at pos
  have den : 0<1-2*A := by dsimp only [A]; linarith only [pos]
  have center : (∑ i,u i)-(∑ i,(f i-u i))=c := by
    rw [sum_sub_distrib]; dsimp only [u]; rw [sum_add_distrib,←mul_sum]
    change _+c*A-(_-(_+c*A))=c; dsimp only [c]; field_simp [den.ne']; ring
  have point i : u i/p i-(f i-u i)/q i=c := by
    dsimp only [u,base]; field_simp [(sumpos i).ne',(hp i).ne',(hq i).ne']; ring
  have nn r (pos : ∀ i,0<r i) (a : I → ℝ) : 0 ≤ V r a :=
    sum_nonneg fun i _ => mul_nonneg (pos i).le (sq_nonneg _)
  have cert (h : I → ℝ) : R h-R u=V p (h-u)+V q (h-u) ∧ R u≤R h ∧ (R h=R u ↔ h=u) := by
    let d := h-u; let m := ∑ i,d i
    have cell i : (h i)^2/p i+(f i-h i)^2/q i-((u i)^2/p i+(f i-u i)^2/q i) =
        (d i)^2/p i+(d i)^2/q i+(2*c)*d i := by
      change _=(h i-u i)^2/p i+(h i-u i)^2/q i+(2*c)*(h i-u i)
      linear_combination 2*(h i-u i)*point i
    have t := sum_congr (rfl : (univ : Finset I)=univ) (fun i _ => cell i)
    simp_rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at t
    have md : (∑ i,h i)=(∑ i,u i)+m := by dsimp only [m,d,Pi.sub_apply]; rw [sum_sub_distrib]; ring
    have eq : R h-R u=V p d+V q d := by
      dsimp only [R,V]; simp_rw [expand_var p _ hp pm,expand_var q _ hq qm]
      simp_rw [sum_sub_distrib] at center ⊢; rw [md]; change _ = _-m^2+(_-m^2)
      change _ = _+(2*c)*m at t; nlinarith only [t,congrArg (fun x : ℝ => 2*m*x) center]
    have lp := nn p hp d; have lq := nn q hq d
    refine ⟨eq,by linarith only [eq,lp,lq],⟨?_,fun e => e ▸ rfl⟩⟩
    intro tie
    have zero (r : I → ℝ) (pos : ∀ i,0<r i) (z : V r d=0) (i : I) : d i=m*r i := by
      have pt := (sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (pos k).le (sq_nonneg (d k/r k-m)))).mp z i (mem_univ _)
      exact (div_eq_iff (pos i).ne').mp
        (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp pt).resolve_left (pos i).ne')))
    have zp := zero p hp (by linarith only [eq,tie,lp,lq])
    have zq := zero q hq (by linarith only [eq,tie,lp,lq])
    have zm : m=0 :=
      (mul_eq_zero.mp (by linarith only [zp j,zq j] : m*(p j-q j)=0)).resolve_right
        (sub_ne_zero.mpr ne)
    funext i; exact sub_eq_zero.mp (by simpa [zm,d] using zp i)
  refine ⟨den,cert,?_⟩; rw [(cert base).2.2]; constructor
  · intro e; have h := congrFun e j; dsimp only [u] at h
    exact (mul_eq_zero.mp (by linarith only [h] : c*(p j*q j/(p j+q j))=0)).resolve_right
      (div_pos (mul_pos (hp j) (hq j)) (sumpos j)).ne'
  · intro z; funext i; simp [u,z]

end InformationTheory
