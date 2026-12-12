/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial Set
open scoped BigOperators

/-- **A discrete Laplace histogram can switch its global mode at prescribed scales.**
Use the two half-lines $(0,-1,-2,\ldots)$ and $(1,2,3,\ldots)$ to index lattice sites
by a side and a depth. Smooth a finite probability histogram with weights $q^{|x-y|}$,
where $0<q<1$; a common kernel normalization does not affect rankings. For any finite
set of interior scales, there is a single histogram whose two central sites tie exactly
at those scales and exchange rank across each one. Every noncentral site is strictly
below its own central site at every scale, so these are switches of global maximizers.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.25, p. 38, asks about associativity and commutativity of cube
convolution. Realizability of arbitrarily prescribed global-mode switches under lattice Laplace
smoothing is proved here. -/
theorem lattice_laplace_mode_switches (T : Finset ℝ) :
    let same := fun n j : ℕ => n-j+(j-n)
    ∃ (S : Finset ℕ) (l r : ℕ → ℝ) (m k : ℝ), 0<m ∧ 0<k ∧
      (∀ j,0≤l j ∧ 0≤r j) ∧ 2*m+(∑ j∈S,(l j+r j))=1 ∧
      ∀ q∈Set.Ioo (0:ℝ) 1,
        let D := fun (right : Bool) (n : ℕ) => m*(q^n+q^(n+1))+
          ∑ j∈S,if right then r j*q^(same n j)+l j*q^(n+j+1)
                          else l j*q^(same n j)+r j*q^(n+j+1)
        D false 0-D true 0=k*(1-q)*∏ t∈T,(q-t) ∧ (D false 0=D true 0 ↔ q∈T) ∧
          ∀ side n,0<n → D side n<D side 0 := by
  classical
  intro same; let P : ℝ[X] := ∏ t∈T,(X-C t); let S := P.support
  let L := fun n => max (P.coeff n) 0; let R := fun n => max (-P.coeff n) 0
  have pl n : 0≤L n := le_max_right ..; have pr n : 0≤R n := le_max_right ..
  have diff n : L n-R n=P.coeff n  := by
    dsimp only [L,R]; rcases le_total 0 (P.coeff n) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  let M := ∑ j∈S,(L j+R j); let c := M+1; let k := (2*c+M)⁻¹
  have pm : 0≤M := sum_nonneg (fun j _ => add_nonneg (pl j) (pr j))
  have pc : 0<c := by dsimp only [c]; linarith
  have pk : 0<k := inv_pos.mpr (by linarith)
  refine ⟨S,fun j => k*L j,fun j => k*R j,k*c,k,mul_pos pk pc,pk,?_,?_,?_⟩
  · exact fun j => ⟨mul_nonneg pk.le (pl j),mul_nonneg pk.le (pr j)⟩
  · simp_rw [←mul_add,←mul_sum]; change 2*(k*c)+k*M=1
    dsimp only [k]; field_simp [show 2*c+M≠0 by linarith]
  · intro q hq D
    have crossSite j : k*L j*q^j+k*R j*q^(j+1)-(k*R j*q^j+k*L j*q^(j+1))=
        (k*(1-q))*(P.coeff j*q^j) := by rw [←diff,pow_succ]; ring
    have cross : D false 0-D true 0=k*(1-q)*∏ t∈T,(q-t) := by
      dsimp only [D]; simp only [Bool.false_eq_true,ite_false,ite_true,same,Nat.zero_sub,
        Nat.sub_zero,Nat.zero_add,add_sub_add_left_eq_sub]; rw [←sum_sub_distrib]
      simp_rw [crossSite,←mul_sum]; rw [show (∑ j∈S,P.coeff j*q^j)=P.eval q by
        rw [eval_eq_sum,sum_def]]
      congr 1; change (evalRingHom q) (∏ t∈T,(X-C t))=_; rw [map_prod]; simp
    have decay (n : ℕ) (hn : 0<n) : 0<1-q^n := sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 hn.ne')
    have loss (n e f : ℕ) (h : f≤n+e) : q^e-q^f ≤ 1-q^n := by
      have v : q^(n+e)≤q^f := pow_le_pow_of_le_one hq.1.le hq.2.le h
      rw [pow_add] at v
      have t := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq.1.le hq.2.le (n := n)))
        (sub_nonneg.mpr (pow_le_one₀ hq.1.le hq.2.le (n := e)))
      linarith only [t,v]
    refine ⟨cross,?_,?_⟩
    · rw [←sub_eq_zero,cross,mul_eq_zero,or_iff_right (mul_pos pk (sub_pos.mpr hq.2)).ne',
        prod_eq_zero_iff]; simp [sub_eq_zero]
    · intro side n hn
      have cell j (a b : ℝ) (pa : 0≤a) (pb : 0≤b) :
          k*a*q^(same n j)+k*b*q^(n+j+1)-(k*a*q^j+k*b*q^(j+1))≤k*(1-q^n)*(a+b) := by
        have u := loss n (same n j) j (by dsimp only [same]; omega)
        have v := loss n (n+j+1) (j+1) (by omega)
        linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg pk.le pa),
          mul_le_mul_of_nonneg_left v (mul_nonneg pk.le pb)]
      have major : k*(1-q^n)*M < k*c*((1+q)-(q^n+q^(n+1))) := by
        rw [pow_succ]
        have hc : M<c*(1+q) := by dsimp only [c]; nlinarith only [mul_nonneg pm hq.1.le,hq.1]
        linarith only [mul_lt_mul_of_pos_left hc (mul_pos pk (decay n hn))]
      have direct (a b : ℕ → ℝ) (pa : ∀ j,0≤a j) (pb : ∀ j,0≤b j) (sum : (∑ j∈S,(a j+b j))=M) :
          k*c*(q^n+q^(n+1))+(∑ j∈S,(k*a j*q^(same n j)+k*b j*q^(n+j+1)))<
          k*c*(1+q)+(∑ j∈S,(k*a j*q^j+k*b j*q^(j+1))) := by
        have z := sum_le_sum (s := S) (fun j _ => cell j (a j) (b j) (pa j) (pb j))
        rw [sum_sub_distrib,←mul_sum,sum] at z; linarith only [z,major]
      cases side
      · simpa [D,same] using direct L R pl pr rfl
      · simpa [D,same] using direct R L pr pl (by dsimp only [M]; simp_rw [add_comm (R _)])

end MathlibExt.Probability
