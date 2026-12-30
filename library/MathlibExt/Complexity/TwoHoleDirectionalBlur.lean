/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Two named empty sites can identify a stopped walk blur, but two unnamed holes need not.**
At each step on a finite orbit, continue forward with probability $a$, backward with
probability $b$, or stop. In the final histogram two known zero-mass starting sites
with independent pairs of neighbors determine both continuation probabilities and
then the input law. If the hole locations are unknown, ambiguity persists on a
one-parameter family of positive seven-site histograms, with exactly two source holes
in each fit and even the *total* continuation probabilities different.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses finite probability laws. The missing-site
inverse and its ambiguity under hidden locations are proved here. -/
theorem two_hole_directional_blur {I : Type*} [Fintype I] (z : I → ℝ) (e : I ≃ I) (i j : I)
    (unit : ∑ k, z k = 1) :
    let L := fun k => z (e.symm k); let R := fun k => z (e k)
    let D := L i*R j-L j*R i
    let fit := fun (p : I → ℝ) a b => (∀ k,0≤p k) ∧ (∑ k,p k)=1 ∧ 0<a ∧ 0<b ∧ a+b<1 ∧
      ∀ k,z k=(1-a-b)*p k+a*L k+b*R k
    let A := (z i*R j-z j*R i)/D; let B := (L i*z j-L j*z i)/D
    (D≠0 → ∀ p a b,fit p a b ∧ p i=0 ∧ p j=0 ↔
      a=A ∧ b=B ∧ 0<A ∧ 0<B ∧ A+B<1 ∧ (∀ k,A*L k+B*R k≤z k) ∧
        ∀ k,p k=(z k-A*L k-B*R k)/(1-A-B)) ∧
      ∀ t ∈ Ioo (3:ℝ) 5,
        let y : Fin 7 → ℝ := fun k => ![1,2,6,2,5,t,5] k/(21+t)
        let h := fun (v : Fin 7 → ℝ) a b => (∀ k,0≤v k) ∧ (∑ k,v k)=1 ∧
          ∀ k,y k=(1-a-b)*v k+a*y (k-1)+b*y (k+1)
        ∃ p q : Fin 7 → ℝ,h p (1/13) (4/13) ∧ h q (2/31) (10/31) ∧
          (∀ k,p k=0 ↔ k=0 ∨ k=3) ∧ (∀ k,q k=0 ↔ k=1 ∨ k=3) := by
  intro L R D fit A B
  have left : ∑ k,L k=1 := (Equiv.sum_comp e.symm z).trans unit
  have right : ∑ k,R k=1 := (Equiv.sum_comp e z).trans unit
  refine ⟨?_,?_⟩
  · intro nd p a b; constructor
    · rintro ⟨⟨nn,_,pa,pb,sub,bal⟩,zi,zj⟩
      have eq := bal i; have eq' := bal j; rw [zi,mul_zero,zero_add] at eq
      rw [zj,mul_zero,zero_add] at eq'
      have aa : a=A := (eq_div_iff nd).mpr (by dsimp only [D]; linear_combination R i*eq'-R j*eq)
      have bb : b=B := (eq_div_iff nd).mpr (by dsimp only [D]; linear_combination L j*eq-L i*eq')
      subst a; subst b; have den : 0<1-A-B := by linarith only [sub]
      exact ⟨rfl,rfl,pa,pb,sub,fun k => by linarith only [bal k,mul_nonneg den.le (nn k)],
        fun k => (eq_div_iff den.ne').mpr (by linarith only [bal k])⟩
    · rintro ⟨rfl,rfl,pa,pb,sub,nn,pval⟩
      have den : 0<1-A-B := by linarith only [sub]
      have total : ∑ k,p k=1 := by
        simp_rw [pval]
        rw [←sum_div,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,left,right,unit]
        field_simp
      have hole (k : I) (h : z k*D=(z i*R j-z j*R i)*L k+(L i*z j-L j*z i)*R k) : p k=0 := by
        rw [pval]; apply (div_eq_zero_iff).mpr; left
        dsimp only [A,B]; field_simp [nd]; linear_combination h
      exact ⟨⟨fun k => by rw [pval]; exact div_nonneg (by linarith only [nn k]) den.le,total,
        pa,pb,sub,fun k => by rw [pval]; field_simp; ring⟩,
        hole i (by dsimp [D]; ring),hole j (by dsimp [D]; ring)⟩
  · intro t ht y h
    let V := fun (a b : ℝ) (k : Fin 7) => (y k-a*y (k-1)-b*y (k+1))/(1-a-b)
    have check (a b : ℝ) (den : 0<1-a-b) (nn : ∀ k,a*y (k-1)+b*y (k+1)≤y k) : h (V a b) a b := by
      have sum : ∑ k,y k=1 := by
        dsimp only [y]; rw [←sum_div,Fin.sum_univ_succ]; norm_num [Fin.sum_univ_succ]
        field_simp [show 21+t≠0 by linarith only [ht.1]]; ring
      have L' : ∑ k,y (k-1)=1 := (Equiv.sum_comp (Equiv.subRight 1) y).trans sum
      have R' : ∑ k,y (k+1)=1 := (Equiv.sum_comp (Equiv.addRight 1) y).trans sum
      refine ⟨fun k => div_nonneg (by linarith only [nn k]) den.le,?_,?_⟩
      · dsimp only [V]; rw [←sum_div,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,L',R',sum]
        field_simp
      · intro k; dsimp only [V]; field_simp; ring
    have ps : 0<21+t := by linarith only [ht.1]
    have first : ∀ k : Fin 7,0≤V (1/13) (4/13) k ∧ (V (1/13) (4/13) k=0 ↔ k=0 ∨ k=3) := by
      intro k; fin_cases k <;> norm_num [V,y] <;> field_simp [ps.ne'] <;>
        constructor <;> norm_num <;> linarith only [ht.1,ht.2]
    have second : ∀ k : Fin 7,0≤V (2/31) (10/31) k ∧ (V (2/31) (10/31) k=0 ↔ k=1 ∨ k=3) := by
      intro k; fin_cases k <;> norm_num [V,y] <;> field_simp [ps.ne'] <;>
        constructor <;> norm_num <;> linarith only [ht.1,ht.2]
    have ok a b (nn : ∀ k,0≤V a b k) (den : 0<1-a-b) : h (V a b) a b := by
      apply check _ _ den; intro k; have e := (le_div_iff₀ den).mp (nn k); linarith only [e]
    exact ⟨_,_,ok _ _ (fun k => (first k).1) (by norm_num),
      ok _ _ (fun k => (second k).1) (by norm_num),
      fun k => (first k).2,fun k => (second k).2⟩

end MathlibExt.Probability
