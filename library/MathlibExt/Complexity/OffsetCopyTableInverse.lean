/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A shifted copy component is identifiable even beneath its elevated table cells.**
On a finite additive label group with at least three elements, record a table whose
independent contribution at $(i,j)$ is $a_i b_j$, with $a_i,b_j>0$ and $\sum b_j=1$.
A positive extra mass $c_i$ is added at $(i,i+t)$ for an unknown nonzero offset $t$.
The product along that translated diagonal strictly dominates every other translated
diagonal product. Ratios of off-line cells restore the independent mass hidden beneath
it, after which the independent factors and the copied masses are uniquely determined.
Normalization of the whole table turns these masses into mixture probabilities.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.56, p. 228, introduces the cyclic group of residues in
describing its characters. Identification of a hidden cyclic copy offset and the independent
part of a joint report table is proved here. -/
theorem offset_copy_table_inverse {I : Type*} [Fintype I] [AddCommGroup I] [DecidableEq I]
    (g h t : I) (pg : g ≠ 0) (ph : h ≠ 0) (gh : g ≠ h) (pt : t ≠ 0)
    (a b c : I → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) (pc : ∀ i, 0 < c i)
    (unit : ∑ i, b i = 1) :
    let M := fun (s : I) (u v w : I → ℝ) i j => u i*v j+if j=i+s then w i else 0
    let T := M t a b c; let score := fun s => ∏ i,T i (i+s)
    let background := fun i => T i (i+g+t)*T (i+h) (i+t)/T (i+h) (i+g+t)
    score 0<score t ∧ (∀ u,u≠t → score u<score t) ∧ (∀ i,background i=a i*b (i+t)) ∧
      ∀ u A B C,(∀ i,0<A i) → (∀ i,0<B i) → (∀ i,0<C i) → (∑ i,B i)=1 →
        (M u A B C=T ↔ u=t ∧ A=a ∧ B=b ∧ C=c) := by
  classical
  intro M T score background
  have off s (u v w : I → ℝ) i j (ne : j≠i+s) : M s u v w i j=u i*v j := by simp [M,ne]
  have peak s (u v w : I → ℝ) (pos : ∀ i,0<u i) (pos' : ∀ i,0<v i) (pw : ∀ i,0<w i) d (ne : d≠s) :
      (∏ i,M s u v w i (i+d))<∏ i,M s u v w i (i+s) := by
    have base k : (∏ i,u i*v (i+k))=(∏ i,u i)*∏ j,v j := by
      rw [prod_mul_distrib]; congr 1; exact Equiv.prod_comp (Equiv.addRight k) v
    have small i : M s u v w i (i+d)=u i*v (i+d) := off _ _ _ _ _ _ (by simpa using ne)
    simp_rw [small]; rw [base d,←base s]
    apply prod_lt_prod_of_nonempty₀ (fun i _ => mul_pos (pos i) (pos' _)) _ univ_nonempty
    intro i _; simp [M,pw]
  have win u (ne : u≠t) : score u<score t := peak t a b c pa pb pc u ne
  have hidden s (u v w : I → ℝ) (pu : ∀ i,0<u i) (pv : ∀ i,0<v i) i :
      M s u v w i (i+g+s)*M s u v w (i+h) (i+s)/M s u v w (i+h) (i+g+s)=u i*v (i+s) := by
    rw [off _ _ _ _ _ _ (by simpa only [ne_eq,add_left_inj,add_eq_left] using pg),
      off _ _ _ _ _ _ (by simpa using ph),off _ _ _ _ _ _ (by simpa using gh)]
    field_simp [(pu (i+h)).ne',(pv (i+g+s)).ne']
  have inside i : background i=a i*b (i+t) := hidden t a b c pa pb i
  refine ⟨win 0 pt.symm,win,inside,fun u A B C pA pB pC norm => ⟨?_,?_⟩⟩
  · intro eq; have ut : u=t := by
      by_contra ne; have other := peak u A B C pA pB pC t (Ne.symm ne); rw [eq] at other
      exact (win u ne).not_gt other
    subst u; have all i j : A i*B j=a i*b j := by
      by_cases e : j=i+t
      · subst j; have v := hidden t A B C pA pB i; rw [eq] at v; exact v.symm.trans (inside i)
      · have v := congrFun (congrFun eq i) j; simpa only [T,off _ _ _ _ _ _ e] using v
    have aa : A=a := by
      funext i; have v := sum_congr (s₁ := univ) rfl (fun j _ => all i j)
      simpa only [←mul_sum,unit,norm,mul_one] using v
    have bb : B=b := by
      funext j; apply mul_left_cancel₀ (pa 0).ne'; simpa only [aa] using all 0 j
    refine ⟨rfl,aa,bb,funext fun i => ?_⟩
    have v := congrFun (congrFun eq i) (i+t); simpa only [T,M,aa,bb,ite_true,add_right_inj] using v
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
