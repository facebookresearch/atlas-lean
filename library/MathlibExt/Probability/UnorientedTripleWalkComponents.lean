/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Component reversal ambiguity of unoriented walk triples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transitions and powers of a finite walk, pp. 35–37. Vadhan describes finite random walks
and their transition matrices. We characterize the entire fibre of the pooled triple map.
The table entries are masses of paths when the walk is a stationary Markov chain with
adjacent pair law $F$ and positive marginal $p$; stationarity alone does not suffice.
-/

@[expose] public section
namespace MathlibExt.Probability.UnorientedTripleWalkComponents
open Finset Relation
variable {I : Type*} [Fintype I]

/-- **Reversal-pooled triple mass.** For a stationary Markov walk with adjacent pair law $F$ and
positive marginal $p$ of $F$, add the mass of the forward path to that of its reversal, retaining
the middle site. A palindromic triple is counted twice by convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transitions and powers of a finite walk, pp. 35–37. Vadhan represents finite walks by
transition matrices. The unoriented triple measurement is defined here. -/
noncomputable def triple (p : I → ℝ) (F : I → I → ℝ) (i j k : I) :=
  (F i j*F j k+F k j*F j i)/p j

omit [Fintype I] in
private theorem rowSign (x y : I → ℝ) (eq : ∀ i k, x i * x k = y i * y k) :
    (∀ i,x i=y i) ∨ (∀ i,x i= -y i) := by
  by_cases ex : ∃ a,x a≠0
  · obtain ⟨a,na⟩ := ex; have z : (x a-y a)*(x a+y a)=0 := by nlinarith only [eq a a]
    rcases mul_eq_zero.mp z with s|s
    · left; intro i; have e := eq a i; rw [← sub_eq_zero.mp s] at e; exact mul_left_cancel₀ na e
    · right; intro i; have e := eq a i; have r : y a= -x a := by linarith
      rw [r] at e; apply mul_left_cancel₀ na; linarith only [e]
  · left; intro i; have a : x i=0 := by by_contra h; exact ex ⟨i,h⟩
    have e := eq i i; rw [a,zero_mul] at e; rcases mul_eq_zero.mp e.symm with z|z <;> simp [a,z]

/-- **All orientations compatible with the reversal-pooled triples.** Compare two
finite stationary traffic tables with positive vertex masses and matching row and column
margins within each table. Agreement of the triple measurements forces the same margins
and leaves exactly one simultaneous reversal choice per connected component of asymmetric
traffic. Symmetric edges are unaffected. In particular, separate edge totals or stationary
weights need not be observed. The identities hold algebraically for real traffic tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transitions and powers of a finite walk, pp. 35–37. Vadhan uses transition powers for
finite walks. Identification from reversed triples and the componentwise ambiguity are proved
here. -/
theorem identify (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i)
    (F G : I → I → ℝ) (fr : ∀ i, (∑ j, F i j) = p i) (fc : ∀ i, (∑ j, F j i) = p i)
    (gr : ∀ i, (∑ j, G i j) = q i) (gc : ∀ i, (∑ j, G j i) = q i) :
    (∀ i j k,triple p F i j k=triple q G i j k) ↔ p=q ∧ ∃ flip : I → Bool,
      (∀ i j,ReflTransGen (fun u v ↦ F u v≠F v u) i j → flip i=flip j) ∧
      ∀ i j,G i j=if flip i then F j i else F i j := by
  classical
  have marg (w : I → ℝ) (T : I → I → ℝ) (pos : ∀ i,0<w i)
      (row : ∀ i,(∑ j,T i j)=w i) (col : ∀ i,(∑ j,T j i)=w i) i j :
      (∑ k,triple w T i j k)=T i j+T j i := by
    dsimp [triple]; rw [← sum_div,sum_add_distrib,← mul_sum,← sum_mul,row,col]
    field_simp [(pos j).ne']
  constructor
  · intro obs; have sym i j : F i j+F j i=G i j+G j i := by
      rw [← marg p F pp fr fc,← marg q G pq gr gc]; exact sum_congr rfl fun k _ ↦ obs i j k
    have mass : p=q := by
      funext i; have e := sum_congr (s₁ := univ) rfl (fun j _ ↦ sym i j)
      rw [sum_add_distrib,sum_add_distrib,fr,fc,gr,gc] at e; linarith
    subst q; let flip := fun i ↦ decide (¬∀ j,G i j=F i j)
    have orient i j : G i j=if flip i then F j i else F i j := by
      have products u v : (G i u-G u i)*(G i v-G v i)=(F i u-F u i)*(F i v-F v i) := by
        have o := obs u i v; dsimp [triple] at o; have e := (div_left_inj₀ (pp i).ne').mp o
        have s : (F i u+F u i)*(F i v+F v i)=(G i u+G u i)*(G i v+G v i) := by rw [sym,sym]
        linear_combination 2*e-s
      rcases rowSign _ _ products with pos|neg
      · have direct k : G i k=F i k := by linarith only [pos k,sym i k]
        simp [flip,direct]
      · by_cases d : ∀ k,G i k=F i k; · simp [flip,d]
        rw [ite_eq_left (show flip i=true from decide_eq_true d)]; linarith only [neg j,sym i j]
    refine ⟨rfl,flip,?_,orient⟩; intro i j path; induction path with
    | refl => rfl
    | tail path step ih =>
      apply ih.trans; rename_i u v; have e := sym u v; rw [orient u v,orient v u] at e
      cases a : flip u <;> cases b : flip v <;>
        simp only [a,b,Bool.false_eq_true,ite_true,ite_false] at e ⊢
      all_goals exfalso; apply step; linarith only [e]
  · rintro ⟨rfl,flip,paths,o⟩ i j k
    have incoming u v : G u v=if flip v then F v u else F u v := by
      by_cases e : F u v=F v u; · simp [o,e]
      rw [o,paths u v (.single e)]
    unfold triple; rw [incoming i j,o j k,incoming k j,o j i]; cases flip j <;> simp; ring

end MathlibExt.Probability.UnorientedTripleWalkComponents
