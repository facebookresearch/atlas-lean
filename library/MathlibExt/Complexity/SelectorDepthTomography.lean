/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Tree.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Polynomial

private noncomputable def gen : BinaryTree Unit → ℝ[X]
  | .nil => 1
  | .node _ l r => X*(gen l+gen r)

/-- **Two-copy agreement identifies the entire leaf-depth profile.**
Use any $D+1$ distinct correlations in $[-1,1]$ to compare two read-once binary routing
trees of height at most $D$. At distinct forks the pairs formed by the selector bits of the two
runs are independent; each pair has fair marginals and correlation $r$, so the probability that
both runs take a specified branch at a fork is $(1+r)/4$.
Their chances of reaching the same leaf coincide at every probe exactly when the two
trees have the same number of leaves at every depth. They then agree at all correlations.
The counts do not distinguish left from right.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.25, p. 87, asks for influences in a read-once decision tree
with equal path lengths and opposite labels at the deepest sibling leaves. The irregular-tree
agreement criterion is proved here. -/
theorem selector_depth_tomography (a b : BinaryTree Unit) (D : ℕ) (ha : a.height ≤ D)
    (hb : b.height ≤ D) (z : Fin (D + 1) → Set.Icc (-1 : ℝ) 1) (inj : Function.Injective z) :
    let count : BinaryTree Unit → ℕ → ℕ := BinaryTree.rec (fun j => if j=0 then 1 else 0)
      (fun _ _ _ l r => fun j => Nat.casesOn j 0 (fun n => l n+r n))
    let agree : BinaryTree Unit → ℝ → ℝ := BinaryTree.rec (fun _ => 1)
      (fun _ _ _ l r x => (1+x)/4*l x+(1+x)/4*r x)
    ((∀ i,agree a (z i)=agree b (z i)) ↔ count a=count b) ∧
      (count a=count b → ∀ r,agree a r=agree b r) := by
  intro count agree
  have coeff (t : BinaryTree Unit) j : (gen t).coeff j=count t j := by
    induction t generalizing j with
    | nil => simp [gen,count,coeff_one]
    | node _ l r h g => cases j with
      | zero => simp [gen,count]
      | succ j => rw [show gen (.node () l r)=X*(gen l+gen r) from rfl,coeff_X_mul,coeff_add,h,g];
                  exact_mod_cast (rfl : count l j+count r j=count l j+count r j)
  have val (t : BinaryTree Unit) (u : ℝ) : agree t u=(gen t).eval ((1+u)/4) := by
    induction t with
    | nil => simp [agree,gen]
    | node v l r h g =>
      change (1+u)/4*agree l u+(1+u)/4*agree r u=(gen (.node v l r)).eval ((1+u)/4)
      simp only [gen,eval_mul,eval_X,eval_add,h,g]; ring
  have deg (t : BinaryTree Unit) : (gen t).natDegree≤t.height := by
    induction t with
    | nil => simp [gen,BinaryTree.height]
    | node _ l r a b => apply (natDegree_mul_le ..).trans; rw [natDegree_X,add_comm]
                        exact Nat.add_le_add_right ((natDegree_add_le ..).trans (max_le_max a b)) 1
  have extn (h : count a=count b) : gen a=gen b := by ext j; rw [coeff,coeff,h]
  have all (h : count a=count b) r : agree a r=agree b r := by rw [val,val,extn h]
  refine ⟨⟨?_,fun h i => all h (z i)⟩,all⟩
  intro same; have g : gen a=gen b := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := fun i => (1+(z i:ℝ))/4) univ
    · intro i _ j _ h; apply inj; apply Subtype.ext; linarith only [h]
    · simp only [card_univ,Fintype.card_fin]; exact degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le ((deg a).trans ha))
    · simp only [card_univ,Fintype.card_fin]; exact degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le ((deg b).trans hb))
    · intro i _; simpa only [val] using same i
  funext j; exact_mod_cast ((coeff a j).symm.trans ((congrArg (·.coeff j) g).trans (coeff b j)))

end BooleanCube
