/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Parse hierarchy reconstruction from pair-cache interference -/

@[expose] public section
namespace CacheClade
open Finset

/-- **A branching ancestor order has chains above a node and separates every strict descent.**
The first argument of the relation is the ancestor. On a descent, some other
branch below the ancestor is incomparable with the descendant. This excludes
unary copies of the same clade. No left-to-right order is part of the data.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
full binary forks. The branching order description is local. Defined here. -/
def branching {I : Type*} (R : I → I → Prop) :=
  (∀ i,R i i) ∧ (∀ i j k,R i j → R j k → R i k) ∧ (∀ i j,R i j → R j i → i=j) ∧
  (∀ i j k,R i k → R j k → R i j ∨ R j i) ∧
  ∀ i j,R i j → i≠j → ∃ k,R i k ∧ ¬R k j ∧ ¬R j k

/-- **Two cached checkpoints interfere only when one lies in the other's subtree.**
This is the saving counted twice by adding their single savings: the cost of
reaching the shallower checkpoint times the demand reaching the deeper one.
Singleton savings are not observations; values on the diagonal are not used.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies rooted parses. The pair savings model is local. Defined here. -/
noncomputable def overlap {I : Type*} (R : I → I → Prop) (d p : I → ℚ) (i j : I) : ℚ := by
  classical
  exact if R i j then d i*p j else if R j i then d j*p i else 0

/-- **Pair savings determine named ancestry, normalized demand and every nonterminal depth.**
Compare two branching parse models on the same finite checkpoint names. Each
has the indicated root, at least one other node, strictly positive checkpoint
costs and subtree demands. The root demand is one; a node's demand is the sum
of its descendant leaf demands. No singleton saving or leaf markers need be read.
Equality of the off-diagonal table is equivalent to equality of the ancestor
relations, all node demands, and the costs of every node with a strict descendant.
Consequently individual terminal costs cannot be recovered from those readings.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary parse shapes. The off-diagonal cache inverse is local. Proved here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (R S : I → I → Prop)
    (hr : branching R) (hs : branching S) (root : I)
    (more : ∃ i : I, i ≠ root) (rr : ∀ i, R root i) (rs : ∀ i, S root i)
    (d e p q : I → ℚ) (pos : ∀ i, 0 < d i ∧ 0 < e i ∧ 0 < p i ∧ 0 < q i) :
    let tip := fun (T : I → I → Prop) i => ∀ k,T i k → i=k
    let tips := fun (T : I → I → Prop) (i : I) => by
      classical exact univ.filter (fun j => T i j ∧ tip T j)
    p root=1 → q root=1 → (∀ i,p i=∑ j ∈ tips R i,p j) → (∀ i,q i=∑ j ∈ tips S i,q j) →
      ((∀ i j,i≠j → overlap R d p i j=overlap S e q i j) ↔
        R=S ∧ p=q ∧ ∀ i,¬tip R i → d i=e i) := by
  classical
  intro tip tips pr qr hp hq
  let comp := fun (T : I → I → Prop) i j => T i j ∨ T j i
  have reconstruct T (br : branching T) i j : T i j ↔ ∀ k,comp T j k → comp T i k := by
    obtain ⟨rf,tr,anti,chain,split⟩ := br
    constructor
    · intro ij k c; rcases c with c|c
      · exact Or.inl (tr _ _ _ ij c)
      · exact chain _ _ _ ij c
    · intro inc; rcases inc j (Or.inl (rf j)) with ij|ji; · exact ij
      by_contra no; have ne : j≠i := fun eq => no (eq ▸ rf j)
      obtain ⟨k,jk,ki,ik⟩ := split j i ji ne
      rcases inc k (Or.inl jk) with c|c
      · exact ik c
      · exact ki c
  have detect T a b (pa : ∀ i,0<a i) (pb : ∀ i,0<b i) i j :
      0<overlap T a b i j ↔ comp T i j := by
    dsimp [overlap,comp]; split_ifs with ij ji
    · exact iff_of_true (mul_pos (pa _) (pb _)) (Or.inl ij)
    · exact iff_of_true (mul_pos (pa _) (pb _)) (Or.inr ji)
    · simp [ij,ji]
  constructor
  · intro obs
    have cg i j : comp R i j ↔ comp S i j := by
      by_cases ij : i=j; · subst j; exact iff_of_true (Or.inl (hr.1 i)) (Or.inl (hs.1 i))
      rw [←detect _ _ _ (fun i => (pos i).1) (fun i => (pos i).2.2.1),
        ←detect _ _ _ (fun i => (pos i).2.1) (fun i => (pos i).2.2.2),obs i j ij]
    have eq : R=S := by
      funext i j; apply propext; rw [reconstruct _ hr,reconstruct _ hs]; simp_rw [cg]
    subst S
    obtain ⟨v,ne⟩ := more
    have nontip : ¬tip R root := fun m => ne (m _ (rr v)).symm
    have weights i (h : tip R i) : d root*p i=e root*q i := by
      have eq := obs root i (fun z => nontip (z ▸ h)); simpa [overlap,rr] using eq
    have total := sum_congr (s₁:=tips R root) rfl (fun j m => weights j (mem_filter.mp m).2.2)
    rw [←mul_sum,←mul_sum,←hp root,←hq root,pr,qr,mul_one,mul_one] at total
    have leaf i (h : tip R i) : p i=q i :=
      mul_left_cancel₀ (pos root).1.ne' (by rw [weights i h,total])
    have mass : p=q := by
      funext i; rw [hp i,hq i]; exact sum_congr rfl (fun j m => leaf j (mem_filter.mp m).2.2)
    refine ⟨rfl,mass,?_⟩; intro i n; change ¬∀ k,R i k → i=k at n
    push Not at n; obtain ⟨j,ij,ne⟩ := n
    have eq := obs i j ne; rw [mass] at eq; simp [overlap,ij] at eq
    exact eq.resolve_right (pos j).2.2.2.ne'
  · rintro ⟨rfl,rfl,cost⟩ i j ne; dsimp [overlap]; split_ifs with a b
    · rw [cost i (fun h => ne (h _ a))]
    · rw [cost j (fun h => ne (h _ b).symm)]
    · rfl

end CacheClade
