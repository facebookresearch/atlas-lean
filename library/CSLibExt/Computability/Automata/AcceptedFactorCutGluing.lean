/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Counts of accepted-factor segmentations through a boundary -/

@[expose] public section
namespace FactorCuts
open Finset

/-- **A cut set is legal when every consecutive pair delimits an accepted word.**
Each factor starts the automaton afresh. The factor for cuts $a<b$ is read off by truncated
drop and take: drop the first $a$ letters, then take at most $b-a$. It is nonempty when $b$ is
at most the word length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes acceptance of a word. Defined here. -/
def Legal {A Q : Type*} (M : DFA A Q) (w : List A) (S : Finset Nat) :=
  ∀ a ∈ S,∀ b ∈ S,a<b → (∀ c ∈ S,¬(a<c ∧ c<b)) → M.eval ((w.drop a).take (b-a)) ∈ M.accept

/-- **A segmentation contains both endpoints and no cut outside the closed cut interval $[a,b]$.**
The cuts are numbers and may lie beyond the end of the word.
An interval of zero length has just its endpoint and no factor to test.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic word runs. Defined here. -/
noncomputable def ways {A Q : Type*} (M : DFA A Q) (w : List A) (a b : Nat) :
    Finset (Finset Nat) := by
  classical exact (Icc a b).powerset.filter (fun S => a ∈ S ∧ b ∈ S ∧ Legal M w S)

/-- **A segmentation through a cut is exactly a pair of segmentations on its sides.**
For cuts $i≤k≤j$ within a fixed input, the count using $k$ is the product of the two
substring counts. Every feasible segmentation uses $k$ exactly when this product is
the total count. Endpoints are allowed; repeated letters do not identify different cuts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic acceptance. Proved here. -/
theorem gluing {A Q : Type*} (M : DFA A Q) (w : List A) (i k j : Nat) (ik : i ≤ k) (kj : k ≤ j)
    (bound : j ≤ w.length) :
    let L := ways M w i k; let R := ways M w k j; let W := ways M w i j
    (∀ S ∈ W,∀ a ∈ S,a≤w.length) ∧
    (∀ S,S ∈ W ∧ k ∈ S ↔ ∃! p : Finset Nat × Finset Nat,p ∈ L ×ˢ R ∧ p.1 ∪ p.2=S) ∧
    (W.filter (fun S => k ∈ S)).card=L.card*R.card ∧
    ((∀ S ∈ W,k ∈ S) ↔ W.card=L.card*R.card) := by
  classical
  intro L R W
  have member (a b S) : S ∈ ways M w a b ↔ S ⊆ Icc a b ∧ a ∈ S ∧ b ∈ S ∧ Legal M w S := by
    simp [ways]
  let split (S : Finset Nat) := (S.filter (· ≤ k),S.filter (k ≤ ·))
  have join (S) (sm : S ∈ W) (inK : k ∈ S) : split S ∈ L ×ˢ R := by
    obtain ⟨sub,si,sj,leg⟩ := (member ..).1 sm
    rw [mem_product,member,member]; dsimp [split]
    have A (x) (xm : x ∈ S) := mem_Icc.mp (sub xm)
    simp only [mem_filter]; refine ⟨⟨?_,⟨si,ik⟩,⟨inK,le_rfl⟩,?_⟩,⟨?_,⟨inK,le_rfl⟩,⟨sj,kj⟩,?_⟩⟩
    · intro x xm; obtain ⟨xs,xk⟩ := mem_filter.mp xm; exact mem_Icc.mpr ⟨(A x xs).1,xk⟩
    · intro a am b bm lt no; obtain ⟨aa,ak⟩ := mem_filter.mp am; obtain ⟨bb,bk⟩ := mem_filter.mp bm
      apply leg _ aa _ bb lt; rintro c cm ⟨ac,cb⟩; exact no c (mem_filter.mpr ⟨cm,by omega⟩) ⟨ac,cb⟩
    · intro x xm; obtain ⟨xs,kx⟩ := mem_filter.mp xm; exact mem_Icc.mpr ⟨kx,(A x xs).2⟩
    · intro a am b bm lt no; obtain ⟨aa,ak⟩ := mem_filter.mp am; obtain ⟨bb,bk⟩ := mem_filter.mp bm
      apply leg _ aa _ bb lt; rintro c cm ⟨ac,cb⟩; exact no c (mem_filter.mpr ⟨cm,by omega⟩) ⟨ac,cb⟩
  have whole (p : Finset Nat × Finset Nat) (m : p ∈ L ×ˢ R) :
      p.1 ∪ p.2 ∈ W ∧ k ∈ p.1 ∪ p.2 ∧ split (p.1 ∪ p.2)=p := by
    obtain ⟨⟨sub,si,sk,l⟩,sub',sk',sj,r⟩ := (mem_product.mp m).imp (member ..).1 (member ..).1
    have low (x) (h : x ∈ p.1) := mem_Icc.mp (sub h)
    have high (x) (h : x ∈ p.2) := mem_Icc.mp (sub' h)
    refine ⟨(member ..).2 ⟨?_,mem_union_left _ si,mem_union_right _ sj,?_⟩,mem_union_left _ sk,?_⟩
    · intro a am; rcases mem_union.mp am with h|h
      · exact mem_Icc.mpr ⟨(low _ h).1,(low _ h).2.trans kj⟩
      · exact mem_Icc.mpr ⟨ik.trans (high _ h).1,(high _ h).2⟩
    · intro a am b bm lt no; have cut := no k (mem_union_left _ sk)
      rcases mem_union.mp am with h|h <;> rcases mem_union.mp bm with z|z
      · exact l _ h _ z lt (fun c cm => no _ (mem_union_left _ cm))
      · have aa := low _ h; have bb := high _ z
        rcases (show a=k ∨ b=k by omega) with e|e
        · subst a; exact r _ sk' _ z lt (fun c cm => no _ (mem_union_right _ cm))
        · subst b; exact l _ h _ sk lt (fun c cm => no _ (mem_union_left _ cm))
      · have aa := high _ h; have bb := low _ z; omega
      · exact r _ h _ z lt (fun c cm => no _ (mem_union_right _ cm))
    · apply Prod.ext <;> ext x <;> simp only [split,mem_filter,mem_union] <;> grind
  have glued (S : Finset Nat) : (split S).1 ∪ (split S).2=S := by
    ext x; simp only [split,mem_union,mem_filter]; rcases le_total x k with h|h <;> tauto
  have num : (W.filter (fun S => k ∈ S)).card=L.card*R.card := by
    rw [←card_product]; exact card_bij' (fun S _ => split S) (fun p _ => p.1 ∪ p.2)
      (fun S h => join S (mem_filter.mp h).1 (mem_filter.mp h).2)
      (fun p h => mem_filter.mpr ⟨(whole p h).1,(whole p h).2.1⟩) (fun S _ => glued S)
      (fun p h => (whole p h).2.2)
  refine ⟨fun S sm a am => (mem_Icc.mp (((member ..).1 sm).1 am)).2.trans bound,?_,num,?_⟩
  · intro S; constructor
    · rintro ⟨sm,km⟩; refine ⟨split S,⟨join _ sm km,glued S⟩,?_⟩
      rintro p ⟨pm,rfl⟩; exact (whole p pm).2.2.symm
    · rintro ⟨p,⟨pm,rfl⟩,_⟩; exact ⟨(whole p pm).1,(whole p pm).2.1⟩
  · rw [←num]; constructor
    · intro h; rw [filter_true_of_mem h]
    · intro eq; have same := eq_of_subset_of_card_le (filter_subset (fun S => k ∈ S) W) eq.le
      intro S sm; have m : S ∈ W.filter (fun z => k ∈ z) := by rw [same]; exact sm
      exact (mem_filter.mp m).2

end FactorCuts
