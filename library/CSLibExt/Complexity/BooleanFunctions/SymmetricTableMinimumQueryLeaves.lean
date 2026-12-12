/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
public import Mathlib.Data.Finset.Card
public import CSLibExt.Complexity.DecisionTreeNormalForms
import Mathlib.Tactic

/-! # Leaf-optimal decision trees on symmetric truth tables -/

@[expose] public section
namespace WeightLeaves
open StatMech.OSSS StatMech.OSSS.DecisionTree Finset

/-- **Leaf count charges both subtrees of each binary query, including repeated tests.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes binary decision
trees and output leaves. This abbreviates `StatMech.OSSS.DecisionTree.leafCount`. -/
abbrev leaves {I : Type*} : DecisionTree I → Nat := StatMech.OSSS.DecisionTree.leafCount

/-- **The interval recurrence counts one leaf for a constant weight interval.**
Otherwise one queried bit splits the interval problem into the two residual weight
problems, each with one fewer free position.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies binary coordinate
queries. Defined here. -/
def optimum (f : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if ∀ j≤n+1,f (a+j)=f a then 1 else optimum f (a+1) n+optimum f a n

/-- **The interval recurrence attains the minimum leaf count even over adaptive query orders.**
Only a finite set of coordinates is free; disjoint fixed true coordinates and a
baseline count $a$ are given. On each free subset $X$ the required verdict is the
supplied table at $a+|X|$. Other coordinates are fixed and may still be queried.
The minimum depends only on $a$ and the number of free bits. No monotonicity of
the table or restriction against repeated queries is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the decision-tree
model. Proved here. -/
theorem minimum {I : Type*} [DecidableEq I] (f : Nat → Bool) (a : Nat) (U B : Finset I)
    (dis : Disjoint U B) :
    let fits := fun (t : DecisionTree I) =>
      ∀ X ⊆ U,t.eval (fun i => decide (i ∈ X ∪ B))=f (a+X.card)
    IsLeast {c | ∃ t,fits t ∧ leaves t=c} (optimum f a U.card) := by
  classical
  intro fits
  let ok (t : DecisionTree I) (a : Nat) (S B : Finset I) :=
    ∀ X ⊆ S,t.eval (fun i => decide (i ∈ X ∪ B))=f (a+X.card)
  have pos (t : DecisionTree I) : 0<leaves t := by induction t <;> simp_all [leaves, leafCount]
  have flat (s a) (h : ∀ j≤s,f (a+j)=f a) : optimum f a s=1 := by
    cases s with | zero => rfl | succ s => exact ite_eq_left h
  have lower (t : DecisionTree I) (a) (S B : Finset I) (db : Disjoint S B) (good : ok t a S B) :
      optimum f a S.card≤leaves t := by
    induction t generalizing a S B with
    | leaf b =>
      have at0 := good ∅ (empty_subset _); simp [eval] at at0
      apply le_of_eq; apply flat; intro j le
      obtain ⟨X,sub,card⟩ := exists_subset_card_eq le; have e := good X sub
      simpa [eval,card,at0] using e.symm
    | node i l r il ir =>
      by_cases done' : ∀ j≤S.card,f (a+j)=f a; · rw [flat _ _ done']; exact pos _
      by_cases im : i ∈ S
      · let V := S.erase i; have sc : S.card=V.card+1 := by
          dsimp [V]; rw [card_erase_of_mem im]; have := card_pos.mpr ⟨i,im⟩; omega
        rw [sc,optimum,ite_eq_right (sc ▸ done')]; change _≤leaves l+leaves r
        apply Nat.add_le_add
        · apply il (a+1) V (insert i B) (disjoint_insert_right.mpr
            ⟨notMem_erase i S,db.mono_left (erase_subset ..)⟩)
          intro X sub; have xi : i ∉ X := fun h => notMem_erase i S (sub h)
          have e := good (insert i X) (insert_subset im (sub.trans (erase_subset ..)))
          simpa [eval,insert_union,union_insert,card_insert_of_notMem xi,
            Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using e
        · apply ir a V B (db.mono_left (erase_subset ..)); intro X sub
          have xi : i ∉ X := fun h => notMem_erase i S (sub h); have ib := disjoint_left.mp db im
          simpa [eval,xi,ib] using good X (sub.trans (erase_subset ..))
      · have xv (X) (sub : X ⊆ S) : i ∉ X := fun h => im (sub h)
        by_cases ib : i ∈ B
        · have e := il a S B db (fun X sub => by simpa [eval,ib] using good X sub)
          exact e.trans (Nat.le_add_right (leaves l) (leaves r))
        · have e := ir a S B db (fun X sub => by simpa [eval,ib,xv X sub] using good X sub)
          exact e.trans (Nat.le_add_left (leaves r) (leaves l))
  have attain (n a) (S B : Finset I) (db : Disjoint S B) (sz : S.card=n) :
      ∃ t,ok t a S B ∧ leaves t=optimum f a n := by
    induction n generalizing S B a with
    | zero => refine ⟨.leaf (f a),?_,rfl⟩; intro X sub; have z := card_le_card sub
              have xc : X.card=0 := by omega
              simp [eval,xc]
    | succ n ih =>
      by_cases same : ∀ j≤n+1,f (a+j)=f a
      · refine ⟨.leaf (f a),fun X sub => (same _ (sz ▸ card_le_card sub)).symm,(flat _ _ same).symm⟩
      · obtain ⟨i,im⟩ := card_pos.mp (show 0<S.card by omega)
        let V := S.erase i; have vs : V.card=n := by simp [V,card_erase_of_mem im,sz]
        have dv := db.mono_left (erase_subset i S); have ib := disjoint_left.mp db im
        obtain ⟨l,ol,lc⟩ := ih (a+1) V (insert i B)
          (disjoint_insert_right.mpr ⟨notMem_erase i S,dv⟩) vs
        obtain ⟨r,orr,rc⟩ := ih a V B dv vs
        refine ⟨.node i l r,?_,by simp [leaves, leafCount, optimum, same, lc, rc]⟩; intro X sub
        by_cases xi : i ∈ X
        · have e := ol (X.erase i) (erase_subset_erase i sub)
          rw [union_insert,←insert_union,insert_erase xi] at e
          have szX : a+1+(X.card-1)=a+X.card := by have := card_pos.mpr ⟨i,xi⟩; omega
          simpa [eval,xi,card_erase_of_mem xi,szX] using e
        · simpa [eval,xi,ib] using orr X (fun j jm => mem_erase.mpr ⟨fun eq => xi (eq ▸ jm),sub jm⟩)
  exact ⟨attain _ a U B dis rfl,fun _ ⟨t,h,e⟩ => e ▸ lower t a U B dis h⟩

end WeightLeaves
