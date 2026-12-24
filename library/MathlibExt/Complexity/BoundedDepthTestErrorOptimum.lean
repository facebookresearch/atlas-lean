/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Exact training errors with a depth budget for binary tests -/

@[expose] public section
namespace QueryFit
open Finset

/-- **A binary test tree predicts a constant bit or inspects a named observation.**
Children correspond to the false and true answers, in that order. Tests may repeat.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines decision trees.
Defined here. -/
inductive Tree (I : Type*) where
  | leaf (b : Bool) | ask (i : I) (l r : Tree I)

/-- **The observation signature determines the tree's predicted label.**
A leaf makes no observation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text specifies decision-tree
traversal. Defined here. -/
def eval {I : Type*} (z : I → Bool) : Tree I → Bool
  | .leaf b => b | .ask i l r => if z i then eval z r else eval z l

/-- **Depth counts the maximum number of tests down a root-to-leaf path.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text defines query depth. Defined
here. -/
def depth {I : Type*} : Tree I → Nat
  | .leaf _ => 0 | .ask _ l r => max (depth l) (depth r)+1

/-- **Loss counts misclassified sample rows, one per supplied identifier.**
Different rows may have identical observations and even conflicting labels. A repeated
example can be represented by a separate identifier for each copy.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes computation of a
Boolean function on observed bits. Defined here. -/
def loss {X I : Type*} (obs : X → I → Bool) (v : X → Bool) (W : Finset X) (t : Tree I) :=
  (W.filter (fun x => eval (obs x) t≠v x)).card

/-- **The dynamic program takes the cheaper constant prediction or first observation.**
The menu is the finite query type. A zero depth budget permits only a constant; for a
positive budget the remaining depth decreases on both child samples.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary decision
trees. Defined here. -/
def best {X I : Type*} [Fintype I] (obs : X → I → Bool) (v : X → Bool) : Nat → Finset X → Nat
  | 0,W => min (loss obs v W (.leaf false)) (loss obs v W (.leaf true))
  | k+1,W => let C := insert (min (loss obs v W (.leaf false)) (loss obs v W (.leaf true)))
               (univ.image (fun i : I => best obs v k (W.filter fun x => obs x i=false)+
                 best obs v k (W.filter fun x => obs x i=true)))
             C.min' (insert_nonempty ..)

/-- **The computed depth-bounded error is attained, with an exact floor at full observation.**
At any depth at least the number of tests, the optimal error is the sum of minority-label
counts within complete observation classes. All observation patterns are included, with
empty classes contributing zero. The bound is on worst-case tree depth, not mean queries.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines Boolean decision
trees. Proved here. -/
theorem optimum {X I : Type*} [Fintype I] [DecidableEq I] (obs : X → I → Bool) (v : X → Bool)
    (W : Finset X) (k : Nat) :
    IsLeast {z | ∃ t : Tree I,depth t≤k ∧ loss obs v W t=z} (best obs v k W) ∧
    (Fintype.card I≤k → best obs v k W=∑ z : I → Bool,
      best obs v 0 (W.filter fun x => obs x=z)) := by
  classical
  have split (S : Finset X) (i : I) (l r : Tree I) : loss obs v S (.ask i l r)=
      loss obs v (S.filter fun x => obs x i=false) l+
      loss obs v (S.filter fun x => obs x i=true) r := by
    let L := (S.filter (fun x => obs x i=false)).filter (fun x => eval (obs x) l≠v x)
    let R := (S.filter (fun x => obs x i=true)).filter (fun x => eval (obs x) r≠v x)
    have dis : Disjoint L R := by apply disjoint_left.mpr; simp [L,R]; grind
    have e : S.filter (fun x => eval (obs x) (.ask i l r)≠v x)=L ∪ R := by
      ext x; rw [mem_filter,mem_union]; simp only [L,R,mem_filter,eval]
      cases obs x i <;> simp
    exact (congrArg Finset.card e).trans (card_union_of_disjoint dis)
  have leaf (S : Finset X) : ∃ b,loss obs v S (.leaf b)=best obs v 0 S := by
    dsimp [best]; by_cases h : loss obs v S (.leaf false)≤loss obs v S (.leaf true)
    · exact ⟨false,(min_eq_left h).symm⟩
    · exact ⟨true,(min_eq_right (by omega)).symm⟩
  have law (j : Nat) (S : Finset X) : IsLeast {z | ∃ t : Tree I,depth t≤j ∧ loss obs v S t=z}
      (best obs v j S) := by
    induction j generalizing S with
    | zero => obtain ⟨b,e⟩ := leaf S; refine ⟨⟨.leaf b,le_rfl,e⟩,?_⟩
              rintro z ⟨t,ht,rfl⟩; cases t with
              | leaf b => cases b <;> simp [best]
              | ask i l r => simp [depth] at ht
    | succ j ih =>
      let score (i : I) := best obs v j (S.filter fun x => obs x i=false)+
        best obs v j (S.filter fun x => obs x i=true)
      let choices := insert (best obs v 0 S) (univ.image score)
      have opt : best obs v (j+1) S=choices.min' (insert_nonempty ..) := rfl
      have member := min'_mem choices (insert_nonempty ..); have q := member
      refine ⟨?_,?_⟩
      · rcases mem_insert.mp q with h|h
        · obtain ⟨b,eq⟩ := leaf S; exact ⟨.leaf b,by simp [depth],eq.trans h.symm⟩
        · obtain ⟨i,_,eq⟩ := mem_image.mp h
          obtain ⟨l,dl,el⟩ := (ih (S.filter fun x => obs x i=false)).1
          obtain ⟨r,dr,er⟩ := (ih (S.filter fun x => obs x i=true)).1
          exact ⟨.ask i l r,by simp [depth]; omega,by rw [split,el,er]; exact eq⟩
      · rintro z ⟨t,dt,rfl⟩; rw [opt]; cases t with
        | leaf b => apply le_trans (min'_le choices _ (mem_insert_self ..)); cases b <;> simp [best]
        | ask i l r =>
          rw [split]
          have h := min'_le choices (score i)
            (mem_insert_of_mem (mem_image_of_mem score (mem_univ i)))
          simp [depth] at dt; apply h.trans; apply Nat.add_le_add
          · exact (ih _).2 ⟨l,by omega,rfl⟩
          · exact (ih _).2 ⟨r,by omega,rfl⟩
  refine ⟨law k W,?_⟩; intro enough
  let C (z : I → Bool) := W.filter fun x => obs x=z
  have partition (t : Tree I) :
      loss obs v W t=∑ z : I → Bool,loss obs v (C z) (.leaf (eval z t)) := by
    let F := W.filter (fun x => eval (obs x) t≠v x)
    have splitF : F.card=∑ z : I → Bool,(F.filter (fun x => obs x=z)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    rw [show loss obs v W t=F.card from rfl,splitF]; apply sum_congr rfl; intro z _
    unfold loss; congr 1; ext x; simp only [F,C,mem_filter,eval]; grind
  choose lab good using fun z => leaf (C z)
  have build (xs : List I) (z : I → Bool) : ∃ t : Tree I, depth t≤xs.length ∧
      ∀ u : I → Bool, (∀ i,i ∉ xs → u i=z i) → eval u t=lab u := by
    induction xs generalizing z with
    | nil =>
      refine ⟨.leaf (lab z),by simp [depth],?_⟩; intro u h
      have e : u=z := funext fun i => h i (by simp); simp [eval,e]
    | cons i xs ih =>
      obtain ⟨l,dl,el⟩ := ih (Function.update z i false)
      obtain ⟨r,dr,er⟩ := ih (Function.update z i true)
      refine ⟨.ask i l r,by simp [depth]; omega,?_⟩
      intro u ok; cases e : u i <;> simp only [eval,e,Bool.false_eq_true,ite_false,ite_true]
      all_goals first | apply el | apply er
      all_goals intro j notin; by_cases same : j=i <;> simp_all [Function.update_apply]
  obtain ⟨t,dt,correct⟩ := build (univ : Finset I).toList (fun _ => false)
  have exactT : ∀ z,eval z t=lab z := fun z => correct z (by simp)
  apply Nat.le_antisymm
  · have d : depth t≤Fintype.card I := by simpa using dt
    apply (law k W).2; refine ⟨t,d.trans enough,?_⟩
    rw [partition]; apply sum_congr rfl; intro z _; rw [exactT]; exact good z
  · obtain ⟨u,_,eq⟩ := (law k W).1; rw [←eq,partition]; apply sum_le_sum; intro z _
    exact (law 0 (C z)).2 ⟨.leaf _,le_rfl,rfl⟩

end QueryFit
