/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Alphabetic comparison trees with a simultaneous height budget -/

@[expose] public section
namespace OrderedProbe

/-- **An ordered comparison tree has one outcome mass per leaf and two nonempty children per cut.**
The left-to-right sequence of leaves is the outcome order. A node compares with the
threshold separating its left and right intervals. Masses are natural, including zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree model and distributional cost, pp. 211–212 and Definition
11.15, p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines
decision-tree cost. Defined here. -/
inductive Tree where
  | leaf (mass : Nat) | cut (l r : Tree)
  deriving Repr

/-- **The profile gives the ordered masses, maximum query depth and total mass-weighted cost.**
Each internal comparison costs one query for each input beneath it. The sole outcome of
a one-leaf tree costs zero queries, regardless of its mass.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree model and distributional cost, pp. 211–212 and Definition
11.15, p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines
decision-tree cost. Defined here. -/
def profile : Tree → List Nat × Nat × Nat
  | .leaf n => ([n],0,0)
  | .cut l r => let (x,h,c) := profile l; let (y,j,d) := profile r
                (x++y,max h j+1,c+d+x.sum+y.sum)

/-- **Report the minimum weighted cost among ordered full trees within the height cap.**
No result indicates that no such tree exists. A zero return is different from failure:
zero-mass leaves still occupy positions and are subject to the same height cap.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree model and distributional cost, pp. 211–212 and Definition
11.15, p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines
decision-tree cost. Defined here. -/
def best : Nat → List Nat → Option Nat
  | 0,w => if w.length=1 then some 0 else none
  | h+1,w => if w.length=1 then some 0 else
    ((List.range (w.length-1)).filterMap (fun i => (best h (w.take (i+1))).bind (fun a =>
      (best h (w.drop (i+1))).map (fun b => a+b+w.sum)))).min?

/-- **A returned cost is attained and least; failure means that the interval is infeasible.**
For every ordered list of masses and natural height cap, only full binary trees with
that exact leaf order are compared. The result does not allow rearrangement of the masses
or noncontiguous partitions, and it makes no claim about arbitrary decision trees.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree model and distributional cost, pp. 211–212 and Definition
11.15, p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines
decision-tree cost. Proved here. -/
theorem optimal (h : Nat) (w : List Nat) :
    let legal := fun (t : Tree) => (profile t).1=w ∧ (profile t).2.1≤h
    (best h w=none ↔ ¬∃ t,legal t) ∧ ∀ z, best h w=some z →
      IsLeast {n | ∃ t, legal t ∧ (profile t).2.2=n} z := by
  have pos (t : Tree) : 0<(profile t).1.length := by induction t <;> simp_all [profile]
  have single (n : Nat) (v : List Nat) (len : v.length=1) :
      IsLeast {k | ∃ t,(profile t).1=v ∧ (profile t).2.1≤n ∧
      (profile t).2.2=k} 0 := by
    obtain ⟨a,e⟩ := List.length_eq_one_iff.mp len; subst v
    exact ⟨⟨.leaf a,rfl,by simp [profile],rfl⟩,fun _ _ => Nat.zero_le _⟩
  have spec (n : Nat) (v : List Nat) :
      match best n v with
      | none => ¬∃ t, (profile t).1=v ∧ (profile t).2.1≤n
      | some z => IsLeast {k | ∃ t,(profile t).1=v ∧ (profile t).2.1≤n ∧ (profile t).2.2=k} z := by
    induction n generalizing v with
    | zero => by_cases e : v.length=1
              · simpa only [best,ite_eq_left e] using single _ _ e
              · simp only [best,ite_eq_right e]; rintro ⟨t,p,d⟩
                cases t <;> simp_all [profile]; grind
    | succ n ih => by_cases unit : v.length=1
                   · simpa only [best,ite_eq_left unit] using single _ _ unit
                   · let f (i : Nat) := (best n (v.take (i+1))).bind (fun a =>
                       (best n (v.drop (i+1))).map (fun b => a+b+v.sum))
                     let xs := (List.range (v.length-1)).filterMap f
                     have real (z : Nat) (m : z ∈ xs) : ∃ t, (profile t).1=v ∧
                         (profile t).2.1≤n+1 ∧ (profile t).2.2=z := by
                       obtain ⟨i,ii,m⟩ := List.mem_filterMap.mp m
                       cases l : best n (v.take (i+1)) <;> cases r : best n (v.drop (i+1)) <;>
                         simp [f,l,r] at m
                       have bl := ih (v.take (i+1)); have br := ih (v.drop (i+1))
                       rw [l] at bl; rw [r] at br
                       obtain ⟨p,ep,hp,sp⟩ := bl.1; obtain ⟨q,eq,hq,sq⟩ := br.1
                       refine ⟨.cut p q,by simp [profile,ep,eq],by simp [profile,hp,hq],?_⟩
                       have mass := congrArg List.sum (List.take_append_drop (i+1) v)
                       rw [List.sum_append] at mass
                       change (profile p).2.2+(profile q).2.2+(profile p).1.sum+(profile q).1.sum=z
                       rw [ep,eq,sp,sq]; omega
                     have lower (t : Tree) (e : (profile t).1=v) (lim : (profile t).2.1≤n+1) :
                         ∃ k ∈ xs,k≤(profile t).2.2 := by
                       cases t with
                       | leaf a => exact False.elim (unit (by simp [←e,profile]))
                       | cut l r =>
                         let L := (profile l).1; let R := (profile r).1
                         change L++R=v at e; subst v
                         have ll := pos l; have rr := pos r
                         let i := L.length-1; have split : i+1=L.length := by dsimp [i,L]; omega
                         change max (profile l).2.1 (profile r).2.1+1≤n+1 at lim
                         have hl : (profile l).2.1≤n := by omega
                         have hr : (profile r).2.1≤n := by omega
                         have bl := ih L; have br := ih R
                         cases x : best n L <;> rw [x] at bl
                         · exact False.elim (bl ⟨l,rfl,hl⟩)
                         cases y : best n R <;> rw [y] at br
                         · exact False.elim (br ⟨r,rfl,hr⟩)
                         rename_i a b; refine ⟨a+b+(L++R).sum,List.mem_filterMap.mpr ⟨i,?_,?_⟩,?_⟩
                         · simp [i,L,R]; omega
                         · simp [f,split,x,y]
                         · have h₁ := bl.2 (show (profile l).2.2 ∈ _ from ⟨l,rfl,hl,rfl⟩)
                           have h₂ := br.2 (show (profile r).2.2 ∈ _ from ⟨r,rfl,hr,rfl⟩)
                           change a+b+(L++R).sum≤(profile l).2.2+(profile r).2.2+L.sum+R.sum
                           rw [List.sum_append]; omega
                     have reduce : best (n+1) v=xs.min? := by
                       simp only [best,ite_eq_right unit]; rfl
                     rw [reduce]
                     cases e : xs.min? with
                     | none => rintro ⟨t,p,h⟩; obtain ⟨k,mem,_⟩ := lower t p h
                               simp [List.min?_eq_none_iff.mp e] at mem
                     | some z => exact ⟨real z (List.min?_mem e),fun k ⟨t,p,d,eq⟩ =>
                                 by obtain ⟨j,m,le⟩ := lower t p d
                                    exact eq ▸ ((List.min?_eq_some_iff.mp e).2 j m).trans le⟩
  intro legal; have ok := spec h w; cases e : best h w with
  | none => rw [e] at ok; exact ⟨⟨fun _ => ok,fun _ => rfl⟩,by simp⟩
  | some z =>
    rw [e] at ok; obtain ⟨t,ord,lim,price⟩ := ok.1
    have witness : ∃ t,legal t := ⟨t,ord,lim⟩
    refine ⟨by simp [witness],?_⟩
    intro k e; cases e; simpa only [legal,and_assoc] using ok

end OrderedProbe
