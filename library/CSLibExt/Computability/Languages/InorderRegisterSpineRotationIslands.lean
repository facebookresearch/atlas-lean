/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Rotation components over a frozen row of lower-register subtrees -/

@[expose] public section
namespace RegisterIslands
open Relation

/-- **A binary parse is a leaf or an ordered fork.**
The two children are distinguished as left and right. The leaves have no independent register
demand: every leaf starts at order zero. Distinct occurrences stay in their infix positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse trees. The tree encoding is local. Defined here. -/
inductive Tree | leaf | fork (left right : Tree)
  deriving DecidableEq
open RegisterIslands.Tree

/-- **A fork gains one register only when its child orders agree.**
A leaf has order zero. At unequal orders take the larger child reading; at equal orders take
one above the common value. The report refers to this fork, independently of ancestors.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary branching. The register observable is defined locally. Defined here. -/
def reg : Tree → ℕ
  | leaf => 0
  | fork a b => if reg a = reg b then reg a + 1 else max (reg a) (reg b)

/-- **A rotation changes one association, in either direction, inside an ordered context.**
Only the bracketing of three successive subtrees changes. Each subtree and the order of its
leaves are retained. The rule may be used at the root or inside either specified child.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parses. The local rotation relation is used here. Defined here. -/
inductive Turn : Tree → Tree → Prop
  | out (a b c) : Turn (fork (fork a b) c) (fork a (fork b c))
  | back (a b c) : Turn (fork a (fork b c)) (fork (fork a b) c)
  | left {a b} (c) : Turn a b → Turn (fork a c) (fork b c)
  | right {a b} (c) : Turn a b → Turn (fork c a) (fork c b)

private theorem reverse {a b} (h : Turn a b) : Turn b a := by
  induction h with
  | out => exact .back ..
  | back => exact .out ..
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

/-- **Leaf count measures the gap width of an ordered skeleton.**
A leaf consumes one gap. An ordered fork consumes the sum of the gaps of its two children,
with no additional gap at the fork itself.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies leaf yields. The local gap-width convention is used here. Defined here. -/
def size : Tree → ℕ | leaf => 1 | fork a b => size a + size b
private def lone : Tree → Bool | leaf => true | fork _ _ => false
private def num : Tree → ℕ
  | leaf => 0
  | fork a b => num a + num b + (lone a && lone b).toNat
private def moment : Tree → ℕ
  | leaf => 0
  | fork a b => moment a + moment b + size a * num b

private theorem localDrift (a b c : Tree) :
    num (fork (fork a b) c) = num (fork a (fork b c)) →
    moment (fork (fork a b) c) ≤ moment (fork a (fork b c)) + 1 ∧
      moment (fork a (fork b c)) ≤ moment (fork (fork a b) c) + 1 := by
  cases a <;> cases b <;> cases c <;> simp only [num,moment,size,lone,Bool.and_true,
    Bool.and_false,Bool.toNat_true,Bool.toNat_false,
    Nat.mul_add,Nat.add_mul,mul_zero,mul_one,one_mul,zero_add,add_zero] <;> omega

private theorem drift {a b : Tree} (h : Turn a b) :
    (lone a = lone b ∧ size a = size b) ∧
    (num a = num b → moment a ≤ moment b + 1 ∧ moment b ≤ moment a + 1) := by
  induction h with
  | out a b c => exact ⟨⟨rfl,Nat.add_assoc ..⟩,localDrift a b c⟩
  | back a b c => exact ⟨⟨rfl,(Nat.add_assoc ..).symm⟩,fun eq => (localDrift a b c eq.symm).symm⟩
  | left c _ ih =>
    refine ⟨⟨rfl,by simp only [size,ih.1.2]⟩,?_⟩; intro eq
    simp only [num,ih.1.1,add_left_inj] at eq
    have d:=ih.2 eq; simp only [moment,ih.1.2]; omega
  | right c _ ih =>
    refine ⟨⟨rfl,by simp only [size,ih.1.2]⟩,?_⟩; intro eq
    simp only [num,ih.1.1,add_left_inj,add_right_inj] at eq
    have d:=ih.2 eq; simp only [moment,eq]; omega

/-- **A maximum-register spine records which end of its remaining gaps peels off next.**
False peels one lower subtree from the left, true peels one from the right. At the end two
lower subtrees remain below the terminating maximum fork. Replacing the frozen lower subtrees
by leaves gives this ordered shape. All of its internal forks lie on one chain.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse trees. The spine representation is local. Defined here. -/
def shape : List Bool → Tree
  | [] => fork leaf leaf
  | false::s => fork leaf (shape s)
  | true::s => fork (shape s) leaf

private theorem mass (w : List Bool) : lone (shape w) = false ∧ num (shape w) = 1 ∧
    moment (shape w) = w.count false := by
  induction w with
  | nil => simp [shape,lone,num,moment,size]
  | cons i w ih => cases i <;> simpa [shape,lone,num,moment,size,ih.2.1,ih.2.2,add_comm] using ih.1

/-- **A legal move rotates the spine and preserves the allowed terminal gap pairs.**
Two peel lists must have the same length. In each shape the left leaf of the unique terminal
fork is indexed by the number of left peels. Both indices must be allowed, and the two ordered
shapes must differ by one genuine rotation. The frozen lower gap subtrees are not themselves
rotated. The allowed indices may be supplied as any predicate, not necessarily an interval.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse contexts. The fixed-gap move relation is local. Defined here. -/
def move (P : ℕ → Prop) (s t : List Bool) := s.length = t.length ∧ P (s.count false) ∧
  P (t.count false) ∧ Turn (shape s) (shape t)

private theorem symPath {P} {s t} (h : ReflTransGen (move P) s t) : ReflTransGen (move P) t s := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head ⟨e.1.symm,e.2.2.1,e.2.1,reverse e.2.2.2⟩ ih

private theorem prepend (P : ℕ → Prop) (b : Bool) {s t} (h : ReflTransGen
    (move (fun i => P (i + (if b then 0 else 1)))) s t) : ReflTransGen (move P) (b::s) (b::t) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    apply ih.tail; refine ⟨by simp [e.1],?_,?_,?_⟩
    · cases b <;> simpa [List.count_cons] using e.2.1
    · cases b <;> simpa [List.count_cons] using e.2.2.1
    · cases b; · exact Turn.right _ e.2.2.2
      exact Turn.left _ e.2.2.2

private theorem permute (P : ℕ → Prop) {s t : List Bool} (h : s.Perm t) (ok : P (s.count false)) :
    ReflTransGen (move P) s t := by
  induction h generalizing P with
  | nil => exact .refl
  | cons b h ih => apply prepend; apply ih; cases b <;> simpa [List.count_cons] using ok
  | swap a b l =>
    cases a <;> cases b <;> first | exact .refl | apply ReflTransGen.single; refine ⟨rfl,ok,?_,?_⟩
    all_goals first
      | simpa [List.count_cons,add_comm] using ok
      | exact Turn.out ..
      | exact Turn.back ..
  | trans h _ a b => exact (a P ok).trans (b P (by rwa [←h.count_eq false]))

private def word (n j : ℕ) := List.replicate j false ++ List.replicate (n - j) true
private theorem alignment (s : List Bool) (n j : ℕ) (length : s.length = n)
    (count : s.count false = j) :
    s.Perm (word n j) := by
  have total (w : List Bool) : w.count false + w.count true = w.length := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp <;> omega
  have tot:=total s
  apply List.perm_iff_count.mpr; intro x; cases x <;> simp [word,List.count_replicate] <;> omega

private theorem raise (P : ℕ → Prop) (n j : ℕ) (room : j < n) (a : P j) (b : P (j + 1)) :
    ReflTransGen (move P) (word n j) (word n (j + 1)) := by
  let lead:=word (n - 1) j
  have c : lead.count false = j := by simp [lead,word,List.count_replicate]
  have l : lead.length + 1 = n := by simp [lead,word]; omega
  have last {v : List Bool} {P : ℕ → Prop} (ok : P (v.count false)) (ok' : P (v.count false + 1)) :
      ReflTransGen (move P) (v++[true]) (v++[false]) := by
    induction v generalizing P with
    | nil => exact .single ⟨rfl,by simpa using ok,by simpa using ok',Turn.out ..⟩
    | cons a v ih =>
      apply prepend; apply ih
      · cases a <;> simpa [List.count_cons] using ok
      · cases a <;> simpa [List.count_cons,Nat.add_assoc] using ok'
  have p:=alignment (lead++[true]) n j (by simpa using l) (by simp [c])
  have q:=alignment (lead++[false]) n (j + 1) (by simpa using l) (by simp [c])
  have h:=permute P p (by simpa [c] using a)
  exact (symPath h).trans ((last (v:=lead) (by rwa [c]) (by rwa [c])).trans
    (permute P q (by simpa [c] using b)))

/-- **A frozen-gap spine rotation fiber splits into the consecutive runs of allowed bottom forks.**
Two ordered maximum-spine peel lists have the same length and both terminal forks are allowed.
With the lower gaps frozen, a path of genuine profile-preserving spine rotations exists exactly
when every index between their two terminating forks, including the endpoints, is allowed.
Changing which end is peeled first need not move the bottom; it cannot jump a forbidden bottom
index. Thus distinct runs can remain disconnected even though both endpoint trees fit the reads.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered forks. The rotation-island classification is local. Proved here. -/
theorem islands (P : ℕ → Prop) (s t : List Bool) (len : s.length = t.length)
    (a : P (s.count false)) (b : P (t.count false)) :
    ReflTransGen (move P) s t ↔ ∀ j, min (s.count false) (t.count false) ≤ j →
      j ≤ max (s.count false) (t.count false) → P j := by
  constructor
  · intro path; induction path with
    | refl =>
      intro j lo hi; have e : j = s.count false := by omega
      exact e ▸ a
    | @tail x y _ ed ih =>
      have old:=ih (len.trans ed.1.symm) ed.2.1
      have d:=(drift ed.2.2.2).2 ((mass x).2.1.trans (mass y).2.1.symm)
      rw [(mass x).2.2,(mass y).2.2] at d
      intro j lo hi; by_cases hit : j = y.count false; · exact hit ▸ b
      apply old <;> omega
  · intro band
    have forward {i j} (le : i ≤ j) (size : j ≤ s.length)
        (ok : ∀ q, i ≤ q → q ≤ j → P q) :
        ReflTransGen (move P) (word s.length i) (word s.length j) := by
      induction j,le using Nat.le_induction with
      | base => exact .refl
      | succ j ij ih =>
        exact (ih (by omega) (fun q lo hi => ok q lo (by omega))).trans
          (raise P _ _ (by omega) (ok j ij (by omega)) (ok _ (by omega) le_rfl))
    have u:=permute P (alignment s _ _ rfl rfl) a
    have v:=permute P (alignment t _ _ len.symm rfl) b
    apply u.trans; apply ReflTransGen.trans _ (symPath v)
    have x:=List.count_le_length (a:=false) (l:=s); have y:=List.count_le_length (a:=false) (l:=t)
    by_cases le : s.count false ≤ t.count false
    · exact forward le (by omega) (fun q lo hi => band q (by omega) (by omega))
    · exact symPath (forward (by omega) x (fun q lo hi => band q (by omega) (by omega)))


/-- **An ordered skeleton is expanded by the gap trees at its successive leaves.**
Starting at a named natural gap index, substitute the supplied ordered trees for the leaves
of the skeleton from left to right. A fork consumes all left-child gaps before the right child.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered syntax. The indexed substitution is local. Defined here. -/
def graft (g : ℕ → Tree) (i : ℕ) : Tree → Tree
  | leaf => g i
  | fork a b => fork (graft g i a) (graft g (i + size a) b)

private theorem lifts (g : ℕ → Tree) {a b : Tree} (step : Turn a b) :
    ∀ i, Turn (graft g i a) (graft g i b) := by
  induction step with
  | out a b c => intro i; simp only [graft,size,←Nat.add_assoc]; exact Turn.out ..
  | back a b c => intro i; simp only [graft,size,←Nat.add_assoc]; exact Turn.back ..
  | left c step ih =>
    intro i; simp only [graft,(drift step).1.2]; exact Turn.left _ (ih i)
  | right c _ ih => intro i; exact Turn.right _ (ih _)

/-- **An actual spine tree replaces every skeleton leaf by its assigned lower gap tree.**
Number the gaps from a specified starting index, moving left to right. A finite peel list
fixes the ordered skeleton, with two more gap leaves than peel bits. Insert the supplied
ordered lower trees in this order, without modifying them or their internal register values.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies substitution at leaves. The frozen-gap tree is local. Defined here. -/
def plant (g : ℕ → Tree) (i : ℕ) (w : List Bool) := graft g i (shape w)

/-- **The maximum-fork readings are imposed on every fork of the planted spine.**
For a fixed starting gap index, lower-tree list and peel order, read the actual register at
every skeleton fork after planting the lower trees. All these reads must equal the supplied
order. The readings internal to the frozen gaps are unchanged. The first gap is consumed by
a left peel and remains in place under a right peel.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies fork and leaf structure. The infix spine readings are local. Defined here. -/
def reads (h : ℕ) (g : ℕ → Tree) (i : ℕ) : List Bool → Prop
  | [] => reg (plant g i []) = h
  | false::w => reg (plant g i (false::w)) = h ∧ reads h g (i + 1) w
  | true::w => reg (plant g i (true::w)) = h ∧ reads h g i w

private theorem highest {h g i w} (ok : reads h g i w) : reg (plant g i w) = h := by
  cases w with
  | nil => exact ok
  | cons b w => cases b <;> exact ok.1

/-- **The two gaps meeting at the bottom determine whether the entire maximum spine fits.**
Every frozen gap tree has register at most $r$. Require order $r+1$ at every fork along the
chosen maximum spine. These reads all hold precisely when both gap trees adjacent to the
terminal fork have order $r$. Their indices are the starting gap plus the number of left
peels and the next gap. This criterion uses actual fork readings on the expanded tree, not
just the number of admissible shapes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parses. The gap-pair fit criterion is local. Proved here. -/
theorem terminal (r : ℕ) (g : ℕ → Tree) (lo : ∀ j, reg (g j) ≤ r) (i : ℕ) (w : List Bool) :
    reads (r + 1) g i w ↔
      reg (g (i + w.count false)) = r ∧ reg (g (i + w.count false + 1)) = r := by
  induction w generalizing i with
  | nil =>
    have a:=lo i; have b:=lo (i + 1); simp only [reads,plant,shape,graft,size,reg,List.count_nil,
      Nat.add_zero]; split_ifs <;> omega
  | cons z w ih =>
    cases z
    · have ind:=ih (i + 1)
      have index : i + 1 + w.count false = i + (false::w).count false := by simp; omega
      rw [←index]; constructor
      · exact fun ok => ind.mp ok.2
      · intro pair; have ok:=ind.mpr pair; have h:=highest ok; refine ⟨?_,ok⟩
        let a:=reg (g i); let b:=reg (plant g (i + 1) w)
        change (if a=b then a+1 else max a b) = r+1
        dsimp only [a,b]
        have l:=lo i; split_ifs <;> omega
    · have ind:=ih i; simp only [List.count_cons_of_ne (by decide : true ≠ false)]
      constructor
      · exact fun ok => ind.mp ok.2
      · intro pair; have ok:=ind.mpr pair; have h:=highest ok; refine ⟨?_,ok⟩
        let a:=reg (plant g i w); let b:=reg (g (i + size (shape w)))
        change (if a=b then a+1 else max a b) = r+1
        dsimp only [a,b]
        have l:=lo (i + size (shape w)); split_ifs <;> omega

/-- **Each skeleton rotation is executable without rotating the frozen gap trees.**
The peel lists have the same length and an elementary rotation relates their shapes with
allowed terminal forks at both ends. At any common starting gap and for any fixed lower trees,
that same association gives an elementary rotation of the actual planted parses. No assumption
on the numerical values of lower registers is needed for the physical rotation itself.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered contexts. The planted realization is local. Proved here. -/
theorem actual (P : ℕ → Prop) (g : ℕ → Tree) (i : ℕ) {s t : List Bool} (turn : move P s t) :
    Turn (plant g i s) (plant g i t) := lifts g turn.2.2.2 i

/-- **Arbitrarily many disconnected fits occur even with just leaves and cherries as lower gaps.**
For every requested number of examples one fixed row of gap trees of register at most one and
one common spine length support that many peel lists. Each planted tree reads order two at
every maximum fork. No two examples are joined by rotations keeping the gaps fixed and the
terminal fork admissible. The lower trees and the full infix observation are the same throughout.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary trees. The unbounded rotation barrier is local. Proved here. -/
theorem separated (m : ℕ) : ∃ (g : ℕ → Tree) (w : Fin m → List Bool), (∀ j, reg (g j) ≤ 1) ∧
    (∀ i, (w i).length = 3 * m ∧ reads 2 g 0 (w i)) ∧ ∀ i j, i < j →
      ¬ReflTransGen (move (fun z => reg (g z) = 1 ∧ reg (g (z + 1)) = 1)) (w i) (w j) := by
  let g:=fun j => if j % 3 = 2 then leaf else fork leaf leaf
  let w:=fun i : Fin m => word (3 * m) (3 * i.val)
  have lo j : reg (g j) ≤ 1 := by dsimp only [g]; split_ifs <;> decide
  have count i : (w i).count false = 3 * i.val := by simp [w,word,List.count_replicate]
  have len i : (w i).length = 3 * m := by simp [w,word]
  have adj i : reg (g (3 * (i : Fin m).val)) = 1 ∧ reg (g (3 * i.val + 1)) = 1 := by simp [g,reg]
  have ok i : reads 2 g 0 (w i) := (terminal 1 g lo 0 (w i)).mpr (by simpa [count] using adj i)
  refine ⟨g,w,lo,fun i => ⟨len i,ok i⟩,?_⟩; intro i j ij path
  let P:=fun t => reg (g t) = 1 ∧ reg (g (t + 1)) = 1
  have allowed t : P ((w t).count false) := by simpa [P,count] using adj t
  have band:=(islands P _ _ ((len i).trans (len j).symm) (allowed i) (allowed j)).mp path
  have bad:=band (3 * i.val + 1) (by rw [count,count]; omega) (by rw [count,count]; omega)
  have no : g (3 * i.val + 1 + 1) = leaf := by simp [g,Nat.add_assoc]
  have h:=bad.2; rw [no] at h; exact (by decide : reg leaf ≠ 1) h

end RegisterIslands
